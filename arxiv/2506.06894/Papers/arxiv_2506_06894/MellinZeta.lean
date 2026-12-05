module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Abdesselam, "Proof of a
   conjecture by Starr and log-concavity for random commuting permutations", arXiv:2506.06894 (v1),
   https://arxiv.org/abs/2506.06894v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Papers.arxiv_2506_06894.Defs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Data.PNat.Equiv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Mellin--Barnes Asymptotics for Multiple Dirichlet-Exponential Series

This module proves the absolute convergence, Taylor-coefficient identities, Mellin--Barnes
integral representation, rectangular contour shift, higher-order residue evaluation, and complete
small-$t$ asymptotic expansion of $Z_{\alpha_1,\dots,\alpha_\ell}^{[\ell]}(t)$ in Abdelmalek
Abdesselam, *Proof of a conjecture by Starr and log-concavity for random commuting permutations*
(`arXiv:2506.06894v1`), proved under standard Lean axioms.

## Source correspondence

Source file: `BivariateAsymptoticsV1.tex` (`arXiv:2506.06894v1`):
- Lines 134--172:
  `summable_multiZ_term`, `summable_staircaseZ_term`, `ofReal_staircaseZ`,
  `multiZ_asymptotic_expansion`.
- Lines 436--507 (Section 2, proof of Theorem 1.5): Mellin--Barnes representation, rectangular
  contour shift, Stirling and vertical strip zeta bounds, and higher-order residue extraction.
- Lines 509--543: Taylor-coefficient identities for `shiftedMulZeta` and
  `shiftedMulGamma`.
-/

public section

namespace Papers.arxiv_2506_06894

open Asymptotics Complex Filter Finset MeasureTheory Topology

/-! ### Multiplicative Fubini over $\mathbb{N}_+^\ell$ and absolute convergence of $Z$ -/

private lemma hasSum_pi_pnat_prod :
    ∀ {ℓ : ℕ} (g : Fin ℓ → ℕ+ → ℂ), (∀ j, Summable (g j)) →
      HasSum (fun δ : Fin ℓ → ℕ+ ↦ ∏ j : Fin ℓ, g j (δ j)) (∏ j : Fin ℓ, ∑' d : ℕ+, g j d)
  | 0, _, _ => by simp
  | ℓ + 1, g, hg => by
      have ht := hasSum_pi_pnat_prod (fun i : Fin ℓ ↦ g i.succ) (fun i ↦ hg i.succ)
      have hps : Summable (fun p : ℕ+ × (Fin ℓ → ℕ+) ↦ g 0 p.1 * ∏ i : Fin ℓ, g i.succ (p.2 i)) :=
        summable_mul_of_summable_norm (hg 0).norm ht.summable.norm
      have hts : (∑' p : ℕ+ × (Fin ℓ → ℕ+), g 0 p.1 * ∏ i : Fin ℓ, g i.succ (p.2 i)) =
          (∑' d : ℕ+, g 0 d) * ∏ i : Fin ℓ, ∑' d : ℕ+, g i.succ d := by
        rw [← tsum_mul_tsum_of_summable_norm (hg 0).norm ht.summable.norm, ht.tsum_eq]
      rw [Fin.prod_univ_succ, ← hts]
      exact (Fin.consEquiv (fun _ : Fin (ℓ + 1) ↦ ℕ+)).hasSum_iff.mp
        (hps.hasSum.congr_fun fun p ↦ by simp [Fin.consEquiv_apply, Fin.prod_univ_succ])

private lemma summable_pi_pnat_prod_real {ℓ : ℕ} (g : Fin ℓ → ℕ+ → ℝ) (hg : ∀ j, Summable (g j)) :
    Summable (fun δ : Fin ℓ → ℕ+ ↦ ∏ j : Fin ℓ, g j (δ j)) :=
  Complex.summable_ofReal.mp <| (hasSum_pi_pnat_prod (fun j d ↦ (g j d : ℂ))
    fun j ↦ Complex.summable_ofReal.mpr (hg j)).summable.congr fun _ ↦ by simp [Complex.ofReal_prod]

private lemma summable_pnat_rpow {p : ℝ} (hp : p < -1) :
    Summable (fun d : ℕ+ ↦ ((d : ℕ) : ℝ) ^ p) := by
  refine Equiv.pnatEquivNat.symm.summable_iff.mp
    (((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)).congr fun n ↦ ?_)
  dsimp only [Function.comp_def]
  rw [show ((Equiv.pnatEquivNat.symm n : ℕ+) : ℕ) = n + 1 by
    have _ := PNat.natPred_add_one (Equiv.pnatEquivNat.symm n); simp]

/-- Absolute summability of the defining series for $Z_{\alpha_1,\dots,\alpha_\ell}^{[\ell]}(t)$
for every $\ell \in \mathbb{N}$, $\alpha \in \mathbb{C}^\ell$, and $t > 0$. -/
theorem summable_multiZ_term (ℓ : ℕ) (α : Fin ℓ → ℂ) {t : ℝ} (ht : 0 < t) :
    Summable (fun δ : Fin ℓ → ℕ+ ↦ (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ (α j - 1)) *
      Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ))) := by
  set M : ℕ := (∑ j : Fin ℓ, Nat.ceil |(α j).re|) + 2
  have hmaj : Summable (fun δ : Fin ℓ → ℕ+ ↦ ((M.factorial : ℝ) / t ^ M) *
      ∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ ((α j).re - 1 - (M : ℝ))) := by
    refine (summable_pi_pnat_prod_real (fun j d ↦ ((d : ℕ) : ℝ) ^ ((α j).re - 1 - (M : ℝ)))
      fun j ↦ summable_pnat_rpow ?_).mul_left _
    have hle : (Nat.ceil |(α j).re| : ℝ) ≤ (∑ i : Fin ℓ, Nat.ceil |(α i).re| : ℝ) := by
      exact_mod_cast Finset.single_le_sum (f := fun i : Fin ℓ ↦ Nat.ceil |(α i).re|)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have hM : (M : ℝ) = (∑ i : Fin ℓ, Nat.ceil |(α i).re| : ℝ) + 2 := by push_cast [M]; ring
    linarith [Nat.le_ceil |(α j).re|, le_abs_self (α j).re]
  refine Summable.of_norm_bounded hmaj fun δ ↦ ?_
  set D : ℝ := ((∏ j : Fin ℓ, (δ j : ℕ) : ℕ) : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (Finset.prod_pos fun j _ ↦ (δ j).pos)
  have hexp : Real.exp (-(D * t)) ≤ (M.factorial : ℝ) / (t ^ M * D ^ M) := by
    rw [Real.exp_neg]; simpa [inv_div, mul_pow, mul_comm] using
      inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp (x := D * t) (by positivity) M)
  have hnp : ‖∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ (α j - 1)‖ =
      ∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ ((α j).re - 1) := by
    rw [norm_prod]; exact Finset.prod_congr rfl fun j _ ↦ by
      simpa using Complex.norm_natCast_cpow_of_pos (δ j).pos (α j - 1)
  have hne : ‖Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ))‖ =
      Real.exp (-(D * t)) := by
    rw [show (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) = ((-(D * t) : ℝ) : ℂ) by simp [D],
      Complex.norm_exp, Complex.ofReal_re]
  rw [norm_mul, hnp, hne]
  calc (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ ((α j).re - 1)) * Real.exp (-(D * t))
      ≤ (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ ((α j).re - 1)) * ((M.factorial : ℝ) / (t ^ M * D ^ M)) :=
        by gcongr
    _ = ((M.factorial : ℝ) / t ^ M) * ((∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ ((α j).re - 1)) /
          ∏ j : Fin ℓ, (((δ j : ℕ) : ℝ) ^ M)) := by simp [D, Finset.prod_pow]; ring
    _ = ((M.factorial : ℝ) / t ^ M) *
          ∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ ((α j).re - 1 - (M : ℝ)) := by
        congr 1; rw [← Finset.prod_div_distrib]; exact Finset.prod_congr rfl fun j _ ↦ by
          rw [← Real.rpow_natCast ((δ j : ℕ) : ℝ) M, ← Real.rpow_sub (Nat.cast_pos.mpr (δ j).pos)]

private lemma ofReal_staircaseZ_term (ℓ : ℕ) (m : ℤ) (t : ℝ) (δ : Fin ℓ → ℕ+) :
    (((∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (m - (j : ℤ) - 1)) *
      Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * t) : ℝ) : ℂ) =
      (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ (((m - (j : ℤ) : ℤ) : ℂ) - 1)) *
        Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) := by
  rw [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_exp]; congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [show (((m - (j : ℤ) : ℤ) : ℂ) - 1) = (((m - (j : ℤ) - 1 : ℤ) : ℂ)) by push_cast; ring,
      Complex.cpow_intCast, Complex.ofReal_zpow, Complex.ofReal_natCast]
  · push_cast; ring_nf

/-- Absolute summability of the real descending-staircase series $Z_m^{[\ell]}(t)$ for $t > 0$. -/
theorem summable_staircaseZ_term (ℓ : ℕ) (m : ℤ) {t : ℝ} (ht : 0 < t) :
    Summable (fun δ : Fin ℓ → ℕ+ ↦ (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (m - (j : ℤ) - 1)) *
      Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * t)) :=
  Complex.summable_ofReal.mp <| (summable_multiZ_term ℓ (fun j : Fin ℓ ↦
    ((m - (j : ℤ) : ℤ) : ℂ)) ht).congr fun δ ↦ (ofReal_staircaseZ_term ℓ m t δ).symm

/-- Cast identity identifying the real staircase series $Z_m^{[\ell]}(t)$ with the complex series
$Z_{m, m-1, \dots, m-\ell+1}^{[\ell]}(t)$ for every $t > 0$. -/
theorem ofReal_staircaseZ (ℓ : ℕ) (m : ℤ) {t : ℝ} (_ht : 0 < t) :
    (staircaseZ ℓ m t : ℂ) = multiZ ℓ (fun j : Fin ℓ ↦ ((m - (j : ℤ) : ℤ) : ℂ)) t := by
  rw [staircaseZ_def, multiZ_def, Complex.ofReal_tsum]
  exact tsum_congr (ofReal_staircaseZ_term ℓ m t)

/-! ### Cauchy product for `taylorCoeffZero` and Taylor expansions of Gamma and Zeta factors -/

private lemma taylorCoeffZero_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) (k : ℕ) :
    taylorCoeffZero f k = taylorCoeffZero g k := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, (h.iteratedDeriv k).self_of_nhds]

private lemma taylorCoeffZero_const_mul (c : ℂ) (f : ℂ → ℂ) (k : ℕ) :
    taylorCoeffZero (fun z ↦ c * f z) k = c * taylorCoeffZero f k := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, iteratedDeriv_const_mul_field, mul_div_assoc]

/-- First Taylor coefficient $[z^1] f(z) = f'(0)$ at the origin. -/
theorem taylorCoeffZero_one (f : ℂ → ℂ) : taylorCoeffZero f 1 = deriv f 0 := by
  rw [taylorCoeffZero_def, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]

/-- Cauchy product formula for power-series coefficients at $z = 0$ of a product of two functions
analytic at the origin. -/
theorem taylorCoeffZero_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    taylorCoeffZero (fun z ↦ f z * g z) n =
      ∑ i ∈ Finset.range (n + 1), taylorCoeffZero f i * taylorCoeffZero g (n - i) := by
  rw [taylorCoeffZero_def, show (fun z ↦ f z * g z) = f * g from rfl,
    iteratedDeriv_mul (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top), Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [taylorCoeffZero_def, taylorCoeffZero_def]
  have hle : i ≤ n := Finset.mem_range_succ_iff.mp hi
  have hch : ((n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ)) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hfi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfn : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hci : (n.choose i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
  rw [← hch]; field_simp [hfi, hfn, hci]

private lemma analyticAt_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z₀ : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z₀) : AnalyticAt ℂ (fun z ↦ ∏ i ∈ s, f i z) z₀ := by
  classical
  induction s using Finset.induction with
  | empty => simpa using analyticAt_const
  | @insert a t hat ih =>
    simp only [Finset.prod_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma taylorCoeffZero_fin_prod :
    ∀ {ℓ : ℕ} {f : Fin ℓ → ℂ → ℂ}, (∀ i, AnalyticAt ℂ (f i) 0) → ∀ {n M : ℕ}, n ≤ M →
      taylorCoeffZero (fun z ↦ ∏ i : Fin ℓ, f i z) n =
        ∑ k ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ Finset.range (M + 1)),
          if (∑ i : Fin ℓ, k i) = n then ∏ i : Fin ℓ, taylorCoeffZero (f i) (k i) else 0
  | 0, _, _, n, M, _ => by
      have hpi : Fintype.piFinset (fun _ : Fin 0 ↦ Finset.range (M + 1)) = {Fin.elim0} := by
        ext k; exact iff_of_true (Fintype.mem_piFinset.mpr fun i ↦ Fin.elim0 i)
          (Finset.mem_singleton.mpr (Subsingleton.elim k Fin.elim0))
      simp only [Finset.univ_eq_empty, Finset.prod_empty, hpi, Finset.sum_singleton,
        Finset.sum_empty]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · rw [ite_eq_right_iff.mpr (fun h : 0 = n ↦ absurd h.symm hn0), taylorCoeffZero_def,
          iteratedDeriv_const, ite_eq_right_iff.mpr (fun h ↦ absurd h hn0), zero_div]
  | ℓ + 1, f, hf, n, M, hn => by
      have htail_an := analyticAt_finset_prod Finset.univ (fun i : Fin ℓ ↦ fun _ ↦ hf i.succ)
      rw [show (fun z ↦ ∏ i : Fin (ℓ + 1), f i z) = fun z ↦ f 0 z * ∏ i : Fin ℓ, f i.succ z
          from funext fun _ ↦ Fin.prod_univ_succ _, taylorCoeffZero_mul (hf 0) htail_an n]
      have hstep : ∀ j ∈ Finset.range (n + 1),
          taylorCoeffZero (f 0) j * taylorCoeffZero (fun z ↦ ∏ i : Fin ℓ, f i.succ z) (n - j) =
            ∑ k' ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ Finset.range (M + 1)),
              if j + (∑ i : Fin ℓ, k' i) = n then
                taylorCoeffZero (f 0) j * ∏ i : Fin ℓ, taylorCoeffZero (f i.succ) (k' i)
              else 0 := fun j hj ↦ by
        have hjle := Finset.mem_range_succ_iff.mp hj
        rw [taylorCoeffZero_fin_prod (fun i ↦ hf i.succ) (M := M) (by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> [rfl; omega; omega; ring]
      rw [Finset.sum_congr rfl hstep,
        Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ M + 1)) (fun j _ hjnot ↦ by
          have : n < j := by simp only [Finset.mem_range] at hjnot; omega
          exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega),
        ← Finset.sum_product']
      exact Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2)
        (fun p hp ↦ Fintype.mem_piFinset.mpr <| Fin.cases (Finset.mem_product.mp hp).1
          (Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).2))
        (fun _ _ _ _ heq ↦ Prod.ext (by simpa using congr_fun heq 0)
          (funext fun i ↦ by simpa using congr_fun heq i.succ))
        (fun k hk ↦ ⟨(k 0, Fin.tail k), Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hk 0,
          Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp hk i.succ⟩,
          Fin.cons_self_tail k⟩)
        (fun _ _ ↦ by simp [Fin.sum_univ_succ, Fin.prod_univ_succ])

/-- Cauchy product formula for power-series coefficients at $z = 0$ of a product indexed by a
finite type. -/
theorem taylorCoeffZero_fintype_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ι → ℂ → ℂ} (hf : ∀ i, AnalyticAt ℂ (f i) 0) {n M : ℕ} (hn : n ≤ M) :
    taylorCoeffZero (fun z ↦ ∏ i : ι, f i z) n =
      ∑ k ∈ Fintype.piFinset (fun _ : ι ↦ Finset.range (M + 1)),
        if (∑ i : ι, k i) = n then ∏ i : ι, taylorCoeffZero (f i) (k i) else 0 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rw [show (fun z ↦ ∏ i : ι, f i z) = fun z ↦ ∏ j : Fin (Fintype.card ι), f (e.symm j) z from
    funext fun _ ↦ Fintype.prod_equiv e _ _ fun _ ↦ by simp,
    taylorCoeffZero_fin_prod (fun j ↦ hf (e.symm j)) hn]
  exact Finset.sum_bij (fun k _ i ↦ k (e i))
    (fun k hk ↦ Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp hk (e i))
    (fun _ _ _ _ heq ↦ funext fun j ↦ by simpa using congr_fun heq (e.symm j))
    (fun k hk ↦ ⟨fun j ↦ k (e.symm j),
      Fintype.mem_piFinset.mpr fun j ↦ Fintype.mem_piFinset.mp hk (e.symm j),
      funext fun _ ↦ by simp⟩)
    (fun k _ ↦ by
      rw [Fintype.sum_equiv e (fun i ↦ k (e i)) k fun _ ↦ rfl,
        Fintype.prod_equiv e (fun i ↦ taylorCoeffZero (f i) (k (e i)))
          (fun j ↦ taylorCoeffZero (f (e.symm j)) (k j)) fun _ ↦ by simp])

/-- Cauchy product formula for power-series coefficients at $z = 0$ of a `Finset`-indexed
product of analytic functions. -/
theorem taylorCoeffZero_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℂ → ℂ} (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) (n : ℕ) :
    taylorCoeffZero (fun z ↦ ∏ i ∈ s, f i z) n =
      ∑ k ∈ Fintype.piFinset (fun _ : s ↦ Finset.range (n + 1)),
        if (∑ i : s, k i) = n then ∏ i : s, taylorCoeffZero (f i.1) (k i) else 0 := by
  rw [show (fun z ↦ ∏ i ∈ s, f i z) = fun z ↦ ∏ i : s, f i.1 z from
    funext fun z ↦ (Finset.prod_coe_sort s (fun i ↦ f i z)).symm]
  exact taylorCoeffZero_fintype_prod (fun i : s ↦ hf i.1 i.2) le_rfl

private lemma taylorCoeffZero_mul_id_succ {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (k : ℕ) :
    taylorCoeffZero (fun z ↦ z * h z) (k + 1) = taylorCoeffZero h k := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def]
  have hid := TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul (𝕜 := ℂ) 1 k
    (a := (0 : ℂ)) (hh.contDiffAt.of_le le_top)
  rw [show (fun z : ℂ ↦ (z - 0) ^ 1 • h z) = fun z : ℂ ↦ z * h z by ext; simp,
    Nat.add_comm 1 k, smul_eq_mul, smul_eq_mul] at hid
  simpa [div_eq_inv_mul] using hid

private lemma taylorCoeffZero_add_const_left {h : ℂ → ℂ} (c : ℂ) (hh : AnalyticAt ℂ h 0)
    (k : ℕ) : taylorCoeffZero (fun z ↦ c + h z) (k + 1) = taylorCoeffZero h (k + 1) := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def]
  have hsum := iteratedDeriv_add (n := k + 1) (x := (0 : ℂ))
    (contDiffAt_const (c := c)) (hh.contDiffAt.of_le le_top)
  have hc0 : iteratedDeriv (k + 1) (fun _ : ℂ ↦ c) 0 = 0 := by
    rw [iteratedDeriv_const, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k))]
  change (iteratedDeriv (k + 1) ((fun _ : ℂ ↦ c) + h) 0) / ((k + 1).factorial : ℂ) = _
  rw [hsum, hc0, zero_add]

private lemma iteratedDeriv_shift_zero (f : ℂ → ℂ) (u : ℂ) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ ↦ f (u + z)) 0 = iteratedDeriv k f u := by
  rw [show (fun z : ℂ ↦ f (u + z)) = fun z : ℂ ↦ f (z + u) by ext; ring_nf,
    iteratedDeriv_comp_add_const]; dsimp only; rw [zero_add]

private lemma shiftedMul_regular_eq {f g : ℂ → ℂ} {u : ℂ} (hg : AnalyticAt ℂ g u)
    (hf0 : f 0 = limUnder (𝓝[≠] (0 : ℂ)) (fun w ↦ w * g (u + w)))
    (hfne : ∀ z, z ≠ 0 → f z = z * g (u + z)) (z : ℂ) : f z = z * g (u + z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [hf0, zero_mul]
    have hg0 : ContinuousAt g (u + 0) := by simpa using hg.continuousAt
    have hcont : ContinuousAt (fun w : ℂ ↦ w * g (u + w)) 0 :=
      continuousAt_id.mul
        (hg0.comp (f := fun w : ℂ ↦ u + w) (continuousAt_const.add continuousAt_id))
    exact (by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun w : ℂ ↦ w * g (u + w)) (𝓝[≠] 0) (𝓝 0)).limUnder_eq
  · exact hfne z hz

private lemma shiftedMulGamma_eq_mul_of_ne_neg_nat {u : ℂ} (hu : ∀ n : ℕ, u ≠ -(n : ℂ))
    (z : ℂ) : shiftedMulGamma u z = z * Complex.Gamma (u + z) :=
  shiftedMul_regular_eq (Complex.analyticAt_Gamma hu)
    (by rw [shiftedMulGamma_def]; simp) (fun _ hz ↦ shiftedMulGamma_of_ne_zero u hz) z

private lemma one_le_norm_nat_add_one (r : ℕ) : (1 : ℝ) ≤ ‖((r : ℂ) + 1)‖ :=
  (by simp : (1 : ℝ) ≤ ((r : ℂ) + 1).re).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

private lemma mul_Gamma_neg_nat_add_eq (n : ℕ) {z : ℂ} (hz : z ≠ 0)
    (hnot : ∀ r ∈ Finset.range n, z ≠ (r : ℂ) + 1) :
    z * Complex.Gamma (-(n : ℂ) + z) =
      Complex.Gamma (1 + z) / ∏ r ∈ Finset.range n, (z - ((r : ℂ) + 1)) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, zero_add, Finset.range_zero, Finset.prod_empty, div_one]
    rw [add_comm (1 : ℂ) z, Complex.Gamma_add_one z hz, mul_comm]
  | succ n ih =>
    have hsub : ∀ r ∈ Finset.range n, z ≠ (r : ℂ) + 1 :=
      fun r hr ↦ hnot r (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hr)))
    have hlast : z ≠ (n : ℂ) + 1 := hnot n (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have harg_ne : -((n + 1 : ℕ) : ℂ) + z ≠ 0 := fun h0 ↦
      hlast (by push_cast at h0; linear_combination h0)
    have hrec : (z - ((n : ℂ) + 1)) * Complex.Gamma (-((n + 1 : ℕ) : ℂ) + z) =
        Complex.Gamma (-(n : ℂ) + z) := by
      have h1 : -((n + 1 : ℕ) : ℂ) + z + 1 = -(n : ℂ) + z := by push_cast; ring
      have h2 : -((n + 1 : ℕ) : ℂ) + z = z - ((n : ℂ) + 1) := by push_cast; ring
      rw [← h1, Complex.Gamma_add_one (-((n + 1 : ℕ) : ℂ) + z) harg_ne]
      exact congrArg (· * Complex.Gamma (-((n + 1 : ℕ) : ℂ) + z)) h2.symm
    rw [show Complex.Gamma (-((n + 1 : ℕ) : ℂ) + z) =
        Complex.Gamma (-(n : ℂ) + z) / (z - ((n : ℂ) + 1)) by
      rw [eq_div_iff (sub_ne_zero.mpr hlast), mul_comm]; exact hrec,
      mul_div_assoc', ih hsub, Finset.prod_range_succ, div_div]

private lemma analyticAt_Gamma_one_add : AnalyticAt ℂ (fun z : ℂ ↦ Complex.Gamma (1 + z)) 0 :=
  (Complex.analyticAt_Gamma fun k hk ↦ by
    have hre := congrArg Complex.re hk; simp at hre; linarith).comp
      (f := fun z : ℂ ↦ 1 + z) (analyticAt_const.add analyticAt_id)

private lemma analyticAt_Gamma_neg_nat_aux (n : ℕ) :
    AnalyticAt ℂ
      (fun z : ℂ ↦ Complex.Gamma (1 + z) / ∏ r ∈ Finset.range n, (z - ((r : ℂ) + 1))) 0 := by
  refine analyticAt_Gamma_one_add.div
    (analyticAt_finset_prod (Finset.range n) fun _ _ ↦ analyticAt_id.sub analyticAt_const) ?_
  rw [Finset.prod_ne_zero_iff]; intro r _; simp only [zero_sub, neg_ne_zero]
  exact_mod_cast Nat.succ_ne_zero r

private lemma shiftedMulGamma_neg_nat_eventuallyEq (n : ℕ) :
    shiftedMulGamma (-(n : ℂ)) =ᶠ[𝓝 0]
      fun z : ℂ ↦ Complex.Gamma (1 + z) / ∏ r ∈ Finset.range n, (z - ((r : ℂ) + 1)) := by
  set g : ℂ → ℂ :=
    fun z ↦ Complex.Gamma (1 + z) / ∏ r ∈ Finset.range n, (z - ((r : ℂ) + 1))
  have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 zero_lt_one
  have heq_ball : ∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 →
      w * Complex.Gamma (-(n : ℂ) + w) = g w := fun w hw hw0 ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact mul_Gamma_neg_nat_add_eq n hw0 fun r _ hrw ↦ by
      linarith [hw, hrw ▸ one_le_norm_nat_add_one r]
  have hpunct : (fun w : ℂ ↦ w * Complex.Gamma (-(n : ℂ) + w)) =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with w hw hw0
      using heq_ball w hw hw0
  filter_upwards [hball] with z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [shiftedMulGamma_def]; simp only [↓reduceIte]
    exact (((analyticAt_Gamma_neg_nat_aux n).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' hpunct.symm).limUnder_eq
  · rw [shiftedMulGamma_of_ne_zero _ hz0]; exact heq_ball z hz hz0

/-- For every $u \in \mathbb{C}$, `shiftedMulGamma u` is complex-analytic at $z = 0$. -/
theorem analyticAt_shiftedMulGamma (u : ℂ) : AnalyticAt ℂ (shiftedMulGamma u) 0 := by
  by_cases hu : ∃ n : ℕ, u = -(n : ℂ)
  · rcases hu with ⟨n, rfl⟩
    exact (analyticAt_Gamma_neg_nat_aux n).congr (shiftedMulGamma_neg_nat_eventuallyEq n).symm
  · push Not at hu; rw [funext (shiftedMulGamma_eq_mul_of_ne_neg_nat hu)]
    exact analyticAt_id.mul ((Complex.analyticAt_Gamma (by simpa using hu)).comp
      (f := fun z : ℂ ↦ u + z) (analyticAt_const.add analyticAt_id))

/-- At a non-pole $u \notin -\mathbb{N}$, $[z^0]\,z\Gamma(u + z) = 0$. -/
theorem taylorCoeffZero_shiftedMulGamma_zero_of_ne_neg_nat {u : ℂ}
    (hu : ∀ n : ℕ, u ≠ -(n : ℂ)) : taylorCoeffZero (shiftedMulGamma u) 0 = 0 := by
  rw [taylorCoeffZero_zero, shiftedMulGamma_eq_mul_of_ne_neg_nat hu 0, zero_mul]

/-- At a non-pole $u \notin -\mathbb{N}$, $[z^{k+1}]\,z\Gamma(u + z) = \Gamma^{(k)}(u) / k!$. -/
theorem taylorCoeffZero_shiftedMulGamma_succ_of_ne_neg_nat {u : ℂ}
    (hu : ∀ n : ℕ, u ≠ -(n : ℂ)) (k : ℕ) :
    taylorCoeffZero (shiftedMulGamma u) (k + 1) =
      iteratedDeriv k Complex.Gamma u / (k.factorial : ℂ) := by
  have hG : AnalyticAt ℂ (fun z : ℂ ↦ Complex.Gamma (u + z)) 0 :=
    (Complex.analyticAt_Gamma (by simpa using hu)).comp (f := fun z : ℂ ↦ u + z)
      (analyticAt_const.add analyticAt_id)
  rw [funext (shiftedMulGamma_eq_mul_of_ne_neg_nat hu), taylorCoeffZero_mul_id_succ hG k,
    taylorCoeffZero_def, iteratedDeriv_shift_zero]

/-- At a non-pole $u \notin -\mathbb{N}$, $[z^1]\,z\Gamma(u + z) = \Gamma(u)$. -/
theorem taylorCoeffZero_shiftedMulGamma_one_of_ne_neg_nat {u : ℂ}
    (hu : ∀ n : ℕ, u ≠ -(n : ℂ)) : taylorCoeffZero (shiftedMulGamma u) 1 = Complex.Gamma u := by
  simpa using taylorCoeffZero_shiftedMulGamma_succ_of_ne_neg_nat hu 0

/-- Taylor coefficients $[z^k]\,z\Gamma(u + z)$ for $u \notin -\mathbb{N}$ and all $k \ge 0$. -/
theorem taylorCoeffZero_shiftedMulGamma_of_ne_neg_nat {u : ℂ}
    (hu : ∀ n : ℕ, u ≠ -(n : ℂ)) (k : ℕ) :
    taylorCoeffZero (shiftedMulGamma u) k =
      if k = 0 then 0 else iteratedDeriv (k - 1) Complex.Gamma u / ((k - 1).factorial : ℂ) := by
  cases k with
  | zero => simp [taylorCoeffZero_shiftedMulGamma_zero_of_ne_neg_nat hu]
  | succ m => simp [taylorCoeffZero_shiftedMulGamma_succ_of_ne_neg_nat hu m]

private lemma taylorCoeffZero_inv_one_sub_mul (c : ℂ) :
    ∀ k : ℕ, taylorCoeffZero (fun z : ℂ ↦ (1 - c * z)⁻¹) k = c ^ k
  | 0 => by simp
  | k + 1 => by
      have han : AnalyticAt ℂ (fun z : ℂ ↦ (1 - c * z)⁻¹) 0 :=
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv (by simp)
      have hev : (fun z : ℂ ↦ (1 - c * z)⁻¹) =ᶠ[𝓝 0]
          fun z : ℂ ↦ 1 + z * (c * (1 - c * z)⁻¹) := by
        have hopen : {z : ℂ | 1 - c * z ≠ 0} ∈ 𝓝 (0 : ℂ) :=
          (isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))).mem_nhds
            (by simp)
        filter_upwards [hopen] with z hz; field_simp [hz]; ring
      rw [taylorCoeffZero_congr hev, taylorCoeffZero_add_const_left (h := fun z ↦
          z * (c * (1 - c * z)⁻¹)) 1 (analyticAt_id.mul (analyticAt_const.mul han)),
        taylorCoeffZero_mul_id_succ (h := fun z ↦ c * (1 - c * z)⁻¹) (analyticAt_const.mul han),
        taylorCoeffZero_const_mul, taylorCoeffZero_inv_one_sub_mul c k, pow_succ, mul_comm]

/-- Explicit power-series coefficients $[z^k]\,z\Gamma(-n + z)$ at nonpositive integer poles. -/
theorem taylorCoeffZero_shiftedMulGamma_neg_nat (n k : ℕ) :
    taylorCoeffZero (shiftedMulGamma (-(n : ℂ))) k =
      ((-1 : ℂ) ^ n / (n.factorial : ℂ)) *
        ∑ m ∈ Finset.range (k + 1),
          ∑ idx ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range (k + 1)),
            if m + (∑ r : Fin n, idx r) = k then
              (iteratedDeriv m Complex.Gamma 1 / (m.factorial : ℂ)) *
                ∏ r : Fin n, (((r.1 : ℂ) + 1) ^ (idx r))⁻¹
            else 0 := by
  have hev : shiftedMulGamma (-(n : ℂ)) =ᶠ[𝓝 0]
      fun z : ℂ ↦ ((-1 : ℂ) ^ n / (n.factorial : ℂ)) *
        (Complex.Gamma (1 + z) * ∏ r : Fin n, (1 - (((r.1 : ℂ) + 1)⁻¹) * z)⁻¹) := by
    refine (shiftedMulGamma_neg_nat_eventuallyEq n).trans (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have hprod_id : (∏ r ∈ Finset.range n, (z - ((r : ℂ) + 1))) =
        ((-1 : ℂ) ^ n * (n.factorial : ℂ)) *
          ∏ r : Fin n, (1 - (((r.1 : ℂ) + 1)⁻¹) * z) := by
      rw [← Fin.prod_univ_eq_prod_range]
      have hfac : ((-1 : ℂ) ^ n * (n.factorial : ℂ)) = ∏ r : Fin n, (-((r.1 : ℂ) + 1)) := by
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [Fin.prod_univ_castSucc, Nat.factorial_succ, pow_succ]
          simp only [Fin.val_castSucc, Fin.val_last]; rw [← ihm]; push_cast; ring
      rw [hfac, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hr : ((r.1 : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r.1
      field_simp [hr]; ring
    rw [hprod_id, div_eq_mul_inv, mul_inv, mul_inv, ← inv_pow, inv_neg, inv_one,
      Finset.prod_inv_distrib]; ring
  rw [taylorCoeffZero_congr hev, taylorCoeffZero_const_mul]; congr 1
  have hF : ∀ r : Fin n, AnalyticAt ℂ (fun z : ℂ ↦ (1 - (((r.1 : ℂ) + 1)⁻¹) * z)⁻¹) 0 :=
    fun _ ↦ (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv (by simp)
  rw [taylorCoeffZero_mul analyticAt_Gamma_one_add
    (analyticAt_finset_prod Finset.univ fun r _ ↦ hF r) k]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmle := Finset.mem_range_succ_iff.mp hm
  rw [taylorCoeffZero_fintype_prod hF (M := k) (by omega), Finset.mul_sum,
    taylorCoeffZero_def, iteratedDeriv_shift_zero]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  split_ifs
  · congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by rw [taylorCoeffZero_inv_one_sub_mul, inv_pow]
  · omega
  · omega
  · ring

/-- Residue formula $[z^0]\,z\Gamma(-n + z) = (-1)^n / n!$ for $n \in \mathbb{N}$. -/
theorem taylorCoeffZero_shiftedMulGamma_neg_nat_zero (n : ℕ) :
    taylorCoeffZero (shiftedMulGamma (-(n : ℂ))) 0 = (-1 : ℂ) ^ n / (n.factorial : ℂ) := by
  have hprod : (∏ r ∈ Finset.range n, ((0 : ℂ) - ((r : ℂ) + 1))) =
      (-1 : ℂ) ^ n * (n.factorial : ℂ) := by
    induction n with
    | zero => simp
    | succ m ihm =>
      rw [Finset.prod_range_succ, ihm, Nat.factorial_succ, pow_succ]; push_cast; ring
  rw [taylorCoeffZero_zero, (shiftedMulGamma_neg_nat_eventuallyEq n).self_of_nhds]; dsimp only
  rw [add_zero, Complex.Gamma_one, hprod, div_eq_mul_inv, mul_inv, ← inv_pow, inv_neg, inv_one,
    one_mul, div_eq_mul_inv]

/-- Subleading coefficient $[z^1]\,z\Gamma(z) = -\gamma$ at $u = 0$. -/
theorem taylorCoeffZero_shiftedMulGamma_zero_one :
    taylorCoeffZero (shiftedMulGamma 0) 1 = -(Real.eulerMascheroniConstant : ℂ) := by
  have hev : shiftedMulGamma 0 =ᶠ[𝓝 0] fun z : ℂ ↦ Complex.Gamma (1 + z) := by
    simpa using shiftedMulGamma_neg_nat_eventuallyEq 0
  rw [taylorCoeffZero_congr hev, taylorCoeffZero_def, Nat.factorial_one, Nat.cast_one, div_one,
    iteratedDeriv_shift_zero, iteratedDeriv_one, Complex.hasDerivAt_Gamma_one.deriv]

/-- Subleading coefficient $[z^1]\,z\Gamma(-n + z) = \frac{(-1)^n}{n!}(H_n - \gamma)$ for all
$n \in \mathbb{N}$, where $H_n = \sum_{j=1}^n \frac{1}{j}$ is the $n$-th harmonic number. -/
theorem taylorCoeffZero_shiftedMulGamma_neg_nat_one (n : ℕ) :
    taylorCoeffZero (shiftedMulGamma (-(n : ℂ))) 1 =
      ((-1 : ℂ) ^ n / (n.factorial : ℂ)) *
        ((harmonic n : ℂ) - (Real.eulerMascheroniConstant : ℂ)) := by
  induction n with
  | zero => simp [taylorCoeffZero_shiftedMulGamma_zero_one]
  | succ m ihm =>
    have hev : (fun z : ℂ ↦ (z - ((m : ℂ) + 1)) * shiftedMulGamma (-((m + 1 : ℕ) : ℂ)) z) =ᶠ[𝓝 0]
        shiftedMulGamma (-(m : ℂ)) := by
      filter_upwards [shiftedMulGamma_neg_nat_eventuallyEq (m + 1),
        shiftedMulGamma_neg_nat_eventuallyEq m, Metric.ball_mem_nhds (0 : ℂ) zero_lt_one]
        with z hz1 hz2 hball
      rw [hz1, hz2, Finset.prod_range_succ]
      have hne : z - ((m : ℂ) + 1) ≠ 0 := fun hsub ↦ by
        rw [Metric.mem_ball, dist_zero_right, sub_eq_zero.mp hsub] at hball
        linarith [hball, one_le_norm_nat_add_one m]
      field_simp [hne]
    have hmul := taylorCoeffZero_congr hev 1
    have hd_lin : taylorCoeffZero (fun z : ℂ ↦ z - ((m : ℂ) + 1)) 1 = 1 := by
      rw [taylorCoeffZero_one]; simp
    rw [taylorCoeffZero_mul (f := fun z ↦ z - ((m : ℂ) + 1))
      (analyticAt_id.sub analyticAt_const) (analyticAt_shiftedMulGamma (-((m + 1 : ℕ) : ℂ))) 1,
      Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self,
      taylorCoeffZero_zero, hd_lin,
      taylorCoeffZero_shiftedMulGamma_neg_nat_zero (m + 1), ihm] at hmul
    have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hfacm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    rw [Nat.factorial_succ, pow_succ] at hmul ⊢
    push_cast at hmul ⊢
    apply mul_left_cancel₀ (a := -((m : ℂ) + 1)) (neg_ne_zero.mpr hm1)
    rw [show ((0 : ℂ) - ((m : ℂ) + 1)) = -((m : ℂ) + 1) by ring] at hmul
    field_simp [hm1, hfacm] at hmul ⊢; linear_combination hmul

private lemma shiftedMulZeta_eq_mul_of_ne_one {u : ℂ} (hu : u ≠ 1) (z : ℂ) :
    shiftedMulZeta u z = z * riemannZeta (u + z) :=
  shiftedMul_regular_eq (analyticOn_riemannZeta u hu)
    (by rw [shiftedMulZeta_def]; simp) (fun _ hz ↦ shiftedMulZeta_of_ne_zero u hz) z

private lemma shiftedMulZeta_one_eq (z : ℂ) : shiftedMulZeta 1 z = riemannZeta₁ (1 + z) := by
  have hpunct : ∀ w : ℂ, w ≠ 0 → w * riemannZeta (1 + w) = riemannZeta₁ (1 + w) := fun w hw ↦ by
    rw [riemannZeta_eq_inv_sub_mul (by simp [hw] : (1 : ℂ) + w ≠ 1),
      show (1 : ℂ) + w - 1 = w by ring, ← mul_assoc, mul_inv_cancel₀ hw, one_mul]
  rcases eq_or_ne z 0 with rfl | hz
  · rw [shiftedMulZeta_def]; simp only [↓reduceIte, add_zero]
    have hev : (fun w : ℂ ↦ w * riemannZeta (1 + w)) =ᶠ[𝓝[≠] 0]
        fun w : ℂ ↦ riemannZeta₁ (1 + w) :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun w hw ↦ hpunct w hw
    have hcont : ContinuousAt (fun w : ℂ ↦ riemannZeta₁ (1 + w)) 0 :=
      (differentiable_riemannZeta₁.continuous.continuousAt).comp
        (f := fun w : ℂ ↦ 1 + w) (continuousAt_const.add continuousAt_id)
    exact ((by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun w : ℂ ↦ riemannZeta₁ (1 + w)) (𝓝[≠] 0) (𝓝 (riemannZeta₁ 1))).congr'
        hev.symm).limUnder_eq
  · rw [shiftedMulZeta_of_ne_zero 1 hz, hpunct z hz]

/-- For every $u \in \mathbb{C}$, `shiftedMulZeta u` is complex-analytic at $z = 0$. -/
theorem analyticAt_shiftedMulZeta (u : ℂ) : AnalyticAt ℂ (shiftedMulZeta u) 0 := by
  rcases eq_or_ne u 1 with rfl | hu
  · rw [funext shiftedMulZeta_one_eq]
    exact (differentiable_riemannZeta₁.analyticAt (1 + 0)).comp
      (f := fun z : ℂ ↦ 1 + z) (analyticAt_const.add analyticAt_id)
  · rw [funext (shiftedMulZeta_eq_mul_of_ne_one hu)]
    exact analyticAt_id.mul ((analyticOn_riemannZeta (u + 0) (by simpa using hu)).comp
      (f := fun z : ℂ ↦ u + z) (analyticAt_const.add analyticAt_id))

/-- At a non-pole $u \ne 1$, $[z^0]\,z\zeta(u + z) = 0$. -/
theorem taylorCoeffZero_shiftedMulZeta_zero_of_ne_one {u : ℂ} (hu : u ≠ 1) :
    taylorCoeffZero (shiftedMulZeta u) 0 = 0 := by
  rw [taylorCoeffZero_zero, shiftedMulZeta_eq_mul_of_ne_one hu 0, zero_mul]

/-- At a non-pole $u \ne 1$, $[z^{k+1}]\,z\zeta(u + z) = \zeta^{(k)}(u) / k!$. -/
theorem taylorCoeffZero_shiftedMulZeta_succ_of_ne_one {u : ℂ} (hu : u ≠ 1) (k : ℕ) :
    taylorCoeffZero (shiftedMulZeta u) (k + 1) =
      iteratedDeriv k riemannZeta u / (k.factorial : ℂ) := by
  have hZ : AnalyticAt ℂ (fun z : ℂ ↦ riemannZeta (u + z)) 0 :=
    (analyticOn_riemannZeta (u + 0) (by simpa using hu)).comp (f := fun z : ℂ ↦ u + z)
      (analyticAt_const.add analyticAt_id)
  rw [funext (shiftedMulZeta_eq_mul_of_ne_one hu), taylorCoeffZero_mul_id_succ hZ k,
    taylorCoeffZero_def, iteratedDeriv_shift_zero]

/-- At a non-pole $u \ne 1$, $[z^1]\,z\zeta(u + z) = \zeta(u)$. -/
theorem taylorCoeffZero_shiftedMulZeta_one_of_ne_one {u : ℂ} (hu : u ≠ 1) :
    taylorCoeffZero (shiftedMulZeta u) 1 = riemannZeta u := by
  simpa using taylorCoeffZero_shiftedMulZeta_succ_of_ne_one hu 0

/-- At a non-pole $u \ne 1$, $[z^2]\,z\zeta(u + z) = \zeta'(u)$. -/
theorem taylorCoeffZero_shiftedMulZeta_two_of_ne_one {u : ℂ} (hu : u ≠ 1) :
    taylorCoeffZero (shiftedMulZeta u) 2 = deriv riemannZeta u := by
  simpa using taylorCoeffZero_shiftedMulZeta_succ_of_ne_one hu 1

/-- Taylor coefficients $[z^k]\,z\zeta(u + z)$ for $u \ne 1$ and all $k \ge 0$. -/
theorem taylorCoeffZero_shiftedMulZeta_of_ne_one {u : ℂ} (hu : u ≠ 1) (k : ℕ) :
    taylorCoeffZero (shiftedMulZeta u) k =
      if k = 0 then 0 else iteratedDeriv (k - 1) riemannZeta u / ((k - 1).factorial : ℂ) := by
  cases k with
  | zero => simp [taylorCoeffZero_shiftedMulZeta_zero_of_ne_one hu]
  | succ m => simp [taylorCoeffZero_shiftedMulZeta_succ_of_ne_one hu m]

/-- Residue $[z^0]\,z\zeta(1 + z) = 1$ at the simple pole $u = 1$. -/
theorem taylorCoeffZero_shiftedMulZeta_one_zero :
    taylorCoeffZero (shiftedMulZeta 1) 0 = 1 := by
  rw [taylorCoeffZero_zero, shiftedMulZeta_one_eq, add_zero, riemannZeta₁_one]

/-- Higher Laurent coefficients $[z^{k+1}]\,z\zeta(1 + z) = \zeta_0^{(k)}(1) / k!$ at $u = 1$. -/
theorem taylorCoeffZero_shiftedMulZeta_one_succ (k : ℕ) :
    taylorCoeffZero (shiftedMulZeta 1) (k + 1) =
      iteratedDeriv k riemannZeta₀ 1 / (k.factorial : ℂ) := by
  have heq : shiftedMulZeta 1 = fun z : ℂ ↦ 1 + z * riemannZeta₀ (1 + z) := by
    ext z; rw [shiftedMulZeta_one_eq, riemannZeta₁]; ring_nf
  have hZ0 : AnalyticAt ℂ (fun z : ℂ ↦ riemannZeta₀ (1 + z)) 0 :=
    (differentiable_riemannZeta₀.analyticAt (1 + 0)).comp (f := fun z : ℂ ↦ 1 + z)
      (analyticAt_const.add analyticAt_id)
  rw [heq, taylorCoeffZero_add_const_left (h := fun z ↦ z * riemannZeta₀ (1 + z)) 1
      (analyticAt_id.mul hZ0),
    taylorCoeffZero_mul_id_succ hZ0 k, taylorCoeffZero_def, iteratedDeriv_shift_zero]

/-- Constant-term Laurent coefficient $[z^1]\,z\zeta(1 + z) = \gamma$ at $u = 1$. -/
theorem taylorCoeffZero_shiftedMulZeta_one_one :
    taylorCoeffZero (shiftedMulZeta 1) 1 = (Real.eulerMascheroniConstant : ℂ) := by
  simpa [riemannZeta₀_one] using taylorCoeffZero_shiftedMulZeta_one_succ 0

/-! ### Mellin--Barnes kernel, vertical strip decay, and integral representation -/

private noncomputable def gammaZetaProd (ℓ : ℕ) (α : Fin ℓ → ℂ) (w : ℂ) : ℂ :=
  Complex.Gamma w * ∏ j : Fin ℓ, riemannZeta (w + 1 - α j)

private noncomputable def mellinKernel (ℓ : ℕ) (α : Fin ℓ → ℂ) (t : ℝ) (w : ℂ) : ℂ :=
  gammaZetaProd ℓ α w * (t : ℂ) ^ (-w)

private lemma analyticAt_gammaZetaProd {ℓ : ℕ} {α : Fin ℓ → ℂ} {s : ℂ}
    (hsG : ∀ n : ℕ, s ≠ -(n : ℂ)) (hsZ : ∀ j : Fin ℓ, s ≠ α j) :
    AnalyticAt ℂ (gammaZetaProd ℓ α) s := by
  refine (Complex.analyticAt_Gamma hsG).mul (analyticAt_finset_prod Finset.univ fun j _ ↦ ?_)
  have hne : s + 1 - α j ≠ 1 := fun h1 ↦ hsZ j (by linear_combination h1)
  exact (analyticOn_riemannZeta (s + 1 - α j) hne).comp
    (f := fun w : ℂ ↦ w + 1 - α j) ((analyticAt_id.add analyticAt_const).sub analyticAt_const)

private lemma analyticAt_mellinKernel {ℓ : ℕ} {α : Fin ℓ → ℂ} {t : ℝ} (ht : 0 < t) {s : ℂ}
    (hsG : ∀ n : ℕ, s ≠ -(n : ℂ)) (hsZ : ∀ j : Fin ℓ, s ≠ α j) :
    AnalyticAt ℂ (mellinKernel ℓ α t) s := by
  refine (analyticAt_gammaZetaProd hsG hsZ).mul ?_
  rw [show (fun w : ℂ ↦ (t : ℂ) ^ (-w)) = fun w ↦ Complex.exp (Complex.log (t : ℂ) * (-w))
    from funext fun _ ↦ Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') _]
  exact (analyticAt_const.mul analyticAt_id.neg).cexp

private lemma norm_Gamma_le_add_nat :
    ∀ (K : ℕ) {w : ℂ}, 1 ≤ |w.im| → ‖Complex.Gamma w‖ ≤ ‖Complex.Gamma (w + (K : ℂ))‖
  | 0, _, _ => by simp
  | m + 1, w, hw => by
      have h1 : 1 ≤ ‖w + (m : ℂ)‖ := hw.trans (by simpa using Complex.abs_im_le_norm (w + (m : ℂ)))
      have hne : w + (m : ℂ) ≠ 0 := fun h0 ↦ by simp [h0] at h1; linarith
      calc ‖Complex.Gamma w‖ ≤ ‖Complex.Gamma (w + (m : ℂ))‖ := norm_Gamma_le_add_nat m hw
        _ ≤ ‖w + (m : ℂ)‖ * ‖Complex.Gamma (w + (m : ℂ))‖ :=
          le_mul_of_one_le_left (norm_nonneg _) h1
        _ = ‖Complex.Gamma (w + ((m + 1 : ℕ) : ℂ))‖ := by
          rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one (w + (m : ℂ)) hne, norm_mul]

private lemma exists_strip_exp_decay (ℓ : ℕ) (α : Fin ℓ → ℂ) (a b : ℝ) :
    ∃ C Y₀ : ℝ, 0 < C ∧ 1 ≤ Y₀ ∧ ∀ w : ℂ, a ≤ w.re → w.re ≤ b → Y₀ ≤ |w.im| →
      ‖gammaZetaProd ℓ α w‖ ≤ C * Real.exp (-(Real.pi / 4 * |w.im|)) := by
  set K : ℕ := Nat.ceil (1 - a) + 1
  set B : ℝ := max 1 (b + (K : ℝ))
  obtain ⟨_, cG, _, hcG_pos, hG_strip⟩ :=
    RiemannZeta.exists_stirling_bounds_on_strip (B := B) (by linarith [le_max_left 1 (b + K)])
  set MG : ℕ := Nat.ceil B
  set Rre : ℝ := ∑ i : Fin ℓ, |(α i).re|
  set Y₀ : ℝ := 1 + ∑ i : Fin ℓ, |(α i).im|
  have hY₀ : 1 ≤ Y₀ := by
    linarith [Finset.sum_nonneg (s := Finset.univ) fun (i : Fin ℓ) _ ↦ abs_nonneg (α i).im]
  obtain ⟨Cζ, Aζ, hCζ_pos, _, hζ_strip⟩ :=
    RiemannZeta.exists_norm_riemannZeta_le_on_strip (a + 1 - Rre) (b + 1 + Rre)
  set Mζ : ℕ := Nat.ceil Aζ; set Mtot : ℕ := MG + ℓ * Mζ; set c₀ : ℝ := Real.pi / 4
  have hc₀ : 0 < c₀ := by positivity
  set C : ℝ := cG * (Cζ * Y₀ ^ Mζ) ^ ℓ * ((Mtot.factorial : ℝ) / c₀ ^ Mtot) * Real.exp c₀
  refine ⟨C, Y₀, by positivity, hY₀, fun w hwa hwb hwY ↦ ?_⟩
  have hwK_lo : (1 / 4 : ℝ) ≤ (w + (K : ℂ)).re := by
    have : (w + (K : ℂ)).re = w.re + (Nat.ceil (1 - a) : ℝ) + 1 := by simp [K]; ring
    linarith [Nat.le_ceil (1 - a)]
  have hwK_hi : (w + (K : ℂ)).re ≤ B := by
    have : (w + (K : ℂ)).re = w.re + (K : ℝ) := by simp
    linarith [le_max_right 1 (b + (K : ℝ))]
  have hGw : ‖Complex.Gamma w‖ ≤ cG * (1 + |w.im|) ^ MG * Real.exp (-Real.pi * |w.im| / 2) := by
    have hst := (hG_strip (w + (K : ℂ)) hwK_lo hwK_hi).2
    simp only [add_im, natCast_im, add_zero] at hst
    have hpow : (1 + |w.im|) ^ ((w + (K : ℂ)).re - 1 / 2) ≤ (1 + |w.im|) ^ MG := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le
        (by linarith [abs_nonneg w.im]) (by linarith [Nat.le_ceil B, hwK_hi])
    exact (norm_Gamma_le_add_nat K (hY₀.trans hwY)).trans (hst.trans (by gcongr))
  have hζ_prod : ‖∏ j : Fin ℓ, riemannZeta (w + 1 - α j)‖ ≤
      (Cζ * Y₀ ^ Mζ) ^ ℓ * (1 + |w.im|) ^ (ℓ * Mζ) := by
    rw [norm_prod, mul_comm ℓ Mζ, pow_mul, ← mul_pow]
    calc ∏ j : Fin ℓ, ‖riemannZeta (w + 1 - α j)‖
        ≤ ∏ _ : Fin ℓ, (Cζ * Y₀ ^ Mζ) * (1 + |w.im|) ^ Mζ := by
          gcongr with j _
          · have hj_re : |(α j).re| ≤ Rre := Finset.single_le_sum
              (f := fun i : Fin ℓ ↦ |(α i).re|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
            have hj_im : |(α j).im| ≤ Y₀ - 1 := by
              linarith [Finset.single_le_sum (f := fun i : Fin ℓ ↦ |(α i).im|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)]
            have him_eq : (w + 1 - α j).im = w.im - (α j).im := by simp
            have him1 : 1 ≤ |(w + 1 - α j).im| := by
              rw [him_eq]; linarith [abs_sub_abs_le_abs_sub w.im (α j).im]
            have h1im : 1 + |(w + 1 - α j).im| ≤ Y₀ * (1 + |w.im|) := by
              rw [him_eq]; nlinarith [abs_sub w.im (α j).im, abs_nonneg w.im]
            have hbase : 1 ≤ Y₀ * (1 + |w.im|) := by nlinarith [abs_nonneg w.im]
            calc ‖riemannZeta (w + 1 - α j)‖ ≤ Cζ * (1 + |(w + 1 - α j).im|) ^ Aζ :=
                  hζ_strip (w + 1 - α j) (by simp; linarith [le_abs_self (α j).re, hj_re])
                    (by simp; linarith [neg_abs_le (α j).re, hj_re]) him1
              _ ≤ Cζ * (Y₀ * (1 + |w.im|)) ^ Aζ := by gcongr
              _ ≤ Cζ * (Y₀ * (1 + |w.im|)) ^ (Mζ : ℝ) := by gcongr; exact Nat.le_ceil Aζ
              _ = (Cζ * Y₀ ^ Mζ) * (1 + |w.im|) ^ Mζ := by rw [Real.rpow_natCast, mul_pow]; ring
      _ = (Cζ * Y₀ ^ Mζ * (1 + |w.im|) ^ Mζ) ^ ℓ := by simp
  have hpoly_exp : (1 + |w.im|) ^ Mtot ≤
      ((Mtot.factorial : ℝ) / c₀ ^ Mtot) * Real.exp (c₀ * (1 + |w.im|)) := by
    have hp := Real.pow_div_factorial_le_exp (x := c₀ * (1 + |w.im|)) (by positivity) Mtot
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos Mtot))] at hp
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc₀ Mtot)]; linear_combination hp
  have hexp_merge : Real.exp (c₀ * (1 + |w.im|)) * Real.exp (-Real.pi * |w.im| / 2) =
      Real.exp c₀ * Real.exp (-(c₀ * |w.im|)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp [c₀]; ring
  rw [gammaZetaProd, norm_mul]
  calc ‖Complex.Gamma w‖ * ‖∏ j : Fin ℓ, riemannZeta (w + 1 - α j)‖
      ≤ (cG * (1 + |w.im|) ^ MG * Real.exp (-Real.pi * |w.im| / 2)) *
          ((Cζ * Y₀ ^ Mζ) ^ ℓ * (1 + |w.im|) ^ (ℓ * Mζ)) :=
        mul_le_mul hGw hζ_prod (norm_nonneg _) (by positivity)
    _ = cG * (Cζ * Y₀ ^ Mζ) ^ ℓ * (1 + |w.im|) ^ Mtot * Real.exp (-Real.pi * |w.im| / 2) := by
        rw [show Mtot = MG + ℓ * Mζ from rfl, pow_add]; ring
    _ ≤ cG * (Cζ * Y₀ ^ Mζ) ^ ℓ * (((Mtot.factorial : ℝ) / c₀ ^ Mtot) *
          Real.exp (c₀ * (1 + |w.im|))) * Real.exp (-Real.pi * |w.im| / 2) := by gcongr
    _ = C * Real.exp (-(c₀ * |w.im|)) := by
        dsimp only [C]
        linear_combination
          cG * (Cζ * Y₀ ^ Mζ) ^ ℓ * ((Mtot.factorial : ℝ) / c₀ ^ Mtot) * hexp_merge

private lemma exists_vertical_bound (ℓ : ℕ) (α : Fin ℓ → ℂ) {σ : ℝ}
    (hσG : ∀ n : ℕ, σ ≠ -(n : ℝ)) (hσZ : ∀ j : Fin ℓ, σ ≠ (α j).re) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ,
      ‖gammaZetaProd ℓ α ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C * Real.exp (-(Real.pi / 4 * |y|)) := by
  obtain ⟨C₁, Y₀, hC₁, _, hstrip⟩ := exists_strip_exp_decay ℓ α σ σ
  have hline : Continuous (fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * I) := by fun_prop
  have hcont : Continuous (fun y : ℝ ↦ gammaZetaProd ℓ α ((σ : ℂ) + (y : ℂ) * I)) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (analyticAt_gammaZetaProd (fun n hn ↦ hσG n (by simpa using congrArg Complex.re hn))
        (fun j hj ↦ hσZ j (by simpa using congrArg Complex.re hj))).continuousAt.comp
        (f := fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * I) hline.continuousAt
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-Y₀) Y₀) (f := fun y : ℝ ↦ gammaZetaProd ℓ α ((σ : ℂ) + (y : ℂ) * I))
    hcont.continuousOn
  set C : ℝ := max C₁ (max 1 M₀ * Real.exp (Real.pi / 4 * Y₀))
  refine ⟨C, lt_of_lt_of_le hC₁ (le_max_left _ _), fun y ↦ ?_⟩
  rcases le_or_gt Y₀ |y| with hy | hy
  · have h1 := hstrip ((σ : ℂ) + (y : ℂ) * I) (by simp) (by simp) (by simpa using hy)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hleM : ‖gammaZetaProd ℓ α ((σ : ℂ) + (y : ℂ) * I)‖ ≤ max 1 M₀ :=
      (hM₀ y ⟨by linarith [(abs_lt.mp hy).1], (abs_lt.mp hy).2.le⟩).trans (le_max_right 1 M₀)
    have hexp : 1 ≤ Real.exp (Real.pi / 4 * Y₀) * Real.exp (-(Real.pi / 4 * |y|)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith [Real.pi_pos]
    calc ‖gammaZetaProd ℓ α ((σ : ℂ) + (y : ℂ) * I)‖
        ≤ max 1 M₀ * (Real.exp (Real.pi / 4 * Y₀) * Real.exp (-(Real.pi / 4 * |y|))) := by
          simpa using mul_le_mul hleM hexp zero_le_one (by positivity)
      _ = (max 1 M₀ * Real.exp (Real.pi / 4 * Y₀)) * Real.exp (-(Real.pi / 4 * |y|)) := by ring
      _ ≤ C * Real.exp (-(Real.pi / 4 * |y|)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma integrable_and_norm_mellinKernel_vertical (ℓ : ℕ) (α : Fin ℓ → ℂ) {σ : ℝ}
    (hσG : ∀ n : ℕ, σ ≠ -(n : ℝ)) (hσZ : ∀ j : Fin ℓ, σ ≠ (α j).re) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {t : ℝ}, 0 < t →
      Integrable (fun y : ℝ ↦ mellinKernel ℓ α t ((σ : ℂ) + (y : ℂ) * I)) volume ∧
        ‖∫ y : ℝ, mellinKernel ℓ α t ((σ : ℂ) + (y : ℂ) * I)‖ ≤ K * t ^ (-σ) := by
  obtain ⟨C, hC, hbound⟩ := exists_vertical_bound ℓ α hσG hσZ
  have hint : Integrable (fun y : ℝ ↦ Real.exp (-(Real.pi / 4 * |y|))) :=
    TauCeti.integrable_exp_neg_mul_abs (by positivity)
  refine ⟨C * ∫ y : ℝ, Real.exp (-(Real.pi / 4 * |y|)),
    mul_nonneg hC.le (integral_nonneg fun _ ↦ (Real.exp_pos _).le), fun {t} ht ↦ ?_⟩
  have hline : Continuous (fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * I) := by fun_prop
  have hcont : Continuous (fun y : ℝ ↦ mellinKernel ℓ α t ((σ : ℂ) + (y : ℂ) * I)) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (analyticAt_mellinKernel ht (fun n hn ↦ hσG n (by simpa using congrArg Complex.re hn))
        (fun j hj ↦ hσZ j (by simpa using congrArg Complex.re hj))).continuousAt.comp
        (f := fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * I) hline.continuousAt
  have hdom : ∀ y : ℝ, ‖mellinKernel ℓ α t ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      (C * t ^ (-σ)) * Real.exp (-(Real.pi / 4 * |y|)) := fun y ↦ by
    rw [mellinKernel, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
      show (-((σ : ℂ) + (y : ℂ) * I)).re = -σ by simp]
    linarith [mul_le_mul_of_nonneg_right (hbound y) (Real.rpow_pos_of_pos ht (-σ)).le]
  refine ⟨(hint.const_mul (C * t ^ (-σ))).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall hdom), ?_⟩
  exact (norm_integral_le_of_norm_le (hint.const_mul _)
    (Filter.Eventually.of_forall hdom)).trans_eq (by rw [integral_const_mul]; ring)

private lemma ofReal_prod_cpow :
    ∀ {ℓ : ℕ} (δ : Fin ℓ → ℕ+) (s : ℂ),
      (((∏ j : Fin ℓ, (δ j : ℕ) : ℕ) : ℂ)) ^ s = ∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ s
  | 0, _, _ => by simp
  | ℓ + 1, δ, s => by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Nat.cast_mul]
      have h1 : (((δ 0 : ℕ) : ℂ)) = (((δ 0 : ℕ) : ℝ) : ℂ) := by simp
      have h2 : (((∏ i : Fin ℓ, (δ i.succ : ℕ) : ℕ) : ℂ)) =
          ((((∏ i : Fin ℓ, (δ i.succ : ℕ) : ℕ) : ℝ) : ℂ)) := by simp
      rw [h1, h2, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity), ← h1, ← h2,
        ofReal_prod_cpow (fun i ↦ δ i.succ) s]

private lemma tsum_pnat_cpow {u : ℂ} (hu : 1 < u.re) :
    (∑' d : ℕ+, ((d : ℕ) : ℂ) ^ (-u)) = riemannZeta u := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hu, ← Equiv.pnatEquivNat.tsum_eq]
  refine tsum_congr fun d ↦ ?_
  rw [show (Equiv.pnatEquivNat d : ℂ) + 1 = ((d : ℕ) : ℂ) by exact_mod_cast PNat.natPred_add_one d,
    one_div, Complex.cpow_neg]

private noncomputable def mellinSeriesTerm (ℓ : ℕ) (α : Fin ℓ → ℂ) (t σ : ℝ)
    (δ : Fin ℓ → ℕ+) (y : ℝ) : ℂ :=
  (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ (α j - 1 - ((σ : ℂ) + (y : ℂ) * I))) *
    (Complex.Gamma ((σ : ℂ) + (y : ℂ) * I) * (t : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)))

private lemma norm_mellinSeriesTerm (ℓ : ℕ) (α : Fin ℓ → ℂ) {t : ℝ} (ht : 0 < t) (σ : ℝ)
    (δ : Fin ℓ → ℕ+) (y : ℝ) : ‖mellinSeriesTerm ℓ α t σ δ y‖ =
      (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ ((α j).re - 1 - σ)) *
        (t ^ (-σ) * ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * I)‖) := by
  rw [mellinSeriesTerm, norm_mul, norm_mul, norm_prod, Complex.norm_cpow_eq_rpow_re_of_pos ht,
    show (-((σ : ℂ) + (y : ℂ) * I)).re = -σ by simp,
    show (∏ x : Fin ℓ, ‖((δ x : ℕ) : ℂ) ^ (α x - 1 - ((σ : ℂ) + (y : ℂ) * I))‖) =
      ∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ ((α j).re - 1 - σ) from Finset.prod_congr rfl fun j _ ↦ by
        rw [Complex.norm_natCast_cpow_of_pos (δ j).pos]; congr 1; simp]
  ring

private lemma multiZ_eq_vertical_integral (ℓ : ℕ) (α : Fin ℓ → ℂ) {t σ : ℝ}
    (ht : 0 < t) (hσ0 : 0 < σ) (hσα : ∀ j : Fin ℓ, (α j).re < σ) :
    multiZ ℓ α t =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ, mellinKernel ℓ α t ((σ : ℂ) + (y : ℂ) * I) := by
  have hterm : ∀ δ : Fin ℓ → ℕ+,
      (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ (α j - 1)) *
          Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) =
        (2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ, mellinSeriesTerm ℓ α t σ δ y := fun δ ↦ by
    set u : ℝ := ((∏ j : Fin ℓ, (δ j : ℕ) : ℕ) : ℝ) * t
    have hu : 0 < u := mul_pos (Nat.cast_pos.mpr (Finset.prod_pos fun j _ ↦ (δ j).pos)) ht
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hexp : Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) =
        (2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ, (u : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)) *
          Complex.Gamma ((σ : ℂ) + (y : ℂ) * I) := by
      rw [show Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) = (Real.exp (-u) : ℂ)
        from by rw [Complex.ofReal_exp]; congr 1; simp [u], eq_inv_mul_iff_mul_eq₀ h2pi]
      simpa [mul_assoc] using (Complex.integral_cpow_neg_mul_Gamma hσ0 hu).symm
    rw [hexp, ← mul_assoc, mul_comm _ (2 * (Real.pi : ℂ))⁻¹, mul_assoc, ← integral_const_mul]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    set w : ℂ := (σ : ℂ) + (y : ℂ) * I
    have hu_cpow : (u : ℂ) ^ (-w) = (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ (-w)) * (t : ℂ) ^ (-w) := by
      rw [show (u : ℂ) = (((∏ j : Fin ℓ, (δ j : ℕ) : ℕ) : ℝ) : ℂ) * (t : ℂ) by simp [u],
        Complex.mul_cpow_ofReal_nonneg (by positivity) ht.le, Complex.ofReal_natCast,
        ofReal_prod_cpow δ (-w)]
    have hmerge : (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ (α j - 1)) *
        (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ (-w)) = ∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ (α j - 1 - w) := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ by
        rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (δ j).ne_zero), ← sub_eq_add_neg]
    dsimp only; rw [mellinSeriesTerm, hu_cpow]
    linear_combination (Complex.Gamma w * (t : ℂ) ^ (-w)) * hmerge
  have hG_int : Integrable (fun y : ℝ ↦ ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * I)‖) :=
    (Complex.verticalIntegrable_Gamma (σ := σ) fun n hn ↦ by linarith).norm.congr
      (Filter.Eventually.of_forall fun y ↦ by simp [mul_comm])
  have hF_int : ∀ δ : Fin ℓ → ℕ+, Integrable (mellinSeriesTerm ℓ α t σ δ) := fun δ ↦ by
    have hline : Continuous (fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * I) := by fun_prop
    have han : ∀ y : ℝ, AnalyticAt ℂ (fun w : ℂ ↦
        (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ (α j - 1 - w)) *
          (Complex.Gamma w * (t : ℂ) ^ (-w))) ((σ : ℂ) + (y : ℂ) * I) := fun y ↦ by
      refine (analyticAt_finset_prod Finset.univ fun j _ ↦ ?_).mul ?_
      · rw [show (fun w : ℂ ↦ ((δ j : ℕ) : ℂ) ^ (α j - 1 - w)) =
          fun w : ℂ ↦ Complex.exp (Complex.log ((δ j : ℕ) : ℂ) * (α j - 1 - w)) from
            funext fun _ ↦ Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (δ j).ne_zero) _]
        exact (analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).cexp
      · refine (Complex.analyticAt_Gamma fun n hn ↦ by
            have := congrArg Complex.re hn; simp at this; linarith).mul ?_
        rw [show (fun w : ℂ ↦ (t : ℂ) ^ (-w)) = fun w ↦ Complex.exp (Complex.log (t : ℂ) * (-w))
          from funext fun _ ↦ Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') _]
        exact (analyticAt_const.mul analyticAt_id.neg).cexp
    have hcont : Continuous (mellinSeriesTerm ℓ α t σ δ) := continuous_iff_continuousAt.mpr fun y ↦
      (han y).continuousAt.comp (f := fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * I) hline.continuousAt
    exact ((hG_int.const_mul (t ^ (-σ))).const_mul
      (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ ((α j).re - 1 - σ))).mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ (norm_mellinSeriesTerm ℓ α ht σ δ y).le)
  have hF_sum : Summable (fun δ : Fin ℓ → ℕ+ ↦ ∫ y : ℝ, ‖mellinSeriesTerm ℓ α t σ δ y‖) := by
    refine ((summable_pi_pnat_prod_real (fun j d ↦ ((d : ℕ) : ℝ) ^ ((α j).re - 1 - σ))
      fun j ↦ summable_pnat_rpow (by linarith [hσα j])).mul_right (∫ y : ℝ, t ^ (-σ) *
        ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * I)‖)).congr fun δ ↦ ?_
    rw [← integral_const_mul]; exact (integral_congr_ae (Filter.Eventually.of_forall fun y ↦
      norm_mellinSeriesTerm ℓ α ht σ δ y)).symm
  rw [multiZ_def, tsum_congr hterm, tsum_mul_left,
    integral_tsum_of_summable_integral_norm hF_int hF_sum]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  set w : ℂ := (σ : ℂ) + (y : ℂ) * I; simp only [mellinSeriesTerm, tsum_mul_right]
  have hs : ∀ j : Fin ℓ, Summable (fun d : ℕ+ ↦ ((d : ℕ) : ℂ) ^ (α j - 1 - w)) := fun j ↦
    Summable.of_norm <| (summable_pnat_rpow (p := (α j).re - 1 - σ)
      (by linarith [hσα j])).congr fun d ↦ by
      rw [Complex.norm_natCast_cpow_of_pos d.pos]; congr 1; simp [w]
  rw [(hasSum_pi_pnat_prod (fun j d ↦ ((d : ℕ) : ℂ) ^ (α j - 1 - w)) hs).tsum_eq]
  have hz : (∏ j : Fin ℓ, ∑' d : ℕ+, ((d : ℕ) : ℂ) ^ (α j - 1 - w)) =
      ∏ j : Fin ℓ, riemannZeta (w + 1 - α j) := Finset.prod_congr rfl fun j _ ↦ by
    rw [tsum_congr (fun _ ↦ by congr 1; ring :
      ∀ d : ℕ+, ((d : ℕ) : ℂ) ^ (α j - 1 - w) = ((d : ℕ) : ℂ) ^ (-(w + 1 - α j))),
      tsum_pnat_cpow (by simp [w]; linarith [hσα j])]
  rw [hz, mellinKernel, gammaZetaProd]; ring

/-! ### Higher-order residue formula, rectangular contour shift, and complete expansion -/

private lemma taylorCoeffZero_cexp_mul (c : ℂ) (b : ℕ) :
    taylorCoeffZero (fun z : ℂ ↦ Complex.exp (c * z)) b = c ^ b / (b.factorial : ℂ) := by
  have hit : ∀ (m : ℕ) (z : ℂ),
      iteratedDeriv m (fun w : ℂ ↦ Complex.exp (c * w)) z = c ^ m * Complex.exp (c * z) := by
    intro m; induction m with
    | zero => intro z; simp
    | succ k ih =>
      intro z; rw [iteratedDeriv_succ, funext ih]
      have hd : HasDerivAt (fun w : ℂ ↦ c ^ k * Complex.exp (c * w))
          (c ^ k * (Complex.exp (c * z) * c)) z :=
        (((hasDerivAt_id z).const_mul c).cexp.congr_deriv
          (by dsimp only [id_eq]; ring)).const_mul (c ^ k)
      rw [hd.deriv, pow_succ]; ring
  rw [taylorCoeffZero_def, hit b 0, mul_zero, Complex.exp_zero, mul_one]

private noncomputable def residueAuxFun (ℓ : ℕ) (α : Fin ℓ → ℂ) (t : ℝ) (a z : ℂ) : ℂ :=
  ((t : ℂ) ^ a) *
    (Complex.exp ((Real.log (1 / t) : ℂ) * z) *
      (shiftedMulGamma (-a) z * ∏ j : Fin ℓ, shiftedMulZeta (-a + 1 - α j) z))

private lemma analyticAt_residueAuxFun (ℓ : ℕ) (α : Fin ℓ → ℂ) (t : ℝ) (a : ℂ) :
    AnalyticAt ℂ (residueAuxFun ℓ α t a) 0 :=
  analyticAt_const.mul <| ((analyticAt_const.mul analyticAt_id).cexp).mul <|
    (analyticAt_shiftedMulGamma (-a)).mul
      (analyticAt_finset_prod Finset.univ fun j _ ↦ analyticAt_shiftedMulZeta (-a + 1 - α j))

private lemma mellinKernel_eq_zpow_mul_residueAuxFun (ℓ : ℕ) (α : Fin ℓ → ℂ) {t : ℝ}
    (ht : 0 < t) (a : ℂ) {w : ℂ} (hw : w ≠ -a) :
    mellinKernel ℓ α t w =
      (w - (-a)) ^ (-((ℓ + 1 : ℕ) : ℤ)) * residueAuxFun ℓ α t a (w - (-a)) := by
  set z : ℂ := w - (-a)
  have hz : z ≠ 0 := sub_ne_zero.mpr hw
  have hw_eq : -a + z = w := by simp [z]
  have hG : shiftedMulGamma (-a) z = z * Complex.Gamma w := by
    rw [shiftedMulGamma_of_ne_zero (-a) hz, hw_eq]
  have heach : ∀ j : Fin ℓ, shiftedMulZeta (-a + 1 - α j) z = z * riemannZeta (w + 1 - α j) :=
    fun j ↦ by rw [shiftedMulZeta_of_ne_zero _ hz]; congr 2; linear_combination hw_eq
  have hZ : (∏ j : Fin ℓ, shiftedMulZeta (-a + 1 - α j) z) =
      z ^ ℓ * ∏ j : Fin ℓ, riemannZeta (w + 1 - α j) := by
    simp only [heach, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hpow : (t : ℂ) ^ (-w) = ((t : ℂ) ^ a) * Complex.exp ((Real.log (1 / t) : ℂ) * z) := by
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    rw [Complex.cpow_def_of_ne_zero ht0, Complex.cpow_def_of_ne_zero ht0, ← Complex.exp_add,
      ← Complex.ofReal_log ht.le, one_div, Real.log_inv, Complex.ofReal_neg]
    congr 1; linear_combination -(Real.log t : ℂ) * hw_eq
  have hcancel : (z ^ (ℓ + 1))⁻¹ * (z * (z ^ ℓ)) = 1 := by
    rw [← pow_succ', inv_mul_cancel₀ (pow_ne_zero _ hz)]
  rw [residueAuxFun, hG, hZ, zpow_neg, zpow_natCast, mellinKernel, gammaZetaProd, hpow]
  linear_combination
    (((t : ℂ) ^ a) * Complex.exp ((Real.log (1 / t) : ℂ) * z) *
      Complex.Gamma w * ∏ j : Fin ℓ, riemannZeta (w + 1 - α j)) * hcancel.symm

private lemma meromorphicAt_mellinKernel (ℓ : ℕ) (α : Fin ℓ → ℂ) {t : ℝ} (ht : 0 < t)
    (w₀ : ℂ) : MeromorphicAt (mellinKernel ℓ α t) w₀ := by
  refine MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr
    ⟨-((ℓ + 1 : ℕ) : ℤ), fun w ↦ residueAuxFun ℓ α t (-w₀) (w - w₀), ?_, ?_⟩
  · have h0 : AnalyticAt ℂ (residueAuxFun ℓ α t (-w₀)) (w₀ - w₀) := by
      rw [sub_self]; exact analyticAt_residueAuxFun ℓ α t (-w₀)
    exact h0.comp (f := fun w : ℂ ↦ w - w₀) (analyticAt_id.sub analyticAt_const)
  · filter_upwards [self_mem_nhdsWithin] with w hw
    simpa [smul_eq_mul] using
      mellinKernel_eq_zpow_mul_residueAuxFun ℓ α ht (-w₀) (by simpa using hw)

private lemma residue_mellinKernel (ℓ : ℕ) (α : Fin ℓ → ℂ) {t : ℝ} (ht : 0 < t) (a : ℂ) :
    TauCeti.Contour.residue (mellinKernel ℓ α t) (-a) =
      ∑ b ∈ Finset.range (ℓ + 1),
        multiZCoeff ℓ α a b * ((t : ℂ) ^ a) * ((Real.log (1 / t) : ℂ) ^ b) := by
  have hg_an : AnalyticAt ℂ (fun w : ℂ ↦ residueAuxFun ℓ α t a (w - (-a))) (-a) := by
    have h0 : AnalyticAt ℂ (residueAuxFun ℓ α t a) ((-a) - (-a)) := by
      rw [sub_self]; exact analyticAt_residueAuxFun ℓ α t a
    exact h0.comp (f := fun w : ℂ ↦ w - (-a)) (analyticAt_id.sub analyticAt_const)
  have hev : mellinKernel ℓ α t =ᶠ[𝓝[≠] (-a)]
      fun w : ℂ ↦ (w - (-a)) ^ (-((ℓ + 1 : ℕ) : ℤ)) • residueAuxFun ℓ α t a (w - (-a)) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
      using mellinKernel_eq_zpow_mul_residueAuxFun ℓ α ht a hw
  have hres := TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (n := -((ℓ + 1 : ℕ) : ℤ))
    (by omega) hg_an hev
  have hit_shift : iteratedDeriv ℓ (fun w : ℂ ↦ residueAuxFun ℓ α t a (w - (-a))) (-a) =
      iteratedDeriv ℓ (residueAuxFun ℓ α t a) 0 := by
    rw [show (fun w : ℂ ↦ residueAuxFun ℓ α t a (w - (-a))) =
        fun w : ℂ ↦ residueAuxFun ℓ α t a (w + a) from funext fun _ ↦ by ring_nf,
      iteratedDeriv_comp_add_const]; dsimp only; rw [neg_add_cancel]
  rw [show (-1 - (-((ℓ + 1 : ℕ) : ℤ))).toNat = ℓ by omega, hit_shift, smul_eq_mul,
    ← div_eq_inv_mul, ← taylorCoeffZero_def] at hres
  rw [hres]
  have hG_an := analyticAt_shiftedMulGamma (-a)
  have hZ_an : ∀ j : Fin ℓ, AnalyticAt ℂ (shiftedMulZeta (-a + 1 - α j)) 0 :=
    fun j ↦ analyticAt_shiftedMulZeta (-a + 1 - α j)
  have hP_an := analyticAt_finset_prod Finset.univ fun j _ ↦ hZ_an j
  unfold residueAuxFun
  rw [taylorCoeffZero_const_mul,
    taylorCoeffZero_mul (f := fun z ↦ Complex.exp ((Real.log (1 / t) : ℂ) * z))
      (g := fun z ↦ shiftedMulGamma (-a) z * ∏ j : Fin ℓ, shiftedMulZeta (-a + 1 - α j) z)
      ((analyticAt_const.mul analyticAt_id).cexp) (hG_an.mul hP_an) ℓ,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hble := Finset.mem_range_succ_iff.mp hb
  rw [taylorCoeffZero_cexp_mul,
    taylorCoeffZero_mul (f := shiftedMulGamma (-a))
      (g := fun z ↦ ∏ j : Fin ℓ, shiftedMulZeta (-a + 1 - α j) z) hG_an hP_an (ℓ - b)]
  have hp_step : ∀ p ∈ Finset.range (ℓ - b + 1),
      taylorCoeffZero (shiftedMulGamma (-a)) p *
          taylorCoeffZero (fun z ↦ ∏ j : Fin ℓ, shiftedMulZeta (-a + 1 - α j) z) (ℓ - b - p) =
        ∑ k ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ Finset.range (ℓ + 1)),
          if b + p + (∑ j : Fin ℓ, k j) = ℓ then
            taylorCoeffZero (shiftedMulGamma (-a)) p *
              ∏ j : Fin ℓ, taylorCoeffZero (shiftedMulZeta (-a + 1 - α j)) (k j)
          else 0 := fun p hp ↦ by
    have hple := Finset.mem_range_succ_iff.mp hp
    rw [taylorCoeffZero_fintype_prod hZ_an (M := ℓ) (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    split_ifs <;> [rfl; omega; omega; ring]
  rw [Finset.sum_congr rfl hp_step,
    Finset.sum_subset (Finset.range_mono (by omega : ℓ - b + 1 ≤ ℓ + 1)) (fun p _ hpnot ↦ by
      have : ℓ - b < p := by simp only [Finset.mem_range] at hpnot; omega
      exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega),
    multiZCoeff_def]
  ring

private lemma tendsto_horizontal_mellinKernel (ℓ : ℕ) (α : Fin ℓ → ℂ) {t a b : ℝ}
    (ht : 0 < t) (hab : a ≤ b) (sgn : ℝ) (hsgn : |sgn| = 1) :
    Tendsto (fun T : ℝ ↦ ∫ x : ℝ in a..b, mellinKernel ℓ α t ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
  obtain ⟨C, Y₀, _, _, hstrip⟩ := exists_strip_exp_decay ℓ α a b
  set Mt : ℝ := max (t ^ (-a)) (t ^ (-b))
  have ht_bd : ∀ x ∈ Set.Icc a b, t ^ (-x) ≤ Mt := fun x ⟨hxa, hxb⟩ ↦ by
    rcases le_or_gt t 1 with ht1 | ht1
    · exact (Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)).trans (le_max_left _ _)
  refine squeeze_zero_norm'
    (a := fun T : ℝ ↦ (b - a) * (C * Mt * Real.exp (-(Real.pi / 4 * T)))) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop Y₀] with T hT
    have hT0 : 0 ≤ T := by linarith
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * Mt *
      Real.exp (-(Real.pi / 4 * T))) fun x hx ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le hab] at hx
      have hxIcc : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2⟩
      rw [mellinKernel, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
        show (-((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)).re = -x by simp]
      have h1 := hstrip ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)
        (by simpa using hxIcc.1) (by simpa using hxIcc.2)
        (by simp [abs_mul, hsgn, abs_of_nonneg hT0]; linarith)
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add, abs_mul, hsgn, abs_of_nonneg hT0, one_mul] at h1
      calc ‖gammaZetaProd ℓ α ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ * t ^ (-x)
          ≤ (C * Real.exp (-(Real.pi / 4 * T))) * Mt :=
            mul_le_mul h1 (ht_bd x hxIcc) (by positivity) (by positivity)
        _ = C * Mt * Real.exp (-(Real.pi / 4 * T)) := by ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring_nf; rfl
  · have hexp0 : Tendsto (fun T : ℝ ↦ Real.exp (-(Real.pi / 4 * T))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (by positivity : 0 < Real.pi / 4)))
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hexp0.const_mul (C * Mt)).const_mul (b - a)

private lemma multiZ_eq_sum_add_shifted_integral (ℓ : ℕ) (α : Fin ℓ → ℂ) (N : ℕ) {η : ℝ}
    (hNη : (N : ℝ) < η) (hη1 : η < (N : ℝ) + 1)
    (hgap : ∀ j : Fin ℓ, (-α j).re ≤ (N : ℝ) ∨ η < (-α j).re) {t : ℝ} (ht : 0 < t) :
    multiZ ℓ α t -
        ∑ a ∈ multiZExpSet ℓ α N,
          ∑ b ∈ Finset.range (ℓ + 1),
            multiZCoeff ℓ α a b * ((t : ℂ) ^ a) * ((Real.log (1 / t) : ℂ) ^ b) =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ, mellinKernel ℓ α t (((-η : ℝ) : ℂ) + (y : ℂ) * I) := by
  classical
  set σf : ℝ := -η
  set σi : ℝ := 1 + ∑ j : Fin ℓ, |(α j).re|
  have hσi0 : 0 < σi := by
    linarith [Finset.sum_nonneg (s := Finset.univ) fun (j : Fin ℓ) _ ↦ abs_nonneg (α j).re]
  have hσiα : ∀ j : Fin ℓ, (α j).re < σi := fun j ↦ by
    linarith [le_abs_self (α j).re, Finset.single_le_sum (f := fun i : Fin ℓ ↦ |(α i).re|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)]
  have hσfi : σf < σi := by linarith
  have hσfG : ∀ n : ℕ, σf ≠ -(n : ℝ) := fun n hn ↦ by
    rcases le_or_gt n N with hnN | hnN
    · linarith [show (n : ℝ) ≤ (N : ℝ) by exact_mod_cast hnN]
    · linarith [show (N : ℝ) + 1 ≤ (n : ℝ) by exact_mod_cast hnN]
  have hσfZ : ∀ j : Fin ℓ, σf ≠ (α j).re := fun j hj ↦ by
    rcases hgap j with hj1 | hj2 <;> [simp at hj1; simp at hj2] <;> linarith
  have hσiG : ∀ n : ℕ, σi ≠ -(n : ℝ) := fun n hn ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  set U : Set ℂ := {s : ℂ | -((N : ℝ) + 1) < s.re}
  set S : Finset ℂ :=
    ((Finset.range (N + 1)).image fun n : ℕ ↦ -(n : ℂ)) ∪ Finset.univ.image α
  have hS_dich : ∀ s ∈ S, (-(N : ℝ) ≤ s.re ∧ s.re < σi) ∨ s.re < σf := fun s hs ↦ by
    rcases Finset.mem_union.mp hs with hs1 | hs2
    · rcases Finset.mem_image.mp hs1 with ⟨n, hn, rfl⟩
      have hnle : (n : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      exact Or.inl ⟨by simp only [neg_re, natCast_re]; linarith,
        by simp only [neg_re, natCast_re]; linarith⟩
    · rcases Finset.mem_image.mp hs2 with ⟨j, _, rfl⟩
      rcases hgap j with hj1 | hj2
      · exact Or.inl ⟨by simp at hj1; linarith, hσiα j⟩
      · exact Or.inr (by simp at hj2; linarith)
  have hf_diff : DifferentiableOn ℂ (mellinKernel ℓ α t) (U \ (S : Set ℂ)) :=
    fun s ⟨hsU, hsS⟩ ↦ (analyticAt_mellinKernel ht
      (fun n hn ↦ by
        rcases le_or_gt n N with hnN | hnN
        · exact hsS (Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), hn.symm⟩)))
        · have hn1 : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnN
          have hre : s.re = -(n : ℝ) := by simp [hn]
          linarith [show -((N : ℝ) + 1) < s.re from hsU])
      (fun j hj ↦ hsS (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩))))).differentiableWithinAt
  set T₀ : ℝ := 1 + ∑ s ∈ S, |s.im|
  have hrect_eq : ∀ {T : ℝ}, T₀ ≤ T →
      (∫ x : ℝ in σf..σi, mellinKernel ℓ α t ((x : ℂ) + ((-1 * T : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in σf..σi, mellinKernel ℓ α t ((x : ℂ) + ((1 * T : ℝ) : ℂ) * I)) +
        I * (∫ y : ℝ in (-T)..T, mellinKernel ℓ α t ((σi : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in (-T)..T, mellinKernel ℓ α t ((σf : ℂ) + (y : ℂ) * I)) =
      2 * (Real.pi : ℂ) * I *
        ∑ a ∈ multiZExpSet ℓ α N, TauCeti.Contour.residue (mellinKernel ℓ α t) (-a) := by
    intro T hT
    have hTpos : 0 < T := by
      linarith [Finset.sum_nonneg (s := S) fun (s : ℂ) _ ↦ abs_nonneg s.im]
    set z : ℂ := (σf : ℂ) + ((-T : ℝ) : ℂ) * I
    set w : ℂ := (σi : ℂ) + (T : ℂ) * I
    have hzre : z.re = σf := by simp [z]
    have hzim : z.im = -T := by simp [z]
    have hwre : w.re = σi := by simp [w]
    have hwim : w.im = T := by simp [w]
    have hrectU : Rectangle z w ⊆ U := fun p hp ↦ by
      have hp1 := hp.1; rw [hzre, hwre, Set.uIcc_of_le hσfi.le] at hp1
      change -((N : ℝ) + 1) < p.re; linarith [hp1.1]
    have hs_im : ∀ s ∈ S, |s.im| < T := fun s hs ↦ by
      linarith [Finset.single_le_sum (f := fun q : ℂ ↦ |q.im|) (fun _ _ ↦ abs_nonneg _) hs]
    have hs_not_fr : ∀ s ∈ S, s ∉ frontier (Rectangle z w) := fun s hs hfr ↦ by
      rw [Complex.frontier_rectangle, hzre, hwre, hzim, hwim] at hfr
      rcases hfr with ⟨_, himS⟩ | ⟨hreS, _⟩
      · have him := abs_lt.mp (hs_im s hs)
        rcases Set.mem_insert_iff.mp himS with h1 | h2
        · linarith
        · linarith [Set.mem_singleton_iff.mp h2]
      · have hd := hS_dich s hs
        rcases Set.mem_insert_iff.mp hreS with h1 | h2
        · rcases hd with ⟨hd1, _⟩ | hd2 <;> linarith
        · have h2' := Set.mem_singleton_iff.mp h2
          rcases hd with ⟨_, hd1⟩ | hd2 <;> linarith
    have hf_cont : ContinuousOn (mellinKernel ℓ α t) (frontier (Rectangle z w)) :=
      (hf_diff.mono fun p hp ↦ ⟨hrectU ((isClosed_rectangle z w).frontier_subset hp),
        fun hpS ↦ hs_not_fr p (Finset.mem_coe.mp hpS) hp⟩).continuousOn
    have hres_thm := TauCeti.Contour.classicalResidueTheorem_nullHomologous
      (f := mellinKernel ℓ α t) (S := S) (U := U)
      (isOpen_lt continuous_const Complex.continuous_re) hf_diff
      (fun s _ _ ↦ meromorphicAt_mellinKernel ℓ α ht s)
      (Complex.isPiecewiseC1On_rectBoundary z w)
      (fun τ _ ↦ hrectU (Complex.rectBoundary_mem_rectangle τ))
      ((Complex.rectBoundary_zero z w).trans (Complex.rectBoundary_four z w).symm)
      (fun τ _ hmem ↦ hs_not_fr _ (Finset.mem_coe.mp hmem) (Complex.rectBoundary_mem_frontier τ))
      (TauCeti.Contour.isNullHomologous_rectBoundary hrectU)
    have hbdry := Complex.integral_rectBoundary (z := z) (w := w) hf_cont
    rw [hzre, hwre, hzim, hwim] at hbdry
    have hlhs : ∫ τ in (0 : ℝ)..4,
        deriv (rectBoundary z w) τ • mellinKernel ℓ α t (rectBoundary z w τ) =
        (∫ x : ℝ in σf..σi, mellinKernel ℓ α t ((x : ℂ) + ((-1 * T : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in σf..σi, mellinKernel ℓ α t ((x : ℂ) + ((1 * T : ℝ) : ℂ) * I)) +
          I * (∫ y : ℝ in (-T)..T, mellinKernel ℓ α t ((σi : ℂ) + (y : ℂ) * I)) -
          I * (∫ y : ℝ in (-T)..T, mellinKernel ℓ α t ((σf : ℂ) + (y : ℂ) * I)) := by
      simpa [smul_eq_mul, one_mul, neg_one_mul] using hbdry
    rw [← hlhs, hres_thm]; congr 1
    have hwind : ∀ s ∈ S,
        TauCeti.Contour.windingNumber (rectBoundary z w) 0 4 s *
          TauCeti.Contour.residue (mellinKernel ℓ α t) s =
        if -(N : ℝ) ≤ s.re then TauCeti.Contour.residue (mellinKernel ℓ α t) s else 0 := by
      intro s hs
      have him_s := abs_lt.mp (hs_im s hs)
      rcases hS_dich s hs with ⟨hge, hlt⟩ | hltf
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hge h,
          TauCeti.Contour.windingNumber_rectBoundary_eq_one
            (by rw [hzre, hwre, hzim, hwim]; exact ⟨⟨by linarith, hlt⟩, him_s⟩), one_mul]
      · rw [ite_eq_right_iff.mpr fun h ↦ by linarith,
          TauCeti.Contour.windingNumber_rectBoundary_eq_zero fun hmem ↦ by
            have hp1 := hmem.1; rw [hzre, hwre, Set.uIcc_of_le hσfi.le] at hp1; linarith [hp1.1],
          zero_mul]
    rw [Finset.sum_congr rfl hwind, ← Finset.sum_filter]
    refine Finset.sum_bij (fun s _ ↦ -s) (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun a ha ↦ ⟨-a, ?_, neg_neg a⟩) (fun _ _ ↦ by simp)
    · rcases Finset.mem_filter.mp hs with ⟨hsS, hsre⟩
      rw [mem_multiZExpSet]; refine ⟨?_, by simp; linarith⟩
      rcases Finset.mem_union.mp hsS with hs1 | hs2
      · rcases Finset.mem_image.mp hs1 with ⟨n, _, rfl⟩; exact Or.inl ⟨n, by simp⟩
      · rcases Finset.mem_image.mp hs2 with ⟨j, _, rfl⟩; exact Or.inr ⟨j, rfl⟩
    · rw [mem_multiZExpSet] at ha
      refine Finset.mem_filter.mpr ⟨?_, by simp; linarith [ha.2]⟩
      rcases ha.1 with ⟨n, rfl⟩ | ⟨j, rfl⟩
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n, ?_, rfl⟩)
        have : n ≤ N := by exact_mod_cast (by simpa using ha.2 : (n : ℝ) ≤ (N : ℝ))
        exact Finset.mem_range.mpr (by omega)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by simp⟩)
  obtain ⟨_, _, hint_i⟩ :=
    integrable_and_norm_mellinKernel_vertical ℓ α hσiG (fun j ↦ (hσiα j).ne')
  obtain ⟨_, _, hint_f⟩ := integrable_and_norm_mellinKernel_vertical ℓ α hσfG hσfZ
  have htend_lhs : Tendsto (fun T : ℝ ↦
      (∫ x : ℝ in σf..σi, mellinKernel ℓ α t ((x : ℂ) + ((-1 * T : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in σf..σi, mellinKernel ℓ α t ((x : ℂ) + ((1 * T : ℝ) : ℂ) * I)) +
        I * (∫ y : ℝ in (-T)..T, mellinKernel ℓ α t ((σi : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in (-T)..T, mellinKernel ℓ α t ((σf : ℂ) + (y : ℂ) * I))) atTop
      (𝓝 ((0 : ℂ) - 0 + I * (∫ y : ℝ, mellinKernel ℓ α t ((σi : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ, mellinKernel ℓ α t ((σf : ℂ) + (y : ℂ) * I)))) :=
    (((tendsto_horizontal_mellinKernel ℓ α ht hσfi.le (-1) (by norm_num)).sub
      (tendsto_horizontal_mellinKernel ℓ α ht hσfi.le 1 (by norm_num))).add
        ((intervalIntegral_tendsto_integral (hint_i ht).1
          tendsto_neg_atTop_atBot tendsto_id).const_mul I)).sub
      ((intervalIntegral_tendsto_integral (hint_f ht).1
        tendsto_neg_atTop_atBot tendsto_id).const_mul I)
  have hlim_eq := tendsto_nhds_unique
    (htend_lhs.congr'
      (by filter_upwards [Filter.eventually_ge_atTop T₀] with T hT using hrect_eq hT))
    tendsto_const_nhds
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hcancel_I : (∫ y : ℝ, mellinKernel ℓ α t ((σi : ℂ) + (y : ℂ) * I)) -
      (∫ y : ℝ, mellinKernel ℓ α t ((σf : ℂ) + (y : ℂ) * I)) =
      2 * (Real.pi : ℂ) *
        ∑ a ∈ multiZExpSet ℓ α N, TauCeti.Contour.residue (mellinKernel ℓ α t) (-a) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination hlim_eq
  have hdiv : (2 * (Real.pi : ℂ))⁻¹ *
      ((∫ y : ℝ, mellinKernel ℓ α t ((σi : ℂ) + (y : ℂ) * I)) -
        ∫ y : ℝ, mellinKernel ℓ α t ((σf : ℂ) + (y : ℂ) * I)) =
      ∑ a ∈ multiZExpSet ℓ α N, TauCeti.Contour.residue (mellinKernel ℓ α t) (-a) := by
    rw [hcancel_I, inv_mul_cancel_left₀ h2pi]
  rw [multiZ_eq_vertical_integral ℓ α ht hσi0 hσiα,
    Finset.sum_congr rfl fun a _ ↦ (residue_mellinKernel ℓ α ht a).symm, ← hdiv]
  ring

/-- Quantitative shifted-contour bound: if $\eta \in (N, N + 1)$ avoids the real parts of all
$-\alpha_j$ exceeding $N$, the remainder after subtracting pole contributions with
$\mathrm{Re}\,a \le N$ is $O(t^\eta)$ as $t \to 0^+$. -/
theorem multiZ_asymptotic_expansion_of_gap (ℓ : ℕ) (α : Fin ℓ → ℂ) (N : ℕ) {η : ℝ}
    (hNη : (N : ℝ) < η) (hη1 : η < (N : ℝ) + 1)
    (hgap : ∀ j : Fin ℓ, (-α j).re ≤ (N : ℝ) ∨ η < (-α j).re) :
    (fun t : ℝ ↦
      multiZ ℓ α t -
        ∑ a ∈ multiZExpSet ℓ α N,
          ∑ b ∈ Finset.range (ℓ + 1),
            multiZCoeff ℓ α a b * ((t : ℂ) ^ a) * ((Real.log (1 / t) : ℂ) ^ b))
      =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ η) := by
  have hσfG : ∀ n : ℕ, (-η : ℝ) ≠ -(n : ℝ) := fun n hn ↦ by
    rcases le_or_gt n N with hnN | hnN
    · linarith [show (n : ℝ) ≤ (N : ℝ) by exact_mod_cast hnN]
    · linarith [show (N : ℝ) + 1 ≤ (n : ℝ) by exact_mod_cast hnN]
  have hσfZ : ∀ j : Fin ℓ, (-η : ℝ) ≠ (α j).re := fun j hj ↦ by
    rcases hgap j with hj1 | hj2 <;> [simp at hj1; simp at hj2] <;> linarith
  obtain ⟨K, _, hK⟩ := integrable_and_norm_mellinKernel_vertical ℓ α hσfG hσfZ
  refine IsBigO.of_bound ((2 * Real.pi)⁻¹ * K) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [multiZ_eq_sum_add_shifted_integral ℓ α N hNη hη1 hgap ht, norm_mul,
    show ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ by
      rw [norm_inv, norm_mul, Complex.norm_two, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le],
    Real.norm_of_nonneg (Real.rpow_pos_of_pos ht η).le]
  have h2pi_nn : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr (mul_nonneg zero_le_two Real.pi_pos.le)
  simpa [neg_neg, mul_assoc] using mul_le_mul_of_nonneg_left (hK ht).2 h2pi_nn

private lemma exists_gap_above_nat (ℓ : ℕ) (α : Fin ℓ → ℂ) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ j : Fin ℓ, (-α j).re ≤ (N : ℝ) ∨ (N : ℝ) + δ < (-α j).re := by
  classical
  let Spos : Finset ℝ :=
    (Finset.univ.image fun j : Fin ℓ ↦ (-α j).re - (N : ℝ)).filter (0 < ·)
  by_cases hne : Spos.Nonempty
  · set m : ℝ := Spos.min' hne
    have hm : 0 < m := (Finset.mem_filter.mp (Finset.min'_mem Spos hne)).2
    refine ⟨min (1 / 2) (m / 2), by positivity, lt_of_le_of_lt (min_le_left _ _) (by norm_num),
      fun j ↦ (le_or_gt ((-α j).re) (N : ℝ)).imp id fun hj ↦ ?_⟩
    have hmem : (-α j).re - (N : ℝ) ∈ Spos :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), by linarith⟩
    linarith [Finset.min'_le Spos _ hmem, min_le_right (1 / 2) (m / 2)]
  · refine ⟨1 / 2, by norm_num, by norm_num, fun j ↦ (le_or_gt ((-α j).re) (N : ℝ)).imp id ?_⟩
    intro hj; exfalso
    exact hne ⟨(-α j).re - (N : ℝ),
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), by linarith⟩⟩

/-- Power-saving remainder form of the asymptotic expansion of
$Z_{\alpha_1,\dots,\alpha_\ell}^{[\ell]}(t)$: for every $\ell \ge 0$, $\alpha \in \mathbb{C}^\ell$,
and $N \in \mathbb{N}$, there exists $\delta > 0$ such that the remainder is $O(t^{N + \delta})$
as $t \to 0^+$. -/
theorem exists_multiZ_asymptotic_isBigO (ℓ : ℕ) (α : Fin ℓ → ℂ) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧
      (fun t : ℝ ↦
        multiZ ℓ α t -
          ∑ a ∈ multiZExpSet ℓ α N,
            ∑ b ∈ Finset.range (ℓ + 1),
              multiZCoeff ℓ α a b * ((t : ℂ) ^ a) * ((Real.log (1 / t) : ℂ) ^ b))
        =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ ((N : ℝ) + δ)) := by
  obtain ⟨δ, hδ0, hδ1, hgap⟩ := exists_gap_above_nat ℓ α N
  exact ⟨δ, hδ0, multiZ_asymptotic_expansion_of_gap ℓ α N (by linarith) (by linarith) hgap⟩

/-- Complete small-$t$ asymptotic expansion of $Z_{\alpha_1,\dots,\alpha_\ell}^{[\ell]}(t)$ as
$t \to 0^+$: for every $\ell \in \mathbb{N}$, $\alpha \in \mathbb{C}^\ell$, and truncation order
$N \in \mathbb{N}$, the difference between $Z_{\alpha_1,\dots,\alpha_\ell}^{[\ell]}(t)$ and the
sum over candidate poles with $\mathrm{Re}\,a \le N$ is $o(t^N)$ as $t \to 0^+$. -/
theorem multiZ_asymptotic_expansion (ℓ : ℕ) (α : Fin ℓ → ℂ) (N : ℕ) :
    (fun t : ℝ ↦
      multiZ ℓ α t -
        ∑ a ∈ multiZExpSet ℓ α N,
          ∑ b ∈ Finset.range (ℓ + 1),
            multiZCoeff ℓ α a b * ((t : ℂ) ^ a) * ((Real.log (1 / t) : ℂ) ^ b))
      =o[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (N : ℝ)) := by
  obtain ⟨δ, hδ0, hbig⟩ := exists_multiZ_asymptotic_isBigO ℓ α N
  have hgf : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ^ (N : ℝ) = 0 → t ^ ((N : ℝ) + δ) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) h0
    exact absurd h0 (Real.rpow_pos_of_pos ht (N : ℝ)).ne'
  refine hbig.trans_isLittleO ((isLittleO_iff_tendsto' hgf).mpr ?_)
  have htend0 : Tendsto (fun t : ℝ ↦ t ^ δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Real.zero_rpow hδ0.ne'] using
      (Real.continuousAt_rpow_const 0 δ (Or.inr hδ0.le)).tendsto.mono_left nhdsWithin_le_nhds
  refine htend0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [Real.rpow_add ht, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos ht (N : ℝ)).ne']

/-- Strong $O(t^{N + 1 - \varepsilon})$ remainder bound when no parameter $-\alpha_j$ has real part
in the open interval $(N, N + 1)$. -/
theorem multiZ_asymptotic_expansion_of_no_strip_pole (ℓ : ℕ) (α : Fin ℓ → ℂ) (N : ℕ)
    (hstrip : ∀ j : Fin ℓ, (-α j).re ≤ (N : ℝ) ∨ (N : ℝ) + 1 ≤ (-α j).re)
    {ε : ℝ} (hε : 0 < ε) :
    (fun t : ℝ ↦
      multiZ ℓ α t -
        ∑ a ∈ multiZExpSet ℓ α N,
          ∑ b ∈ Finset.range (ℓ + 1),
            multiZCoeff ℓ α a b * ((t : ℂ) ^ a) * ((Real.log (1 / t) : ℂ) ^ b))
      =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ ((N : ℝ) + 1 - ε)) := by
  set ε' : ℝ := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hbig := multiZ_asymptotic_expansion_of_gap ℓ α N (η := (N : ℝ) + 1 - ε')
    (by linarith [min_le_right ε (1 / 2)]) (by linarith) fun j ↦
      (hstrip j).imp id fun hj ↦ by linarith
  refine hbig.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ⟨ht0, ht1⟩
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos ht0 _).le,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos ht0 _).le]
  exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le (by linarith [min_le_left ε (1 / 2)])

/-- Strong $O(t^{N + 1 - \varepsilon})$ remainder bound for parameters $\alpha \in \mathbb{C}^\ell$
with integer real parts (including all descending-staircase specializations $Z_m^{[\ell]}(t)$). -/
theorem multiZ_asymptotic_expansion_of_int_re (ℓ : ℕ) (α : Fin ℓ → ℂ)
    (hint : ∀ j : Fin ℓ, ∃ m : ℤ, (α j).re = (m : ℝ)) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (fun t : ℝ ↦
      multiZ ℓ α t -
        ∑ a ∈ multiZExpSet ℓ α N,
          ∑ b ∈ Finset.range (ℓ + 1),
            multiZCoeff ℓ α a b * ((t : ℂ) ^ a) * ((Real.log (1 / t) : ℂ) ^ b))
      =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ ((N : ℝ) + 1 - ε)) := by
  refine multiZ_asymptotic_expansion_of_no_strip_pole ℓ α N (fun j ↦ ?_) hε
  obtain ⟨m, hm⟩ := hint j
  rw [show (-α j).re = ((-m : ℤ) : ℝ) by simp [hm]]
  rcases le_or_gt (-m) (N : ℤ) with hle | hgt
  · left; exact_mod_cast hle
  · right; exact_mod_cast (by omega : (N : ℤ) + 1 ≤ -m)

end Papers.arxiv_2506_06894
