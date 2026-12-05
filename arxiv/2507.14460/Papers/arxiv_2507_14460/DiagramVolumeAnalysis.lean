module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Díaz, "A Continuous Analogue for
   Young Diagrams", arXiv:2507.14460 (v1), https://arxiv.org/abs/2507.14460v1. Original paper
   copyright (c) 2025 Rafael Díaz, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2507_14460.DiagramVolume

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Properties of the Diagram Volume and Continuous Binomial Coefficients

This module formalizes Section 6 (Theorems 17–18 and Corollary 19) of Rafael Díaz, *A Continuous
Analogue for Young Diagrams* (`arXiv:2507.14460v1`, `cafd.tex`, lines 698–768) in Lean 4 with
standard Lean axioms:

- Theorem 17(a): large-argument asymptotics as $x y \to \infty$
  (`tendsto_iteratedDeriv_x_diagramTotalVolume_asymp`,
  `tendsto_iteratedDeriv_y_diagramTotalVolume_asymp`).
- Theorem 17(b): Parseval integral representations
  (`iteratedDeriv_x_diagramTotalVolume_eq_integral`,
  `iteratedDeriv_y_diagramTotalVolume_eq_integral`).
- Theorem 17(c): formal power-series powers (`volPowerSeries`, `coeff_volPowerSeries_pow`,
  `sum_choose_sq_eq`, `coeff_volPowerSeries_sq`) and analytic powers
  (`diagramTotalVolume_pow_eq_tsum`, `diagramTotalVolume_sq_eq_tsum`).
- Theorem 17(d): formal multiplicative inverse (`invVolPowerSeries`,
  `volPowerSeries_mul_invVolPowerSeries`).
- Theorem 18 and Corollary 19: connection between $\mathrm{vol}(\mathrm{D}(x, y))$ and the
  continuous binomial coefficients ${x \brace s}$ (`contBinom`,
  `contBinom_eq_diagramTotalVolume`, `contBinom_self`, `contBinom_zero_left`,
  `contBinom_eq_besselI`) and the resulting first-order non-homogeneous linear differential
  equation (`diagramTotalVolume_contBinom_ode`).

## Formalization Notes

- Theorem 17(d) (`cafd.tex`, lines 703 & 724–727): the formal multiplicative inverse series of
  $\mathrm{vol}(\mathrm{D}(x, y))$ does not converge everywhere on $\mathbb{R}^2$ (for instance,
  it diverges at $(x, y) = (2, 2)$; see `erratum_thm17d_divergence_counterexample`).
-/

public section

namespace Papers.arxiv_2507_14460

open Filter MeasureTheory Set
open scoped Nat Topology

/-! ### Asymptotics and Parseval Integral Representations -/

private lemma asymp_ratio_eq (k : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (iteratedDeriv k (fun s ↦ diagramTotalVolume s y) x) /
        ((1 / (2 * Real.sqrt Real.pi)) * x ^ (-(k : ℝ) / 2 - 1 / 4) *
          y ^ ((k : ℝ) / 2 - 1 / 4) * Real.exp (2 * Real.sqrt (x * y))) =
      Real.sqrt (2 * Real.pi * (2 * Real.sqrt (x * y))) *
        Real.exp (-(2 * Real.sqrt (x * y))) * Real.besselI k (2 * Real.sqrt (x * y)) := by
  rw [iteratedDeriv_x_diagramTotalVolume_eq_besselI k hx hy]
  set z : ℝ := 2 * Real.sqrt (x * y)
  have hsqrt_z : Real.sqrt (2 * Real.pi * z) =
      2 * Real.sqrt Real.pi * (x ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ)) := by
    have h4 : 2 * Real.pi * z = 4 * Real.pi * Real.sqrt (x * y) := by dsimp [z]; ring
    rw [h4, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * Real.pi),
      show (4 : ℝ) * Real.pi = 2 ^ 2 * Real.pi by norm_num,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq zero_le_two,
      Real.sqrt_mul hx.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, Real.mul_rpow (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hy.le _),
      ← Real.rpow_mul hx.le, ← Real.rpow_mul hy.le]
    norm_num
  have hpref : (y / x) ^ ((k : ℝ) / 2) /
      ((1 / (2 * Real.sqrt Real.pi)) * x ^ (-(k : ℝ) / 2 - 1 / 4) *
        y ^ ((k : ℝ) / 2 - 1 / 4) * Real.exp z) =
      Real.sqrt (2 * Real.pi * z) * Real.exp (-z) := by
    rw [hsqrt_z, Real.exp_neg, Real.div_rpow hy.le hx.le]
    have hx_comb : x ^ ((k : ℝ) / 2) * x ^ (-(k : ℝ) / 2 - 1 / 4) * x ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx,
        show (k : ℝ) / 2 + (-(k : ℝ) / 2 - 1 / 4) + 1 / 4 = 0 by ring, Real.rpow_zero]
    have hy_comb : y ^ ((k : ℝ) / 2 - 1 / 4) * y ^ (1 / 4 : ℝ) = y ^ ((k : ℝ) / 2) := by
      rw [← Real.rpow_add hy, show (k : ℝ) / 2 - 1 / 4 + 1 / 4 = (k : ℝ) / 2 by ring]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hexp : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
    have hxk : x ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    have hyk : y ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
    have hxk1 : x ^ (-(k : ℝ) / 2 - 1 / 4) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    have hyk1 : y ^ ((k : ℝ) / 2 - 1 / 4) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
    calc y ^ ((k : ℝ) / 2) / x ^ ((k : ℝ) / 2) /
          ((1 / (2 * Real.sqrt Real.pi)) * x ^ (-(k : ℝ) / 2 - 1 / 4) *
            y ^ ((k : ℝ) / 2 - 1 / 4) * Real.exp z)
        = (2 * Real.sqrt Real.pi * (x ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ)) * (Real.exp z)⁻¹) *
            (y ^ ((k : ℝ) / 2) / (y ^ ((k : ℝ) / 2 - 1 / 4) * y ^ (1 / 4 : ℝ))) /
            (x ^ ((k : ℝ) / 2) * x ^ (-(k : ℝ) / 2 - 1 / 4) * x ^ (1 / 4 : ℝ)) := by
          field_simp [hpi, hexp, hxk, hyk, hxk1, hyk1]
      _ = 2 * Real.sqrt Real.pi * (x ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ)) * (Real.exp z)⁻¹ := by
          rw [hy_comb, hx_comb, div_self hyk, mul_one, div_one]
  calc (y / x) ^ ((k : ℝ) / 2) * Real.besselI k z /
        ((1 / (2 * Real.sqrt Real.pi)) * x ^ (-(k : ℝ) / 2 - 1 / 4) *
          y ^ ((k : ℝ) / 2 - 1 / 4) * Real.exp z)
      = ((y / x) ^ ((k : ℝ) / 2) /
          ((1 / (2 * Real.sqrt Real.pi)) * x ^ (-(k : ℝ) / 2 - 1 / 4) *
            y ^ ((k : ℝ) / 2 - 1 / 4) * Real.exp z)) * Real.besselI k z := by ring
    _ = Real.sqrt (2 * Real.pi * z) * Real.exp (-z) * Real.besselI k z := by rw [hpref]

/-- Large-argument $x$-derivative asymptotic: as $x y \to \infty$ with $x, y > 0$,
$\frac{\partial^k}{\partial x^k}\mathrm{vol}(\mathrm{D}(x, y)) \sim
\frac{1}{2\sqrt{\pi}} x^{-k/2 - 1/4} y^{k/2 - 1/4} e^{2\sqrt{x y}}$. -/
theorem tendsto_iteratedDeriv_x_diagramTotalVolume_asymp (k : ℕ) :
    Tendsto
      (fun p : ℝ × ℝ ↦
        (iteratedDeriv k (fun s ↦ diagramTotalVolume s p.2) p.1) /
          ((1 / (2 * Real.sqrt Real.pi)) * p.1 ^ (-(k : ℝ) / 2 - 1 / 4) *
            p.2 ^ ((k : ℝ) / 2 - 1 / 4) * Real.exp (2 * Real.sqrt (p.1 * p.2))))
      (Filter.comap (fun p : ℝ × ℝ ↦ p.1 * p.2) atTop ⊓
        Filter.principal {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2})
      (𝓝 1) := by
  have hz : Tendsto (fun p : ℝ × ℝ ↦ 2 * Real.sqrt (p.1 * p.2))
      (Filter.comap (fun p : ℝ × ℝ ↦ p.1 * p.2) atTop ⊓
        Filter.principal {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}) atTop := by
    have h1 : Tendsto (fun p : ℝ × ℝ ↦ p.1 * p.2)
        (Filter.comap (fun p : ℝ × ℝ ↦ p.1 * p.2) atTop ⊓
          Filter.principal {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}) atTop :=
      tendsto_comap.mono_left inf_le_left
    exact (Real.tendsto_sqrt_atTop.const_mul_atTop zero_lt_two).comp h1
  have hlim := (Real.tendsto_sqrt_mul_exp_neg_mul_besselI (k : ℝ)).comp hz
  refine hlim.congr' ?_
  filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with p hp
  exact (asymp_ratio_eq k hp.1 hp.2).symm

/-- Large-argument $y$-derivative asymptotic: as $x y \to \infty$ with $x, y > 0$,
$\frac{\partial^k}{\partial y^k}\mathrm{vol}(\mathrm{D}(x, y)) \sim
\frac{1}{2\sqrt{\pi}} x^{k/2 - 1/4} y^{-k/2 - 1/4} e^{2\sqrt{x y}}$. -/
theorem tendsto_iteratedDeriv_y_diagramTotalVolume_asymp (k : ℕ) :
    Tendsto
      (fun p : ℝ × ℝ ↦
        (iteratedDeriv k (fun t ↦ diagramTotalVolume p.1 t) p.2) /
          ((1 / (2 * Real.sqrt Real.pi)) * p.1 ^ ((k : ℝ) / 2 - 1 / 4) *
            p.2 ^ (-(k : ℝ) / 2 - 1 / 4) * Real.exp (2 * Real.sqrt (p.1 * p.2))))
      (Filter.comap (fun p : ℝ × ℝ ↦ p.1 * p.2) atTop ⊓
        Filter.principal {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2})
      (𝓝 1) := by
  have hswap : Tendsto (fun p : ℝ × ℝ ↦ (p.2, p.1))
      (Filter.comap (fun p : ℝ × ℝ ↦ p.1 * p.2) atTop ⊓
        Filter.principal {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2})
      (Filter.comap (fun p : ℝ × ℝ ↦ p.1 * p.2) atTop ⊓
        Filter.principal {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}) := by
    refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
    · simpa only [Function.comp_def, mul_comm] using
        (tendsto_comap.mono_left inf_le_left : Tendsto (fun p : ℝ × ℝ ↦ p.1 * p.2) _ atTop)
    · filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with p hp
      exact ⟨hp.2, hp.1⟩
  refine ((tendsto_iteratedDeriv_x_diagramTotalVolume_asymp k).comp hswap).congr fun p ↦ ?_
  dsimp only [Function.comp_apply]
  have hfun : (fun t ↦ diagramTotalVolume p.1 t) = fun t ↦ diagramTotalVolume t p.1 :=
    funext fun t ↦ diagramTotalVolume_symm p.1 t
  rw [hfun, mul_comm p.2 p.1]
  ring

/-- Parseval integral representation for the $x$-derivative:
$\frac{\partial^k}{\partial x^k}\mathrm{vol}(\mathrm{D}(x, y)) =
\frac{1}{\pi} (y / x)^{k/2} \int_0^\pi e^{2\sqrt{x y}\cos\theta}\cos(k\theta)\, d\theta$. -/
theorem iteratedDeriv_x_diagramTotalVolume_eq_integral (k : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    iteratedDeriv k (fun s ↦ diagramTotalVolume s y) x =
      (1 / Real.pi) * (y / x) ^ ((k : ℝ) / 2) *
        ∫ θ in (0 : ℝ)..Real.pi,
          Real.exp (2 * Real.sqrt (x * y) * Real.cos θ) * Real.cos (k * θ) := by
  rw [iteratedDeriv_x_diagramTotalVolume_eq_besselI k hx hy]
  have hint := Real.besselI_int_eq_integral (k : ℤ) (2 * Real.sqrt (x * y))
  rw [Int.cast_natCast] at hint
  rw [hint]
  ring

/-- Parseval integral representation for the $y$-derivative:
$\frac{\partial^k}{\partial y^k}\mathrm{vol}(\mathrm{D}(x, y)) =
\frac{1}{\pi} (x / y)^{k/2} \int_0^\pi e^{2\sqrt{x y}\cos\theta}\cos(k\theta)\, d\theta$. -/
theorem iteratedDeriv_y_diagramTotalVolume_eq_integral (k : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    iteratedDeriv k (fun t ↦ diagramTotalVolume x t) y =
      (1 / Real.pi) * (x / y) ^ ((k : ℝ) / 2) *
        ∫ θ in (0 : ℝ)..Real.pi,
          Real.exp (2 * Real.sqrt (x * y) * Real.cos θ) * Real.cos (k * θ) := by
  have hfun : (fun t ↦ diagramTotalVolume x t) = fun t ↦ diagramTotalVolume t x :=
    funext fun t ↦ diagramTotalVolume_symm x t
  rw [hfun, iteratedDeriv_x_diagramTotalVolume_eq_integral k hy hx, mul_comm y x]

/-! ### Power Series Powers, Multinomial Powers, and Formal Inverse -/

/-- Formal power series
$\sum_{n=0}^{\infty} \frac{X^n}{n!\, n!} \in \mathbb{R}\llbracket X\rrbracket$
associated to $\mathrm{vol}(\mathrm{D}(x, y))$ via $X = x y$. -/
noncomputable def volPowerSeries : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ 1 / ((n.factorial : ℝ) * n.factorial)

theorem volPowerSeries_def :
    volPowerSeries = PowerSeries.mk fun n ↦ 1 / ((n.factorial : ℝ) * n.factorial) := by rfl

@[simp]
theorem coeff_volPowerSeries (n : ℕ) :
    PowerSeries.coeff n volPowerSeries = 1 / ((n.factorial : ℝ) * n.factorial) := by
  rw [volPowerSeries_def, PowerSeries.coeff_mk]

private def piAntidiagSuccEquiv (k n : ℕ) :
    (Σ p : Finset.antidiagonal n,
      Finset.piAntidiag (Finset.univ : Finset (Fin k)) p.1.1) ≃
      Finset.piAntidiag (Finset.univ : Finset (Fin (k + 1))) n where
  toFun q :=
    ⟨Fin.snoc q.2.1 q.1.1.2, by
      rw [Finset.mem_piAntidiag]
      refine ⟨?_, fun i _ ↦ Finset.mem_univ i⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [(Finset.mem_piAntidiag.mp q.2.2).1]
      exact Finset.mem_antidiagonal.mp q.1.2⟩
  invFun c :=
    ⟨⟨(∑ i : Fin k, c.1 i.castSucc, c.1 (Fin.last k)),
        Finset.mem_antidiagonal.mpr (by
          have hsum := (Finset.mem_piAntidiag.mp c.2).1
          rwa [Fin.sum_univ_castSucc] at hsum)⟩,
      ⟨Fin.init c.1, Finset.mem_piAntidiag.mpr ⟨rfl, fun i _ ↦ Finset.mem_univ i⟩⟩⟩
  left_inv := fun ⟨⟨⟨a, b⟩, hab⟩, ⟨c, hc⟩⟩ ↦ by
    have ha : ∑ i : Fin k, (Fin.snoc c b : Fin (k + 1) → ℕ) i.castSucc = a := by
      simp only [Fin.snoc_castSucc]
      exact (Finset.mem_piAntidiag.mp hc).1
    have hb : (Fin.snoc c b : Fin (k + 1) → ℕ) (Fin.last k) = b := by simp
    refine Sigma.ext (Subtype.ext (Prod.ext ha hb)) ?_
    dsimp only
    rw [Subtype.heq_iff_coe_eq (fun _ ↦ by rw [ha])]
    ext i
    simp only [Fin.init, Fin.snoc_castSucc]
  right_inv c := by
    apply Subtype.ext
    exact Fin.snoc_init_self c.1

private lemma multinomial_fin_snoc (k : ℕ) (c : Fin k → ℕ) (b : ℕ) :
    Nat.multinomial Finset.univ (Fin.snoc c b : Fin (k + 1) → ℕ) =
      (b + ∑ i : Fin k, c i).choose b * Nat.multinomial Finset.univ c := by
  let s : Finset (Fin (k + 1)) :=
    (Finset.univ : Finset (Fin k)).map ⟨Fin.castSucc, Fin.castSucc_injective k⟩
  have hcons := Nat.multinomial_cons (s := s) (a := Fin.last k)
    (by simp [s]) (Fin.snoc c b : Fin (k + 1) → ℕ)
  have huniv : Finset.cons (Fin.last k) s (by simp [s]) = (Finset.univ : Finset (Fin (k + 1))) := by
    ext i
    simp only [s, Finset.mem_cons, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and, iff_true]
    exact Fin.lastCases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i
  rw [huniv, Fin.snoc_last, Finset.sum_map] at hcons
  simp only [Function.Embedding.coeFn_mk, Fin.snoc_castSucc] at hcons
  rw [hcons]
  congr 1
  have hprod_pos : 0 < ∏ i : Fin k, (c i).factorial :=
    Finset.prod_pos fun i _ ↦ Nat.factorial_pos _
  refine Nat.mul_left_cancel hprod_pos ?_
  have h1 := Nat.multinomial_spec s (Fin.snoc c b : Fin (k + 1) → ℕ)
  have h2 := Nat.multinomial_spec (Finset.univ : Finset (Fin k)) c
  dsimp only [s] at h1
  rw [Finset.prod_map, Finset.sum_map] at h1
  simp only [Function.Embedding.coeFn_mk, Fin.snoc_castSucc] at h1
  exact h1.trans h2.symm

/-- Power-series coefficients of powers of `volPowerSeries`: for all $k, n \in \mathbb{N}$,
$[X^n]\,\mathrm{volPowerSeries}^k = \frac{1}{n!\, n!}
\sum_{n_1 + \cdots + n_k = n} \binom{n}{n_1, \dots, n_k}^2$. -/
theorem coeff_volPowerSeries_pow (k n : ℕ) :
    PowerSeries.coeff n (volPowerSeries ^ k) =
      (∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin k)) n,
        (Nat.multinomial Finset.univ c : ℝ) ^ 2) / ((n.factorial : ℝ) * n.factorial) := by
  induction k generalizing n with
  | zero =>
    have huniv : (Finset.univ : Finset (Fin 0)) = ∅ := rfl
    rw [pow_zero, PowerSeries.coeff_one, huniv, Finset.piAntidiag_empty]
    split_ifs with hn
    · subst hn; simp
    · simp
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul, ← Finset.sum_attach (Finset.antidiagonal n)]
    have hsplit :
        (∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (k + 1))) n,
          (Nat.multinomial Finset.univ c : ℝ) ^ 2) =
          ∑ p ∈ (Finset.antidiagonal n).attach,
            ∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin k)) p.1.1,
              (Nat.multinomial Finset.univ (Fin.snoc c p.1.2 : Fin (k + 1) → ℕ) : ℝ) ^ 2 := by
      symm
      rw [← Finset.sum_sigma _ _ (fun q : Σ p : Finset.antidiagonal n, Fin k → ℕ ↦
        (Nat.multinomial Finset.univ (Fin.snoc q.2 q.1.1.2 : Fin (k + 1) → ℕ) : ℝ) ^ 2)]
      refine Finset.sum_bij
        (fun q hq ↦ (piAntidiagSuccEquiv k n ⟨q.1, ⟨q.2, (Finset.mem_sigma.mp hq).2⟩⟩).1)
        (fun q hq ↦ (piAntidiagSuccEquiv k n ⟨q.1, ⟨q.2, (Finset.mem_sigma.mp hq).2⟩⟩).2)
        ?_ ?_ ?_
      · intro q₁ _ q₂ _ h
        have hinj := (piAntidiagSuccEquiv k n).injective (Subtype.ext h)
        obtain ⟨p₁, c₁⟩ := q₁
        obtain ⟨p₂, c₂⟩ := q₂
        have hp_eq : p₁ = p₂ := congrArg Sigma.fst hinj
        subst hp_eq
        have hc_eq : c₁ = c₂ := by
          have := congrArg (fun x ↦ x.2.1) hinj
          simpa using this
        subst hc_eq
        rfl
      · intro c hc
        let q0 := (piAntidiagSuccEquiv k n).symm ⟨c, hc⟩
        refine ⟨⟨q0.1, q0.2.1⟩, ?_, ?_⟩
        · simp [q0]
        · exact congrArg Subtype.val ((piAntidiagSuccEquiv k n).apply_symm_apply ⟨c, hc⟩)
      · intro q _; rfl
    rw [hsplit, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [ih p.1.1, coeff_volPowerSeries, div_mul_div_comm, Finset.sum_mul, Finset.sum_div,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hsum_c : ∑ i : Fin k, c i = p.1.1 := (Finset.mem_piAntidiag.mp hc).1
    have hp_sum : p.1.1 + p.1.2 = n := Finset.mem_antidiagonal.mp p.2
    rw [multinomial_fin_snoc, hsum_c, show p.1.2 + p.1.1 = n by omega]
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : p.1.2 ≤ n)
    rw [show n - p.1.2 = p.1.1 by omega] at hch
    have hchR : ((n.choose p.1.2 : ℝ) * (p.1.2.factorial : ℝ) * (p.1.1.factorial : ℝ)) =
        (n.factorial : ℝ) := by exact_mod_cast hch
    push_cast
    rw [← hchR]
    have hch_ne : (n.choose p.1.2 : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : p.1.2 ≤ n)).ne'
    have hp1f : (p.1.1.factorial : ℝ) ≠ 0 := by positivity
    have hp2f : (p.1.2.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hch_ne, hp1f, hp2f]

/-- Vandermonde's identity $\sum_{j=0}^{n} \binom{n}{j}^2 = \binom{2 n}{n}$. -/
theorem sum_choose_sq_eq (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j) ^ 2 = (2 * n).choose n := by
  have h := Nat.add_choose_eq n n n
  rw [← two_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ n.choose i * n.choose j) n] at h
  rw [h]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.choose_symm hjn, sq]

private lemma sum_antidiagonal_choose_sq_eq (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, (n.choose p.1) ^ 2 = (2 * n).choose n := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ ↦ (n.choose i) ^ 2) n]
  exact sum_choose_sq_eq n

/-- Power-series coefficient of the square:
$[X^n]\,\mathrm{volPowerSeries}^2 = \frac{1}{n!\, n!} \binom{2 n}{n}$. -/
theorem coeff_volPowerSeries_sq (n : ℕ) :
    PowerSeries.coeff n (volPowerSeries ^ 2) =
      ((2 * n).choose n : ℝ) / ((n.factorial : ℝ) * n.factorial) := by
  rw [sq, PowerSeries.coeff_mul]
  have hsum :
      ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 volPowerSeries * PowerSeries.coeff p.2 volPowerSeries =
      ∑ p ∈ Finset.antidiagonal n,
        ((n.choose p.1 : ℝ) ^ 2) / ((n.factorial : ℝ) * n.factorial) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_sum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : p.1 ≤ n)
    rw [show n - p.1 = p.2 by omega] at hch
    have hchR : ((n.choose p.1 : ℝ) * (p.1.factorial : ℝ) * (p.2.factorial : ℝ)) =
        (n.factorial : ℝ) := by exact_mod_cast hch
    rw [coeff_volPowerSeries, coeff_volPowerSeries, ← hchR]
    have hch_ne : (n.choose p.1 : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : p.1 ≤ n)).ne'
    have hp1f : (p.1.factorial : ℝ) ≠ 0 := by positivity
    have hp2f : (p.2.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hch_ne, hp1f, hp2f]
  rw [hsum, ← Finset.sum_div]
  congr 1
  exact_mod_cast sum_antidiagonal_choose_sq_eq n

private def sigmaAntidiagNatEquiv : (Σ n : ℕ, Finset.antidiagonal n) ≃ ℕ × ℕ where
  toFun p := p.2.1
  invFun p := ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.mpr rfl⟩⟩
  left_inv := fun ⟨_, ⟨_, hp⟩⟩ ↦ by
    obtain rfl := Finset.mem_antidiagonal.mp hp
    rfl
  right_inv _ := rfl

private lemma summable_diagram_pow_aux (k : ℕ) (x y : ℝ) :
    Summable (fun n : ℕ ↦
      ‖(∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin k)) n,
        (Nat.multinomial Finset.univ c : ℝ) ^ 2) *
        x ^ n * y ^ n / ((n.factorial : ℝ) * n.factorial)‖) ∧
      (diagramTotalVolume x y) ^ k =
        ∑' n : ℕ,
          (∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin k)) n,
            (Nat.multinomial Finset.univ c : ℝ) ^ 2) *
            x ^ n * y ^ n / ((n.factorial : ℝ) * n.factorial) := by
  let b : ℕ → ℕ → ℝ := fun m j ↦
    (∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) j,
      (Nat.multinomial Finset.univ c : ℝ) ^ 2) *
      x ^ j * y ^ j / ((j.factorial : ℝ) * j.factorial)
  let a : ℕ → ℝ := fun j ↦ x ^ j * y ^ j / ((j.factorial : ℝ) * j.factorial)
  have hb_coeff (m j : ℕ) :
      b m j = PowerSeries.coeff j (volPowerSeries ^ m) * (x ^ j * y ^ j) := by
    dsimp [b]
    rw [coeff_volPowerSeries_pow]
    ring
  have ha_coeff (j : ℕ) :
      a j = PowerSeries.coeff j volPowerSeries * (x ^ j * y ^ j) := by
    dsimp [a]
    rw [coeff_volPowerSeries]
    ring
  have ha_norm : Summable fun n ↦ ‖a n‖ := by
    simpa only [a, add_zero] using (summable_diagram_term 0 x y).norm
  have ha_eq : diagramTotalVolume x y = ∑' n : ℕ, a n := diagramTotalVolume_eq_tsum x y
  change Summable (fun n : ℕ ↦ ‖b k n‖) ∧ (diagramTotalVolume x y) ^ k = ∑' n : ℕ, b k n
  induction k with
  | zero =>
    have hb0 : b 0 = fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0 := by
      ext n
      rw [hb_coeff, pow_zero, PowerSeries.coeff_one]
      split_ifs with hn <;> simp [hn]
    rw [hb0, pow_zero]
    refine ⟨?_, ?_⟩
    · have h0 : HasSum (fun n : ℕ ↦ ‖if n = 0 then (1 : ℝ) else 0‖) 1 := by
        refine (hasSum_ite_eq 0 (1 : ℝ)).congr_fun fun n ↦ ?_
        split_ifs <;> simp
      exact h0.summable
    · rw [tsum_eq_single 0] <;> simp
  | succ k ih =>
    rcases ih with ⟨ih_norm, ih_eq⟩
    have hanti_eq (n : ℕ) :
        (∑ p ∈ Finset.antidiagonal n, b k p.1 * a p.2) = b (k + 1) n := by
      have hsum :
          (∑ p ∈ Finset.antidiagonal n, b k p.1 * a p.2) =
            (∑ p ∈ Finset.antidiagonal n,
              PowerSeries.coeff p.1 (volPowerSeries ^ k) * PowerSeries.coeff p.2 volPowerSeries) *
              (x ^ n * y ^ n) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_sum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
        rw [hb_coeff, ha_coeff, ← hp_sum, pow_add x, pow_add y]
        ring
      rw [hsum, ← PowerSeries.coeff_mul, ← pow_succ, ← hb_coeff]
    have hprod_norm : Summable fun p : ℕ × ℕ ↦ ‖b k p.1‖ * ‖a p.2‖ :=
      ih_norm.mul_of_nonneg ha_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hsigma_norm :
        Summable fun q : Σ n : ℕ, Finset.antidiagonal n ↦ ‖b k q.2.1.1‖ * ‖a q.2.1.2‖ :=
      (sigmaAntidiagNatEquiv.summable_iff).mpr hprod_norm
    have hanti_norm :
        Summable fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n, ‖b k p.1‖ * ‖a p.2‖ := by
      refine (hsigma_norm.hasSum.sigma fun n ↦ ?_).summable
      rw [← Finset.sum_attach (Finset.antidiagonal n) fun p ↦ ‖b k p.1‖ * ‖a p.2‖]
      exact hasSum_fintype fun p : Finset.antidiagonal n ↦ ‖b k p.1.1‖ * ‖a p.1.2‖
    refine ⟨?_, ?_⟩
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hanti_norm
      rw [← hanti_eq n]
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun p _ ↦ norm_mul _ _)
    · have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ih_norm ha_norm
      rw [pow_succ, ih_eq, ha_eq, hcauchy]
      exact tsum_congr hanti_eq

/-- Analytic $k$-th power identity: for all $k \in \mathbb{N}$ and $x, y \in \mathbb{R}$,
$\mathrm{vol}(\mathrm{D}(x, y))^k = \sum_{n=0}^{\infty}
\left(\sum_{n_1 + \cdots + n_k = n} \binom{n}{n_1, \dots, n_k}^2\right)
\frac{x^n y^n}{n!\, n!}$. -/
theorem diagramTotalVolume_pow_eq_tsum (k : ℕ) (x y : ℝ) :
    (diagramTotalVolume x y) ^ k =
      ∑' n : ℕ,
        (∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin k)) n,
          (Nat.multinomial Finset.univ c : ℝ) ^ 2) *
          x ^ n * y ^ n / ((n.factorial : ℝ) * n.factorial) :=
  (summable_diagram_pow_aux k x y).2

/-- Analytic square identity:
$\mathrm{vol}(\mathrm{D}(x, y))^2 = \sum_{n=0}^{\infty} \binom{2 n}{n} \frac{x^n y^n}{n!\, n!}$.
-/
theorem diagramTotalVolume_sq_eq_tsum (x y : ℝ) :
    (diagramTotalVolume x y) ^ 2 =
      ∑' n : ℕ, ((2 * n).choose n : ℝ) * x ^ n * y ^ n / ((n.factorial : ℝ) * n.factorial) := by
  let a : ℕ → ℝ := fun n ↦ x ^ n * y ^ n / ((n.factorial : ℝ) * n.factorial)
  have ha : HasSum a (diagramTotalVolume x y) :=
    (hasSum_diagramTotalVolume x y).congr_fun fun n ↦ by
      dsimp [a]
      exact (div_mul_div_comm _ _ _ _).symm
  have ha_norm : Summable fun n ↦ ‖a n‖ := by
    simpa only [add_zero] using (summable_diagram_term 0 x y).norm
  have hprod_summable : Summable fun p : ℕ × ℕ ↦ a p.1 * a p.2 :=
    Summable.of_norm (by
      simpa only [norm_mul] using ha_norm.mul_of_nonneg ha_norm
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
  have hmul : HasSum (fun p : ℕ × ℕ ↦ a p.1 * a p.2) ((diagramTotalVolume x y) ^ 2) := by
    rw [sq]
    exact ha.mul ha hprod_summable
  have hsigma : HasSum (fun q : Σ n : ℕ, Finset.antidiagonal n ↦ a q.2.1.1 * a q.2.1.2)
      ((diagramTotalVolume x y) ^ 2) :=
    (sigmaAntidiagNatEquiv.hasSum_iff).mpr hmul
  have hanti : HasSum (fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n, a p.1 * a p.2)
      ((diagramTotalVolume x y) ^ 2) := by
    refine hsigma.sigma fun n ↦ ?_
    rw [← Finset.sum_attach (Finset.antidiagonal n) (fun p ↦ a p.1 * a p.2)]
    exact hasSum_fintype fun p : Finset.antidiagonal n ↦ a p.1.1 * a p.1.2
  refine (hanti.congr_fun fun n ↦ ?_).tsum_eq.symm
  have hterm :
      ∑ p ∈ Finset.antidiagonal n, a p.1 * a p.2 =
        ∑ p ∈ Finset.antidiagonal n,
          ((n.choose p.1 : ℝ) ^ 2 * x ^ n * y ^ n) / ((n.factorial : ℝ) * n.factorial) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_sum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : p.1 ≤ n)
    rw [show n - p.1 = p.2 by omega] at hch
    have hchR : ((n.choose p.1 : ℝ) * (p.1.factorial : ℝ) * (p.2.factorial : ℝ)) =
        (n.factorial : ℝ) := by exact_mod_cast hch
    dsimp [a]
    rw [← hchR, ← hp_sum, pow_add x, pow_add y, hp_sum]
    have hch_ne : (n.choose p.1 : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : p.1 ≤ n)).ne'
    have hp1f : (p.1.factorial : ℝ) ≠ 0 := by positivity
    have hp2f : (p.2.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hch_ne, hp1f, hp2f]
  rw [hterm, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul]
  congr 3
  exact_mod_cast (sum_antidiagonal_choose_sq_eq n).symm

/-- Formal power series inverse of `volPowerSeries`:
$1 + \sum_{n=1}^{\infty} \left(\sum_{k=1}^{n} (-1)^k
\sum_{\substack{n_1 + \cdots + n_k = n \\ n_i \ge 1}} \binom{n}{n_1, \dots, n_k}^2\right)
\frac{X^n}{n!\, n!}$. -/
noncomputable def invVolPowerSeries : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 1
    else (∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k *
      ∑ c ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) n).filter (fun c ↦ ∀ i, 1 ≤ c i),
        (Nat.multinomial Finset.univ c : ℝ) ^ 2) / ((n.factorial : ℝ) * n.factorial)

theorem invVolPowerSeries_def :
    invVolPowerSeries = PowerSeries.mk fun n ↦
      if n = 0 then 1
      else (∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k *
        ∑ c ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) n).filter (fun c ↦ ∀ i, 1 ≤ c i),
          (Nat.multinomial Finset.univ c : ℝ) ^ 2) / ((n.factorial : ℝ) * n.factorial) := by rfl

@[simp]
theorem coeff_invVolPowerSeries_zero :
    PowerSeries.coeff 0 invVolPowerSeries = 1 := by
  simp [invVolPowerSeries_def]

theorem coeff_invVolPowerSeries (n : ℕ) :
    PowerSeries.coeff n invVolPowerSeries =
      if n = 0 then 1
      else (∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k *
        ∑ c ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) n).filter (fun c ↦ ∀ i, 1 ≤ c i),
          (Nat.multinomial Finset.univ c : ℝ) ^ 2) / ((n.factorial : ℝ) * n.factorial) := by
  rw [invVolPowerSeries_def, PowerSeries.coeff_mk]

private noncomputable def volPowerSeriesTail : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else 1 / ((n.factorial : ℝ) * n.factorial)

private lemma volPowerSeries_eq_one_add_tail : volPowerSeries = 1 + volPowerSeriesTail := by
  ext n
  rcases n with _ | m <;> simp [volPowerSeries, volPowerSeriesTail]

private lemma coeff_volPowerSeriesTail_pow (k n : ℕ) :
    PowerSeries.coeff n (volPowerSeriesTail ^ k) =
      (∑ c ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) n).filter (fun c ↦ ∀ i, 1 ≤ c i),
        (Nat.multinomial Finset.univ c : ℝ) ^ 2) / ((n.factorial : ℝ) * n.factorial) := by
  induction k generalizing n with
  | zero =>
    have huniv : (Finset.univ : Finset (Fin 0)) = ∅ := rfl
    rw [pow_zero, PowerSeries.coeff_one, huniv, Finset.piAntidiag_empty]
    split_ifs with hn
    · subst hn; simp
    · simp
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    have hsplit :
        (∑ c ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (k + 1))) n).filter
            (fun c ↦ ∀ i, 1 ≤ c i),
          (Nat.multinomial Finset.univ c : ℝ) ^ 2) =
          ∑ p ∈ (Finset.antidiagonal n).attach,
            if p.1.2 = 0 then 0
            else ∑ c ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) p.1.1).filter
                (fun c ↦ ∀ i, 1 ≤ c i),
              (Nat.multinomial Finset.univ (Fin.snoc c p.1.2 : Fin (k + 1) → ℕ) : ℝ) ^ 2 := by
      have hsub :
          ∀ p ∈ (Finset.antidiagonal n).attach,
            (if p.1.2 = 0 then 0
             else ∑ c ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) p.1.1).filter
                 (fun c ↦ ∀ i, 1 ≤ c i),
               (Nat.multinomial Finset.univ (Fin.snoc c p.1.2 : Fin (k + 1) → ℕ) : ℝ) ^ 2) =
              ∑ c ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) p.1.1).filter
                  (fun c ↦ (∀ i, 1 ≤ c i) ∧ 1 ≤ p.1.2),
                (Nat.multinomial Finset.univ (Fin.snoc c p.1.2 : Fin (k + 1) → ℕ) : ℝ) ^ 2 := by
        intro p _
        split_ifs with hp2
        · have hempty :
              (Finset.piAntidiag (Finset.univ : Finset (Fin k)) p.1.1).filter
                (fun c ↦ (∀ i, 1 ≤ c i) ∧ 1 ≤ p.1.2) = ∅ := by
            ext c; simp [hp2]
          rw [hempty, Finset.sum_empty]
        · have hp2_pos : 1 ≤ p.1.2 := Nat.one_le_iff_ne_zero.mpr hp2
          congr 1
          exact Finset.filter_congr fun c _ ↦ by simp [hp2_pos]
      rw [Finset.sum_congr rfl hsub,
        ← Finset.sum_sigma ((Finset.antidiagonal n).attach)
          (fun p ↦ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) p.1.1).filter
            (fun c ↦ (∀ i, 1 ≤ c i) ∧ 1 ≤ p.1.2))
          (fun q ↦ (Nat.multinomial Finset.univ (Fin.snoc q.2 q.1.1.2 : Fin (k + 1) → ℕ) : ℝ) ^ 2)]
      symm
      refine Finset.sum_bij
        (fun q _ ↦ (Fin.snoc q.2 q.1.1.2 : Fin (k + 1) → ℕ))
        (fun q hq ↦ by
          obtain ⟨_, hc_filt⟩ := Finset.mem_sigma.mp hq
          obtain ⟨hc_diag, hc1, hp2⟩ := Finset.mem_filter.mp hc_filt
          refine Finset.mem_filter.mpr ⟨(piAntidiagSuccEquiv k n ⟨q.1, ⟨q.2, hc_diag⟩⟩).2, ?_⟩
          intro i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simpa using hp2
          · simpa using hc1 j)
        ?_ ?_ ?_
      · intro q₁ _ q₂ _ h
        obtain ⟨p₁, c₁⟩ := q₁
        obtain ⟨p₂, c₂⟩ := q₂
        have hp12 : p₁.1.2 = p₂.1.2 := by simpa using congrFun h (Fin.last k)
        have hc12 : c₁ = c₂ := funext fun j ↦ by simpa using congrFun h j.castSucc
        have hp1_sum : p₁.1.1 + p₁.1.2 = n := Finset.mem_antidiagonal.mp p₁.2
        have hp2_sum : p₂.1.1 + p₂.1.2 = n := Finset.mem_antidiagonal.mp p₂.2
        have hp_eq : p₁ = p₂ := Subtype.ext (Prod.ext (by omega) hp12)
        subst hp_eq hc12
        rfl
      · intro c hc
        obtain ⟨hc_diag, hc_pos⟩ := Finset.mem_filter.mp hc
        let q0 := (piAntidiagSuccEquiv k n).symm ⟨c, hc_diag⟩
        have hc_init : ∀ i : Fin k, 1 ≤ q0.2.1 i := by
          intro i; simpa [q0, piAntidiagSuccEquiv, Fin.init] using hc_pos i.castSucc
        have hc_last : 1 ≤ q0.1.1.2 := by
          simpa [q0, piAntidiagSuccEquiv] using hc_pos (Fin.last k)
        exact ⟨⟨q0.1, q0.2.1⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_attach _ q0.1,
            Finset.mem_filter.mpr ⟨q0.2.2, hc_init, hc_last⟩⟩,
          congrArg Subtype.val ((piAntidiagSuccEquiv k n).apply_symm_apply ⟨c, hc_diag⟩)⟩
      · intro q _; rfl
    rw [← Finset.sum_attach (Finset.antidiagonal n), hsplit, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [ih p.1.1, volPowerSeriesTail, PowerSeries.coeff_mk]
    split_ifs with hp2
    · simp
    · rw [div_mul_div_comm, Finset.sum_mul, Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hsum_c : ∑ i : Fin k, c i = p.1.1 :=
        (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hc).1).1
      have hp_sum : p.1.1 + p.1.2 = n := Finset.mem_antidiagonal.mp p.2
      rw [multinomial_fin_snoc, hsum_c, show p.1.2 + p.1.1 = n by omega]
      have hch := Nat.choose_mul_factorial_mul_factorial (by omega : p.1.2 ≤ n)
      rw [show n - p.1.2 = p.1.1 by omega] at hch
      have hchR : ((n.choose p.1.2 : ℝ) * (p.1.2.factorial : ℝ) * (p.1.1.factorial : ℝ)) =
          (n.factorial : ℝ) := by exact_mod_cast hch
      push_cast
      rw [← hchR]
      have hch_ne : (n.choose p.1.2 : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : p.1.2 ≤ n)).ne'
      have hp1f : (p.1.1.factorial : ℝ) ≠ 0 := by positivity
      have hp2f : (p.1.2.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hch_ne, hp1f, hp2f]

private lemma coeff_volPowerSeriesTail_pow_eq_zero {k n : ℕ} (hnk : n < k) :
    PowerSeries.coeff n (volPowerSeriesTail ^ k) = 0 := by
  rw [coeff_volPowerSeriesTail_pow]
  have hempty :
      (Finset.piAntidiag (Finset.univ : Finset (Fin k)) n).filter (fun c ↦ ∀ i, 1 ≤ c i) = ∅ := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true,
      Finset.notMem_empty, iff_false, not_and]
    intro hsum hpos
    have hsum' : ∑ i : Fin k, c i = n := hsum
    have hge : k ≤ ∑ i : Fin k, c i := by
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) fun i _ ↦ hpos i
    omega
  rw [hempty, Finset.sum_empty, zero_div]

/-- Formal multiplicative inverse identity in $\mathbb{R}\llbracket X\rrbracket$:
`volPowerSeries * invVolPowerSeries = 1`. -/
theorem volPowerSeries_mul_invVolPowerSeries :
    volPowerSeries * invVolPowerSeries = 1 := by
  ext n
  let S : PowerSeries ℝ := ∑ k ∈ Finset.range (n + 1), (-volPowerSeriesTail) ^ k
  have hS_coeff : ∀ m ≤ n, PowerSeries.coeff m S = PowerSeries.coeff m invVolPowerSeries := by
    intro m hm
    dsimp [S]
    rw [map_sum]
    simp_rw [← neg_one_smul ℝ volPowerSeriesTail, smul_pow, map_smul, smul_eq_mul]
    rw [Finset.sum_range_succ', pow_zero, one_mul, pow_zero, PowerSeries.coeff_one,
      coeff_invVolPowerSeries]
    rcases m with _ | r
    · simp only [↓reduceIte]
      have hzero : ∀ k ∈ Finset.range n,
          (-1 : ℝ) ^ (k + 1) * PowerSeries.coeff 0 (volPowerSeriesTail ^ (k + 1)) = 0 := by
        intro k _
        rw [coeff_volPowerSeriesTail_pow_eq_zero (by omega : 0 < k + 1), mul_zero]
      rw [Finset.sum_eq_zero hzero]
      norm_num
    · simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
      have hrange :
          ∑ k ∈ Finset.range n,
              (-1 : ℝ) ^ (k + 1) * PowerSeries.coeff (r + 1) (volPowerSeriesTail ^ (k + 1)) =
            ∑ k ∈ Finset.Icc 1 (r + 1),
              (-1 : ℝ) ^ k * PowerSeries.coeff (r + 1) (volPowerSeriesTail ^ k) := by
        rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k ↦ (-1 : ℝ) ^ k *
          PowerSeries.coeff (r + 1) (volPowerSeriesTail ^ k)) 0 n 1]
        have hico : Finset.Ico (0 + 1) (n + 1) = Finset.Icc 1 n := by
          ext k
          simp
        rw [hico]
        refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hm) fun k hk hnot ↦ ?_).symm
        have hgt : r + 1 < k := by
          rw [Finset.mem_Icc] at hk hnot
          omega
        rw [coeff_volPowerSeriesTail_pow_eq_zero hgt, mul_zero]
      rw [hrange]
      simp_rw [coeff_volPowerSeriesTail_pow, ← mul_div_assoc]
      rw [← Finset.sum_div]
  have hmul_eq : PowerSeries.coeff n (volPowerSeries * invVolPowerSeries) =
      PowerSeries.coeff n (volPowerSeries * S) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp2 : p.2 ≤ n := by
      have := Finset.mem_antidiagonal.mp hp
      omega
    rw [hS_coeff p.2 hp2]
  have hgeom : volPowerSeries * S = 1 - (-volPowerSeriesTail) ^ (n + 1) := by
    rw [volPowerSeries_eq_one_add_tail]
    dsimp [S]
    have hg := geom_sum_mul_neg (-volPowerSeriesTail) (n + 1)
    rw [sub_neg_eq_add] at hg
    rw [mul_comm]
    exact hg
  rw [hmul_eq, hgeom, map_sub, ← neg_one_smul ℝ volPowerSeriesTail, smul_pow, map_smul,
    smul_eq_mul, coeff_volPowerSeriesTail_pow_eq_zero (Nat.lt_succ_self n), mul_zero, sub_zero]

/-! ### Continuous Binomial Coefficients and Linear ODE -/

/-- The continuous binomial coefficient ${x \brace s}$ of Cano–Díaz:
${x \brace s} = \sum_{n=0}^{\infty} \frac{2(n + 1) + x}{(n + 1)!\, n!} s^n (x - s)^n =
2 I_0(2\sqrt{s(x - s)}) + \frac{x}{\sqrt{s(x - s)}} I_1(2\sqrt{s(x - s)})$. -/
noncomputable def contBinom (x s : ℝ) : ℝ :=
  ∑' n : ℕ, ((2 * (n + 1 : ℝ) + x) / (((n + 1).factorial : ℝ) * (n.factorial : ℝ))) *
    s ^ n * (x - s) ^ n

theorem contBinom_def (x s : ℝ) :
    contBinom x s =
      ∑' n : ℕ, ((2 * (n + 1 : ℝ) + x) / (((n + 1).factorial : ℝ) * (n.factorial : ℝ))) *
        s ^ n * (x - s) ^ n := by rfl

/-- For $s < x$, the continuous binomial coefficient ${x \brace s}$ is
expressed in terms of $\rho(x, y) = \mathrm{vol}(\mathrm{D}(x, y))$ by
${x \brace s} = 2\rho(s, x - s) + \frac{x}{x - s}\frac{\partial \rho}{\partial x}(s, x - s)$. -/
theorem contBinom_eq_diagramTotalVolume {x s : ℝ} (hsx : s < x) :
    contBinom x s =
      2 * diagramTotalVolume s (x - s) +
        (x / (x - s)) * deriv (fun u ↦ diagramTotalVolume u (x - s)) s := by
  have hy_ne : x - s ≠ 0 := sub_ne_zero.mpr hsx.ne'
  rw [contBinom_def, diagramTotalVolume_eq_tsum, ← iteratedDeriv_one,
    iteratedDeriv_x_diagramTotalVolume_eq_tsum 1 s (x - s), ← tsum_mul_left, ← tsum_mul_left]
  have hs1 : Summable fun n : ℕ ↦
      2 * (s ^ n * (x - s) ^ n / ((n.factorial : ℝ) * n.factorial)) :=
    Summable.mul_left 2 (by simpa only [add_zero] using summable_diagram_term 0 s (x - s))
  have hs2 : Summable fun n : ℕ ↦
      (x / (x - s)) * (s ^ n * (x - s) ^ (n + 1) / ((n.factorial : ℝ) * (n + 1).factorial)) :=
    Summable.mul_left (x / (x - s)) (summable_diagram_term 1 s (x - s))
  rw [← hs1.tsum_add hs2]
  refine tsum_congr fun n ↦ ?_
  rw [pow_succ (x - s) n, Nat.factorial_succ n]
  push_cast
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hy_ne, hn1, hnf]

/-- Boundary evaluation at $s = x$: ${x \brace x} = 2 + x$. -/
theorem contBinom_self (x : ℝ) : contBinom x x = 2 + x := by
  rw [contBinom_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [sub_self, zero_pow hn]

/-- Boundary evaluation at $s = 0$: ${x \brace 0} = 2 + x$. -/
theorem contBinom_zero_left (x : ℝ) : contBinom x 0 = 2 + x := by
  rw [contBinom_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- Modified Bessel representation of the continuous binomial coefficient from Cano–Díaz:
${x \brace s} = 2 I_0(2\sqrt{s(x - s)}) + \frac{x}{\sqrt{s(x - s)}} I_1(2\sqrt{s(x - s)})$
for $0 < s < x$. -/
theorem contBinom_eq_besselI {x s : ℝ} (hs : 0 < s) (hsx : s < x) :
    contBinom x s =
      2 * Real.besselI 0 (2 * Real.sqrt (s * (x - s))) +
        (x / Real.sqrt (s * (x - s))) * Real.besselI 1 (2 * Real.sqrt (s * (x - s))) := by
  have hy : 0 < x - s := sub_pos.mpr hsx
  rw [contBinom_eq_diagramTotalVolume hsx, diagramTotalVolume_eq_besselI_zero hs.le hy.le,
    ← iteratedDeriv_one, iteratedDeriv_x_diagramTotalVolume_eq_besselI 1 hs hy]
  simp only [Nat.cast_one]
  rw [← Real.sqrt_eq_rpow, Real.sqrt_div hy.le]
  have hss : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hsy : Real.sqrt (x - s) ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have hysq : x - s = Real.sqrt (x - s) * Real.sqrt (x - s) := (Real.mul_self_sqrt hy.le).symm
  calc 2 * Real.besselI 0 (2 * Real.sqrt (s * (x - s))) +
        x / (x - s) * (Real.sqrt (x - s) / Real.sqrt s *
          Real.besselI 1 (2 * Real.sqrt (s * (x - s))))
      = 2 * Real.besselI 0 (2 * Real.sqrt (s * (x - s))) +
          x / (Real.sqrt (x - s) * Real.sqrt (x - s)) *
            (Real.sqrt (x - s) / Real.sqrt s *
              Real.besselI 1 (2 * Real.sqrt (s * (x - s)))) := by nth_rw 2 [hysq]
    _ = 2 * Real.besselI 0 (2 * Real.sqrt (s * (x - s))) +
          x / (Real.sqrt s * Real.sqrt (x - s)) *
            Real.besselI 1 (2 * Real.sqrt (s * (x - s))) := by
        field_simp [hss, hsy]
    _ = 2 * Real.besselI 0 (2 * Real.sqrt (s * (x - s))) +
          x / Real.sqrt (s * (x - s)) * Real.besselI 1 (2 * Real.sqrt (s * (x - s))) := by
        rw [Real.sqrt_mul hs.le]

/-- First-order non-homogeneous linear differential equation satisfied by
$\rho(x, y) = \mathrm{vol}(\mathrm{D}(x, y))$ for $x > 0$ and $y > 0$:
$(x + y)\frac{\partial \rho}{\partial x}(x, y) + 2 y\,\rho(x, y) - y {x + y \brace x} = 0$. -/
theorem diagramTotalVolume_contBinom_ode {x y : ℝ} (_hx : 0 < x) (hy : 0 < y) :
    (x + y) * deriv (fun s ↦ diagramTotalVolume s y) x +
      2 * y * diagramTotalVolume x y - y * contBinom (x + y) x = 0 := by
  have hthm := contBinom_eq_diagramTotalVolume (by linarith : x < x + y)
  have hsub : x + y - x = y := by ring
  rw [hsub] at hthm
  rw [hthm]
  have hy_ne : y ≠ 0 := hy.ne'
  field_simp [hy_ne]
  ring

/-- Counterexample showing that the formal multiplicative inverse series $\sum_{n=0}^{\infty}
c_n X^n$ (`invVolPowerSeries`) of $\mathrm{vol}(\mathrm{D}(x, y)) = \sum_{n=0}^{\infty}
\frac{X^n}{(n!)^2}$ ($X = x y$) diverges at $(x, y) = (2, 2)$ ($X = 4$), since
$g(t) = \sum_{n=0}^{\infty} \frac{(-t)^n}{(n!)^2}$ vanishes on $[0, 2]$ ($g(0) = 1 > 0$ and
$g(2) < 0$), contradicting the Cauchy product identity $1 = g(t_0) \sum_{n=0}^{\infty} c_n (-t_0)^n$
if the series converged at $X = 4$. -/
theorem erratum_thm17d_divergence_counterexample :
    ¬ Summable (fun n : ℕ ↦ PowerSeries.coeff n invVolPowerSeries * (2 * 2 : ℝ) ^ n) := by
  intro hsum4
  have hsum4' : Summable (fun n : ℕ ↦ PowerSeries.coeff n invVolPowerSeries * (4 : ℝ) ^ n) := by
    simpa only [show (2 * 2 : ℝ) = 4 by norm_num] using hsum4
  let g : ℝ → ℝ := fun t ↦ ∑' n : ℕ, (-t) ^ n / ((n.factorial : ℝ) * n.factorial)
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 2) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_tsum (fun n ↦ by fun_prop)
      (by simpa only [one_pow, mul_one, add_zero] using summable_diagram_term 0 2 1) fun n t ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonneg t.2.1,
      abs_of_pos (by positivity : (0 : ℝ) < (n.factorial : ℝ) * n.factorial)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ t.2.1 t.2.2 n) (by positivity)
  have hg0 : g 0 = 1 := by
    dsimp [g]; rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [hn]
  have hg2 : g 2 < 0 := by
    let a : ℕ → ℝ := fun n ↦ (-2 : ℝ) ^ n / ((n.factorial : ℝ) * n.factorial)
    have ha_sum : Summable a := by
      simpa only [a, one_pow, mul_one, add_zero] using summable_diagram_term 0 (-2) 1
    have hsplit : g 2 = (∑ i ∈ Finset.range 4, a i) + ∑' m : ℕ, a (m + 4) :=
      (ha_sum.sum_add_tsum_nat_add 4).symm
    have hhead : ∑ i ∈ Finset.range 4, a i = -2 / 9 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, a, Nat.factorial]
      norm_num
    have hfact : ∀ m : ℕ, (24 : ℝ) * (4 : ℝ) ^ m ≤ ((m + 4).factorial : ℝ) := by
      intro m; induction m with
      | zero => simp only [pow_zero, mul_one, Nat.factorial]; norm_num
      | succ m ihm =>
        rw [show m + 1 + 4 = (m + 4) + 1 by omega, Nat.factorial_succ]; push_cast
        have hm4 : (4 : ℝ) ≤ (m : ℝ) + 4 + 1 := by
          have : (4 : ℝ) ≤ (m : ℝ) + 4 := by exact_mod_cast (by omega : 4 ≤ m + 4)
          linarith
        calc (24 : ℝ) * (4 : ℝ) ^ (m + 1) = (4 : ℝ) * ((24 : ℝ) * (4 : ℝ) ^ m) := by ring
          _ ≤ ((m : ℝ) + 4 + 1) * ((m + 4).factorial : ℝ) :=
              mul_le_mul hm4 ihm (by positivity) (by linarith)
    let u : ℕ → ℝ := fun m ↦ (1 / 36 : ℝ) * (1 / 8 : ℝ) ^ m
    have hu_sum : Summable u :=
      Summable.mul_left _ (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    have hbound : ∀ m : ℕ, ‖a (m + 4)‖ ≤ u m := by
      intro m; dsimp [a, u]
      rw [abs_div, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by positivity : (0 : ℝ) < ((m + 4).factorial : ℝ) * (m + 4).factorial)]
      have hden : (576 : ℝ) * (16 : ℝ) ^ m ≤ (((m + 4).factorial : ℝ) * (m + 4).factorial) := by
        calc (576 : ℝ) * (16 : ℝ) ^ m = ((24 : ℝ) * (4 : ℝ) ^ m) ^ 2 := by
              rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, show (4 : ℝ) ^ 2 = 16 by norm_num]
              norm_num
          _ ≤ ((m + 4).factorial : ℝ) ^ 2 := sq_le_sq'
              (by linarith [hfact m, show (0 : ℝ) ≤ (24 : ℝ) * (4 : ℝ) ^ m by positivity]) (hfact m)
          _ = ((m + 4).factorial : ℝ) * (m + 4).factorial := sq _
      calc (2 : ℝ) ^ (m + 4) / (((m + 4).factorial : ℝ) * (m + 4).factorial)
          ≤ (2 : ℝ) ^ (m + 4) / ((576 : ℝ) * (16 : ℝ) ^ m) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = (1 / 36 : ℝ) * (1 / 8 : ℝ) ^ m := by
            rw [pow_add, div_pow, one_pow, show (16 : ℝ) = 2 * 8 by norm_num, mul_pow]
            field_simp [(by positivity : (2 : ℝ) ^ m ≠ 0), (by positivity : (8 : ℝ) ^ m ≠ 0)]
            norm_num
    have ha_tail : Summable fun m : ℕ ↦ ‖a (m + 4)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hu_sum
    have h1 : ∑' m : ℕ, a (m + 4) ≤ ∑' m : ℕ, ‖a (m + 4)‖ :=
      (Real.le_norm_self _).trans (norm_tsum_le_tsum_norm ha_tail)
    have h2 : (∑' m : ℕ, ‖a (m + 4)‖) ≤ ∑' m : ℕ, u m := Summable.tsum_le_tsum hbound ha_tail hu_sum
    have h3 : ∑' m : ℕ, u m = 2 / 63 := by
      dsimp [u]; rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    calc g 2 = (∑ i ∈ Finset.range 4, a i) + ∑' m : ℕ, a (m + 4) := hsplit
      _ ≤ -2 / 9 + 2 / 63 := by linarith only [hhead, h1, h2, h3]
      _ < 0 := by norm_num
  obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := intermediate_value_Icc'
    (by norm_num : (0 : ℝ) ≤ 2) hg_cont (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc (g 2) (g 0))
  let x : ℝ := -t₀
  have hx_abs : |x| ≤ 2 := by dsimp [x]; rw [abs_neg, abs_of_nonneg ht₀_mem.1]; exact ht₀_mem.2
  let f : ℕ → ℝ := fun n ↦ PowerSeries.coeff n volPowerSeries * x ^ n
  let h : ℕ → ℝ := fun n ↦ PowerSeries.coeff n invVolPowerSeries * x ^ n
  have hf_norm : Summable fun n ↦ ‖f n‖ := by
    have heq : (fun n ↦ ‖f n‖) =
        fun n ↦ ‖x ^ n * (1 : ℝ) ^ (n + 0) / ((n.factorial : ℝ) * (n + 0).factorial)‖ := by
      ext n; dsimp [f]; rw [coeff_volPowerSeries]; ring_nf
    rw [heq]; exact (summable_diagram_term 0 x 1).norm
  have hh_norm : Summable fun n ↦ ‖h n‖ := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum4'.tendsto_atTop_zero 1 zero_lt_one
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (summable_geometric_two.comp_injective (add_left_injective N))
    have hNm := hN (m + N) (Nat.le_add_left N m); rw [Real.dist_eq, sub_zero] at hNm
    dsimp [h]; rw [abs_mul, abs_pow]
    have hcoeff : |PowerSeries.coeff (m + N) invVolPowerSeries| * 4 ^ (m + N) ≤ 1 := by
      simpa only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)] using hNm.le
    calc |PowerSeries.coeff (m + N) invVolPowerSeries| * |x| ^ (m + N)
        ≤ |PowerSeries.coeff (m + N) invVolPowerSeries| * 2 ^ (m + N) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx_abs _) (abs_nonneg _)
      _ = (|PowerSeries.coeff (m + N) invVolPowerSeries| * 4 ^ (m + N)) *
            (1 / 2 : ℝ) ^ (m + N) := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, div_pow, one_pow]
          have h2m : (2 : ℝ) ^ (m + N) ≠ 0 := by positivity
          field_simp [h2m]
      _ ≤ 1 * (1 / 2 : ℝ) ^ (m + N) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (1 / 2 : ℝ) ^ (m + N) := one_mul _
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hh_norm
  have hsum_f : ∑' n, f n = 0 := by
    have heq : f = fun n ↦ (-t₀) ^ n / ((n.factorial : ℝ) * n.factorial) := by
      ext n; dsimp [f, x]; rw [coeff_volPowerSeries]; ring
    dsimp [g] at ht₀_zero; rw [heq]; exact ht₀_zero
  have hanti_eq : (∑' n, ∑ kl ∈ Finset.antidiagonal n, f kl.1 * h kl.2) =
      ∑' n : ℕ, if n = 0 then (1 : ℝ) else 0 := by
    refine tsum_congr fun n ↦ ?_
    have hterm : (∑ kl ∈ Finset.antidiagonal n, f kl.1 * h kl.2) =
        (∑ kl ∈ Finset.antidiagonal n,
          PowerSeries.coeff kl.1 volPowerSeries * PowerSeries.coeff kl.2 invVolPowerSeries) *
          x ^ n := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      have hkl_sum : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
      dsimp [f, h]; rw [← hkl_sum, pow_add x]; ring
    rw [hterm, ← PowerSeries.coeff_mul, volPowerSeries_mul_invVolPowerSeries, PowerSeries.coeff_one]
    split_ifs with hn <;> simp [hn]
  rw [hsum_f, zero_mul, hanti_eq] at hcauchy
  have hone : (∑' n : ℕ, if n = 0 then (1 : ℝ) else 0) = 1 := by rw [tsum_eq_single 0] <;> simp
  linarith

end Papers.arxiv_2507_14460
