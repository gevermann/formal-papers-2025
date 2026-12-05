module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinling Wang, Xiaoyu Shen, Fang Fang, "A
   Note on the Conditions for COS Convergence", arXiv:2512.02745 (v1),
   https://arxiv.org/abs/2512.02745. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2512_02745.MultidimParseval

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Weighted Multidimensional COS Moment Bounds and Rectangular Truncation

This module formalizes Proposition 2 (`\label{prop:moment-d}`) and Remark 2 from Section 4 of Wang,
Shen, and Fang (`arXiv:2512.02745v1`), establishing the cube norm comparison inequalities,
weighted lattice Cauchy-Schwarz inequality (`\label{eq:I-k-bound}`), explicit tail cosine energy
bounds $B_d(L) \le C_{d,p} L^{-p} \int_{\mathbb{R}^d \setminus [-L, L]^d} |x|^p |f(x)|^2\,dx$,
$O(L^{-p})$ decay rate, $d$-dimensional COS-admissibility for $p > d \ge 1$, and the rectangular
truncation generalization on $\prod_{i=1}^d [-L_i, L_i]$.

## Main declarations

* `norm_bounds_on_latticeCube`, `norm_zVec_rpow_le_on_latticeCube`: Euclidean norm comparison
  $(2|m| - \sqrt{d}) L \le |x| \le (2|m| + \sqrt{d}) L$ and convexity bound
  $|m|^p \le \frac{1}{2}((|x|/L)^p + d^{p/2})$ on $Q_m$.
* `sq_setIntegral_compl_symmCube_cos_le`: weighted lattice Cauchy-Schwarz inequality
  (`\label{eq:I-k-bound}`).
* `summableCosTailEnergy_of_moment`, `cosTailEnergy_le_of_moment`,
  `cosTailEnergy_isBigO_of_moment`, `isCosAdmissible_of_moment`: Proposition 2 (modewise
  summability, explicit tail moment bound, $O(L^{-p})$ decay, and $d$-dimensional
  COS-admissibility).
* `summableCosTailEnergyRect_of_moment`, `cosTailEnergyRect_le_of_moment`,
  `cosTailEnergyRect_isBigO_of_moment`, `tendsto_cosTailEnergyRect_of_moment`: Remark 2
  (rectangular truncation summability, explicit $(\min_i L_i)^{-p}$ bound, $O((\min_i L_i)^{-p})$
  rate, and convergence to $0$ as $\min_i L_i \to \infty$).

## Source correspondence

* `main.tex` (`arXiv:2512.02745v1`, Section 4):
  * Proposition 2 (`\label{prop:moment-d}`, lines 291–314 & proof lines 343–487):
    * Weighted Cauchy-Schwarz `\label{eq:I-k-bound}` (lines 371–380):
      `sq_setIntegral_compl_symmCube_cos_le`.
    * Cube geometry bounds (lines 427–445): `norm_bounds_on_latticeCube`,
      `norm_zVec_rpow_le_on_latticeCube`.
    * Main tail bound, $O(L^{-p})$ rate, and admissibility (lines 302–313, 478–486):
      `summableCosTailEnergy_of_moment`, `cosTailEnergy_le_of_moment`,
      `cosTailEnergy_isBigO_of_moment`, `isCosAdmissible_of_moment`.
  * Remark 2 (lines 490–503): `summableCosTailEnergyRect_of_moment`,
    `cosTailEnergyRect_le_of_moment`, `cosTailEnergyRect_isBigO_of_moment`,
    `tendsto_cosTailEnergyRect_of_moment`.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

namespace Papers.arxiv_2512_02745

section CubeGeometry

/-- Euclidean norm bounds on a lattice cube $Q_m = \prod_{i=1}^d [(2m_i - 1)L, (2m_i + 1)L]$:
for $L > 0$ and $x \in Q_m$, $(2|m| - \sqrt{d}) L \le |x| \le (2|m| + \sqrt{d}) L$. -/
theorem norm_bounds_on_latticeCube {d : ℕ} {L : ℝ} (hL : 0 < L) (m : Fin d → ℤ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ latticeCube d L m) :
    (2 * ‖WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ))‖ - Real.sqrt (d : ℝ)) * L ≤ ‖x‖ ∧
      ‖x‖ ≤ (2 * ‖WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ))‖ + Real.sqrt (d : ℝ)) * L := by
  let c : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ 2 * (m i : ℝ) * L
  have hc_norm : ‖c‖ = 2 * ‖WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ))‖ * L := by
    have hc_eq : c = (2 * L) • WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ)) := by
      ext i; simp [c]; ring
    rw [hc_eq, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * L)]
    ring
  have hdiff : ‖x - c‖ ≤ Real.sqrt (d : ℝ) * L := by
    have hsq : ‖x - c‖ ^ 2 ≤ (Real.sqrt (d : ℝ) * L) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      calc
        ∑ i : Fin d, ‖(x - c) i‖ ^ 2
          ≤ ∑ _i : Fin d, L ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hxi := mem_latticeCube_iff.mp hx i
            have habs : |x i - 2 * (m i : ℝ) * L| ≤ L :=
              abs_le.mpr ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
            have hcomp : (x - c) i = x i - 2 * (m i : ℝ) * L := by simp [c]
            rw [hcomp, Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = (d : ℝ) * L ^ 2 := by simp
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
  have h1 : ‖c‖ ≤ ‖x‖ + ‖x - c‖ := by
    have hsplit : c = x - (x - c) := by abel
    calc
      ‖c‖ = ‖x - (x - c)‖ := congrArg norm hsplit
      _ ≤ ‖x‖ + ‖x - c‖ := norm_sub_le _ _
  have h2 : ‖x‖ ≤ ‖c‖ + ‖x - c‖ := by
    have hsplit : x = c + (x - c) := by abel
    calc
      ‖x‖ = ‖c + (x - c)‖ := congrArg norm hsplit
      _ ≤ ‖c‖ + ‖x - c‖ := norm_add_le _ _
  rw [hc_norm] at h1 h2
  exact ⟨by linarith, by linarith⟩

private lemma norm_zVec_rpow_le_on_rectLatticeBox {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : (d : ℝ) < p)
    {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) {Lmin : ℝ} (hLmin_pos : 0 < Lmin)
    (hLmin_le : ∀ i : Fin d, Lmin ≤ L i) (m : Fin d → ℤ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ rectLatticeBox L m) :
    ‖WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ))‖ ^ p ≤
      (1 / 2 : ℝ) * (Lmin ^ (-p) * ‖x‖ ^ p + (d : ℝ) ^ (p / 2)) := by
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ (m i : ℝ)
  let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ x i / L i
  have hy_le : ‖y‖ ≤ ‖x‖ / Lmin := by
    have hy_sq : ‖y‖ ^ 2 ≤ (‖x‖ / Lmin) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, div_pow, PiLp.norm_sq_eq_of_L2, Finset.sum_div]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [y, Real.norm_eq_abs, sq_abs, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hLmin_pos 2)
        (pow_le_pow_left₀ hLmin_pos.le (hLmin_le i) 2)
    nlinarith [norm_nonneg y, div_nonneg (norm_nonneg x) hLmin_pos.le]
  have hdiff_le : ‖(2 : ℝ) • v - y‖ ≤ Real.sqrt (d : ℝ) := by
    have hdiff_sq : ‖(2 : ℝ) • v - y‖ ^ 2 ≤ (d : ℝ) := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc
        ∑ i : Fin d, ‖((2 : ℝ) • v - y) i‖ ^ 2
          ≤ ∑ _i : Fin d, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hxi := mem_rectLatticeBox_iff.mp hx i
            have hLi : 0 < L i := hL i
            have h1 : 2 * (m i : ℝ) - 1 ≤ x i / L i := (le_div_iff₀ hLi).mpr hxi.1
            have h2 : x i / L i ≤ 2 * (m i : ℝ) + 1 := (div_le_iff₀ hLi).mpr hxi.2
            have habs : |2 * (m i : ℝ) - x i / L i| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            have hcomp : ((2 : ℝ) • v - y) i = 2 * (m i : ℝ) - x i / L i := by
              simp [v, y]
            rw [hcomp, Real.norm_eq_abs]
            nlinarith [abs_nonneg (2 * (m i : ℝ) - x i / L i)]
        _ = (d : ℝ) := by simp
    exact Real.le_sqrt_of_sq_le hdiff_sq
  have hv_le : ‖v‖ ≤ (1 / 2 : ℝ) * (‖x‖ / Lmin) + (1 / 2 : ℝ) * Real.sqrt (d : ℝ) := by
    have htri : ‖(2 : ℝ) • v‖ ≤ ‖y‖ + ‖(2 : ℝ) • v - y‖ := by
      have hsplit : (2 : ℝ) • v = y + ((2 : ℝ) • v - y) := by abel
      calc
        ‖(2 : ℝ) • v‖ = ‖y + ((2 : ℝ) • v - y)‖ := congrArg norm hsplit
        _ ≤ ‖y‖ + ‖(2 : ℝ) • v - y‖ := norm_add_le _ _
    rw [norm_smul, Real.norm_ofNat] at htri
    linarith
  have hp1 : (1 : ℝ) ≤ p := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hconv := (convexOn_rpow hp1).2 (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ ‖x‖ / Lmin))
    (Set.mem_Ici.mpr (Real.sqrt_nonneg (d : ℝ)))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hpow_le :
      ‖v‖ ^ p ≤ (1 / 2 : ℝ) * (‖x‖ / Lmin) ^ p + (1 / 2 : ℝ) * (Real.sqrt (d : ℝ)) ^ p :=
    (Real.rpow_le_rpow (norm_nonneg v) hv_le (by linarith)).trans hconv
  have hdiv_pow : (‖x‖ / Lmin) ^ p = Lmin ^ (-p) * ‖x‖ ^ p := by
    rw [Real.div_rpow (norm_nonneg x) hLmin_pos.le, Real.rpow_neg hLmin_pos.le, div_eq_mul_inv,
      mul_comm]
  have hsqrt_pow : (Real.sqrt (d : ℝ)) ^ p = (d : ℝ) ^ (p / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg d)]
    ring_nf
  rw [hdiv_pow, hsqrt_pow] at hpow_le
  linarith

/-- Convexity lattice-norm bound on $Q_m$: for $p > d \ge 1$, $L > 0$, and $x \in Q_m$,
$|m| \le (|x|/L + \sqrt{d})/2$ and $|m|^p \le \frac{1}{2}((|x|/L)^p + d^{p/2})$. -/
theorem norm_zVec_rpow_le_on_latticeCube {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : (d : ℝ) < p)
    {L : ℝ} (hL : 0 < L) (m : Fin d → ℤ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ latticeCube d L m) :
    ‖WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ))‖ ≤ (‖x‖ / L + Real.sqrt (d : ℝ)) / 2 ∧
      ‖WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ))‖ ^ p ≤
        (1 / 2 : ℝ) * ((‖x‖ / L) ^ p + (d : ℝ) ^ (p / 2)) := by
  have hbounds := norm_bounds_on_latticeCube hL m hx
  have h1 : 2 * ‖WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ))‖ - Real.sqrt (d : ℝ) ≤ ‖x‖ / L :=
    (le_div_iff₀ hL).mpr hbounds.1
  have hrpow := norm_zVec_rpow_le_on_rectLatticeBox hd hp (L := fun _ : Fin d ↦ L)
    (fun _ ↦ hL) hL (fun _ ↦ le_rfl) m (by simpa [rectLatticeBox_const] using hx)
  have hdiv_pow : L ^ (-p) * ‖x‖ ^ p = (‖x‖ / L) ^ p := by
    rw [Real.div_rpow (norm_nonneg x) hL.le, Real.rpow_neg hL.le, div_eq_mul_inv, mul_comm]
  rw [hdiv_pow] at hrpow
  exact ⟨by linarith, hrpow⟩

end CubeGeometry

section MomentBounds

private lemma tsum_mul_sq_le_tsum_sq_mul_tsum_sq {ι : Type*} {a b : ι → ℝ} {S : ℝ}
    (ha : Summable fun i ↦ a i ^ 2) (hb : Summable fun i ↦ b i ^ 2)
    (hab : HasSum (fun i ↦ a i * b i) S) :
    S ^ 2 ≤ (∑' i, a i ^ 2) * (∑' i, b i ^ 2) := by
  have hbound : ∀ s : Finset ι,
      (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑' i, a i ^ 2) * (∑' i, b i ^ 2) := by
    intro s
    calc
      (∑ i ∈ s, a i * b i) ^ 2
        ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq s a b
      _ ≤ (∑' i, a i ^ 2) * (∑' i, b i ^ 2) :=
        mul_le_mul (ha.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
          (hb.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (tsum_nonneg fun _ ↦ sq_nonneg _)
  have htend : Tendsto (fun s : Finset ι ↦ (∑ i ∈ s, a i * b i) ^ 2) atTop (𝓝 (S ^ 2)) :=
    ((continuous_pow 2).continuousAt.tendsto).comp hab
  exact le_of_tendsto htend (Filter.Eventually.of_forall hbound)

private lemma integrable_mul_prod_cos {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf1 : Integrable f volume) (L : Fin d → ℝ) (k : Fin d → ℕ) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L i) / (2 * L i)))
      volume := by
  let c : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L i) / (2 * L i))
  have hc_cont : Continuous c := by
    dsimp only [c]
    fun_prop
  have hc_bdd : ∀ᵐ x ∂volume, ‖c x‖ ≤ 1 := Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, Finset.abs_prod]
    have hnn : ∀ (s : Finset (Fin d)),
        0 ≤ ∏ i ∈ s, |Real.cos ((k i : ℝ) * Real.pi * (x i + L i) / (2 * L i))| ∧
        (∏ i ∈ s, |Real.cos ((k i : ℝ) * Real.pi * (x i + L i) / (2 * L i))|) ≤ 1 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons i s hi ih =>
        rw [Finset.prod_cons]
        exact ⟨mul_nonneg (abs_nonneg _) ih.1,
          calc
            |Real.cos ((k i : ℝ) * Real.pi * (x i + L i) / (2 * L i))| *
                ∏ j ∈ s, |Real.cos ((k j : ℝ) * Real.pi * (x j + L j) / (2 * L j))|
              ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _) ih.2 ih.1 zero_le_one
            _ = 1 := mul_one 1⟩
    exact (hnn Finset.univ).2
  have hint : Integrable (fun x ↦ c x * f x) volume :=
    hf1.bdd_mul hc_cont.aestronglyMeasurable hc_bdd
  exact hint.congr (Filter.Eventually.of_forall fun x ↦ mul_comm (c x) (f x))

/-- Weighted lattice Cauchy-Schwarz inequality on cubic blocks (`\label{eq:I-k-bound}`):
for $p > d$ and $L > 0$,
$|I_{\mathbf{k}}(L)|^2 \le S_{d,p} \sum_{m \in \mathbb{Z}^d \setminus \{0\}} |m|^p
|\int_{Q_m} f(x) \prod_i \cos(\dots)\,dx|^2$. -/
theorem sq_setIntegral_compl_symmCube_cos_le {d : ℕ} {p : ℝ} (hp : (d : ℝ) < p)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf1 : Integrable f volume) {L : ℝ} (hL : 0 < L)
    (k : Fin d → ℕ)
    (hsumm : Summable fun m : {m : Fin d → ℤ // m ≠ 0} ↦
      ‖WithLp.toLp 2 (fun i : Fin d ↦ (m.1 i : ℝ))‖ ^ p *
        (∫ x in latticeCube d L m.1,
          f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L) / (2 * L))) ^ 2) :
    (∫ x in (symmCube d L)ᶜ,
        f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L) / (2 * L))) ^ 2 ≤
      latticeZetaSum d p *
        ∑' m : {m : Fin d → ℤ // m ≠ 0},
          ‖WithLp.toLp 2 (fun i : Fin d ↦ (m.1 i : ℝ))‖ ^ p *
            (∫ x in latticeCube d L m.1,
              f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L) / (2 * L))) ^ 2 := by
  let v : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) := fun m ↦ WithLp.toLp 2 fun i ↦ (m i : ℝ)
  let Ikm : {m : Fin d → ℤ // m ≠ 0} → ℝ := fun m ↦
    ∫ x in latticeCube d L m.1,
      f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L) / (2 * L))
  have hIk_hasSum : HasSum Ikm
      (∫ x in (symmCube d L)ᶜ,
        f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L) / (2 * L))) :=
    hasSum_setIntegral_latticeCube hL
      (integrable_mul_prod_cos hf1 (fun _ ↦ L) k).integrableOn
  let a : {m : Fin d → ℤ // m ≠ 0} → ℝ := fun m ↦ ‖v m.1‖ ^ (-p / 2)
  let b : {m : Fin d → ℤ // m ≠ 0} → ℝ := fun m ↦ ‖v m.1‖ ^ (p / 2) * Ikm m
  have ha_sq : ∀ m, a m ^ 2 = ‖v m.1‖ ^ (-p) := fun m ↦ by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; ring
  have hb_sq : ∀ m, b m ^ 2 = ‖v m.1‖ ^ p * (Ikm m) ^ 2 := fun m ↦ by
    dsimp only [b]
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 2; ring
  have hab_eq : ∀ m, a m * b m = Ikm m := fun m ↦ by
    dsimp only [a, b]
    rw [← mul_assoc, ← Real.rpow_add (norm_zVec_pos m.2)]
    have h0 : -p / 2 + p / 2 = 0 := by ring
    rw [h0, Real.rpow_zero, one_mul]
  have ha_sum : Summable fun m ↦ a m ^ 2 := by
    simpa only [ha_sq] using summable_latticeZetaSum hp
  have hb_sum : Summable fun m ↦ b m ^ 2 := by
    simpa only [hb_sq] using hsumm
  have hcs := tsum_mul_sq_le_tsum_sq_mul_tsum_sq ha_sum hb_sum (hIk_hasSum.congr_fun hab_eq)
  simp_rw [ha_sq, hb_sq] at hcs
  rwa [← latticeZetaSum_def] at hcs

private lemma setIntegral_sq_le_rpow_mul_setIntegral_moment {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
    (hp : (d : ℝ) < p) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf2 : MemLp f 2 volume) (hmom : Integrable (fun x ↦ ‖x‖ ^ p * f x ^ 2) volume)
    {L : Fin d → ℝ} {Lmin : ℝ} (hLmin_pos : 0 < Lmin)
    (hLmin_le : ∀ i : Fin d, Lmin ≤ L i) :
    ∫ x in (rectSymmBox L)ᶜ, f x ^ 2 ≤
      Lmin ^ (-p) * ∫ x in (rectSymmBox L)ᶜ, ‖x‖ ^ p * f x ^ 2 := by
  have hp_pos : 0 < p := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [← integral_const_mul]
  refine setIntegral_mono_on hf2.integrable_sq.integrableOn
    (hmom.const_mul (Lmin ^ (-p))).integrableOn (measurableSet_rectSymmBox L).compl fun x hx ↦ ?_
  simp only [mem_compl_iff, mem_rectSymmBox_iff, not_forall] at hx
  rcases hx with ⟨i, hi⟩
  have habs_gt : L i < |x i| := by
    by_contra hle
    push Not at hle
    exact hi (abs_le.mp hle)
  have hnorm_ge : Lmin ≤ ‖x‖ := by
    have hcoord : |x i| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    linarith [hLmin_le i]
  have h1_le : 1 ≤ Lmin ^ (-p) * ‖x‖ ^ p := by
    have hpow : Lmin ^ p ≤ ‖x‖ ^ p := Real.rpow_le_rpow hLmin_pos.le hnorm_ge hp_pos.le
    calc
      (1 : ℝ) = Lmin ^ (-p) * Lmin ^ p := by
        rw [Real.rpow_neg hLmin_pos.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hLmin_pos p).ne']
      _ ≤ Lmin ^ (-p) * ‖x‖ ^ p := by gcongr
  calc
    f x ^ 2 = 1 * f x ^ 2 := (one_mul _).symm
    _ ≤ (Lmin ^ (-p) * ‖x‖ ^ p) * f x ^ 2 := by gcongr
    _ = Lmin ^ (-p) * (‖x‖ ^ p * f x ^ 2) := by ring

private lemma summable_and_cosTailEnergyRect_le_aux {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
    (hp : (d : ℝ) < p) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hmom : Integrable (fun x ↦ ‖x‖ ^ p * f x ^ 2) volume)
    {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) :
    SummableCosTailEnergyRect d f L ∧
      cosTailEnergyRect d f L ≤
        cosMomentConst d p * (Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ L) ^ (-p) *
          ∫ x in (rectSymmBox L)ᶜ, ‖x‖ ^ p * f x ^ 2 := by
  have hLmin_pos0 : 0 < Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ L :=
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ hL i
  have hLmin_le0 : ∀ i : Fin d, Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ L ≤ L i :=
    fun i ↦ Finset.inf'_le L (Finset.mem_univ i)
  generalize Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ L = Lmin at hLmin_pos0 hLmin_le0 ⊢
  let v : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) := fun m ↦ WithLp.toLp 2 fun i ↦ (m i : ℝ)
  let P : ℝ := ∏ i : Fin d, L i
  have hP : 0 < P := Finset.prod_pos fun i _ ↦ hL i
  let Ikm : (Fin d → ℕ) → {m : Fin d → ℤ // m ≠ 0} → ℝ := fun k m ↦
    ∫ x in rectLatticeBox L m.1,
      f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L i) / (2 * L i))
  let Ik : (Fin d → ℕ) → ℝ := fun k ↦
    ∫ x in (rectSymmBox L)ᶜ,
      f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L i) / (2 * L i))
  have hsum_mom :
      HasSum
        (fun m : {m : Fin d → ℤ // m ≠ 0} ↦ ∫ x in rectLatticeBox L m.1, ‖x‖ ^ p * f x ^ 2)
        (∫ x in (rectSymmBox L)ᶜ, ‖x‖ ^ p * f x ^ 2) :=
    hasSum_setIntegral_rectLatticeBox hL hmom.integrableOn
  have hsum_sq :
      HasSum
        (fun m : {m : Fin d → ℤ // m ≠ 0} ↦ ∫ x in rectLatticeBox L m.1, f x ^ 2)
        (∫ x in (rectSymmBox L)ᶜ, f x ^ 2) :=
    hasSum_setIntegral_rectLatticeBox hL hf2.integrable_sq.integrableOn
  have hblock_geom : ∀ m : {m : Fin d → ℤ // m ≠ 0},
      ‖v m.1‖ ^ p * (∫ x in rectLatticeBox L m.1, f x ^ 2) ≤
        (1 / 2 : ℝ) * Lmin ^ (-p) * (∫ x in rectLatticeBox L m.1, ‖x‖ ^ p * f x ^ 2) +
          (1 / 2 : ℝ) * (d : ℝ) ^ (p / 2) * (∫ x in rectLatticeBox L m.1, f x ^ 2) := by
    intro m
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hmom.integrableOn.const_mul _) (hf2.integrable_sq.integrableOn.const_mul _)]
    refine setIntegral_mono_on (hf2.integrable_sq.integrableOn.const_mul _)
      ((hmom.integrableOn.const_mul _).add (hf2.integrable_sq.integrableOn.const_mul _))
      (measurableSet_rectLatticeBox L m.1) fun x hx ↦ ?_
    have hpt := norm_zVec_rpow_le_on_rectLatticeBox hd hp hL hLmin_pos0 hLmin_le0 m.1 hx
    calc
      ‖v m.1‖ ^ p * f x ^ 2
        ≤ ((1 / 2 : ℝ) * (Lmin ^ (-p) * ‖x‖ ^ p + (d : ℝ) ^ (p / 2))) * f x ^ 2 := by gcongr
      _ = (1 / 2 : ℝ) * Lmin ^ (-p) * (‖x‖ ^ p * f x ^ 2) +
            (1 / 2 : ℝ) * (d : ℝ) ^ (p / 2) * f x ^ 2 := by ring
  have hsum_rhs :
      HasSum
        (fun m : {m : Fin d → ℤ // m ≠ 0} ↦
          (1 / 2 : ℝ) * Lmin ^ (-p) * (∫ x in rectLatticeBox L m.1, ‖x‖ ^ p * f x ^ 2) +
            (1 / 2 : ℝ) * (d : ℝ) ^ (p / 2) * (∫ x in rectLatticeBox L m.1, f x ^ 2))
        ((1 / 2 : ℝ) * Lmin ^ (-p) * (∫ x in (rectSymmBox L)ᶜ, ‖x‖ ^ p * f x ^ 2) +
          (1 / 2 : ℝ) * (d : ℝ) ^ (p / 2) * (∫ x in (rectSymmBox L)ᶜ, f x ^ 2)) :=
    (hsum_mom.mul_left _).add (hsum_sq.mul_left _)
  have hsumm_wL2 :
      Summable fun m : {m : Fin d → ℤ // m ≠ 0} ↦
        ‖v m.1‖ ^ p * ∫ x in rectLatticeBox L m.1, f x ^ 2 :=
    Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (by positivity) (setIntegral_nonneg (measurableSet_rectLatticeBox L m.1)
        fun _ _ ↦ sq_nonneg _))
      hblock_geom hsum_rhs.summable
  have htsum_wL2_le :
      ∑' m : {m : Fin d → ℤ // m ≠ 0}, ‖v m.1‖ ^ p * ∫ x in rectLatticeBox L m.1, f x ^ 2 ≤
        (1 / 2 : ℝ) * (1 + (d : ℝ) ^ (p / 2)) * Lmin ^ (-p) *
          ∫ x in (rectSymmBox L)ᶜ, ‖x‖ ^ p * f x ^ 2 := by
    have h1 :
        ∑' m : {m : Fin d → ℤ // m ≠ 0}, ‖v m.1‖ ^ p * ∫ x in rectLatticeBox L m.1, f x ^ 2 ≤
          (1 / 2 : ℝ) * Lmin ^ (-p) * (∫ x in (rectSymmBox L)ᶜ, ‖x‖ ^ p * f x ^ 2) +
            (1 / 2 : ℝ) * (d : ℝ) ^ (p / 2) * (∫ x in (rectSymmBox L)ᶜ, f x ^ 2) := by
      rw [← hsum_rhs.tsum_eq]
      exact Summable.tsum_le_tsum hblock_geom hsumm_wL2 hsum_rhs.summable
    have htail := setIntegral_sq_le_rpow_mul_setIntegral_moment hd hp hf2 hmom hLmin_pos0 hLmin_le0
    have hcoeff : 0 ≤ (1 / 2 : ℝ) * (d : ℝ) ^ (p / 2) := by positivity
    calc
      ∑' m : {m : Fin d → ℤ // m ≠ 0}, ‖v m.1‖ ^ p * ∫ x in rectLatticeBox L m.1, f x ^ 2
        ≤ (1 / 2 : ℝ) * Lmin ^ (-p) * (∫ x in (rectSymmBox L)ᶜ, ‖x‖ ^ p * f x ^ 2) +
            (1 / 2 : ℝ) * (d : ℝ) ^ (p / 2) *
              (Lmin ^ (-p) * ∫ x in (rectSymmBox L)ᶜ, ‖x‖ ^ p * f x ^ 2) := by
          linarith [mul_le_mul_of_nonneg_left htail hcoeff]
      _ = (1 / 2 : ℝ) * (1 + (d : ℝ) ^ (p / 2)) * Lmin ^ (-p) *
            ∫ x in (rectSymmBox L)ᶜ, ‖x‖ ^ p * f x ^ 2 := by ring
  let c : {m : Fin d → ℤ // m ≠ 0} × (Fin d → ℕ) → ℝ :=
    fun mk ↦ ‖v mk.1.1‖ ^ p * (P⁻¹ * (Ikm mk.2 mk.1) ^ 2)
  have hc_nn : 0 ≤ c := fun mk ↦
    mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr hP.le) (sq_nonneg _))
  have hrow_parseval : ∀ m : {m : Fin d → ℤ // m ≠ 0},
      Summable (fun k : Fin d → ℕ ↦ c (m, k)) ∧
        (∑' k : Fin d → ℕ, c (m, k)) ≤
          (2 : ℝ) ^ d * (‖v m.1‖ ^ p * ∫ x in rectLatticeBox L m.1, f x ^ 2) := by
    intro m
    obtain ⟨hs, hle⟩ := tsum_cos_rectLatticeBox_sq_le hL m.1 (hf2.restrict _)
    refine ⟨hs.mul_left (‖v m.1‖ ^ p), ?_⟩
    dsimp only [c]
    rw [tsum_mul_left]
    calc
      ‖v m.1‖ ^ p * ∑' k : Fin d → ℕ, P⁻¹ * (Ikm k m) ^ 2
        ≤ ‖v m.1‖ ^ p * ((2 : ℝ) ^ d * ∫ x in rectLatticeBox L m.1, f x ^ 2) := by gcongr
      _ = (2 : ℝ) ^ d * (‖v m.1‖ ^ p * ∫ x in rectLatticeBox L m.1, f x ^ 2) := by ring
  have hsum_rows : Summable fun m : {m : Fin d → ℤ // m ≠ 0} ↦ ∑' k : Fin d → ℕ, c (m, k) :=
    Summable.of_nonneg_of_le
      (fun m ↦ tsum_nonneg fun k ↦ hc_nn (m, k))
      (fun m ↦ (hrow_parseval m).2)
      (hsumm_wL2.mul_left ((2 : ℝ) ^ d))
  have hc_summ : Summable c :=
    (summable_prod_of_nonneg hc_nn).mpr ⟨fun m ↦ (hrow_parseval m).1, hsum_rows⟩
  have hc_swap_summ :
      Summable (fun km : (Fin d → ℕ) × {m : Fin d → ℤ // m ≠ 0} ↦ c (km.2, km.1)) :=
    (Equiv.prodComm _ _).summable_iff.mpr hc_summ
  have hcol_summ : ∀ k : Fin d → ℕ, Summable fun m : {m : Fin d → ℤ // m ≠ 0} ↦ c (m, k) :=
    fun k ↦ ((summable_prod_of_nonneg fun km ↦ hc_nn (km.2, km.1)).mp hc_swap_summ).1 k
  have hsum_cols : Summable fun k : Fin d → ℕ ↦ ∑' m : {m : Fin d → ℤ // m ≠ 0}, c (m, k) :=
    ((summable_prod_of_nonneg fun km ↦ hc_nn (km.2, km.1)).mp hc_swap_summ).2
  have hIk_hasSum : ∀ k : Fin d → ℕ,
      HasSum (fun m : {m : Fin d → ℤ // m ≠ 0} ↦ Ikm k m) (Ik k) := fun k ↦
    hasSum_setIntegral_rectLatticeBox hL (integrable_mul_prod_cos hf1 L k).integrableOn
  have hCS : ∀ k : Fin d → ℕ,
      P⁻¹ * (Ik k) ^ 2 ≤
        latticeZetaSum d p * ∑' m : {m : Fin d → ℤ // m ≠ 0}, c (m, k) := by
    intro k
    let a : {m : Fin d → ℤ // m ≠ 0} → ℝ := fun m ↦ ‖v m.1‖ ^ (-p / 2)
    let b : {m : Fin d → ℤ // m ≠ 0} → ℝ := fun m ↦ ‖v m.1‖ ^ (p / 2) * Ikm k m
    have ha_sq : ∀ m, a m ^ 2 = ‖v m.1‖ ^ (-p) := fun m ↦ by
      dsimp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    have hb_sq : ∀ m, b m ^ 2 = ‖v m.1‖ ^ p * (Ikm k m) ^ 2 := fun m ↦ by
      dsimp only [b]
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 2; ring
    have hab_eq : ∀ m, a m * b m = Ikm k m := fun m ↦ by
      dsimp only [a, b]
      rw [← mul_assoc, ← Real.rpow_add (norm_zVec_pos m.2)]
      have h0 : -p / 2 + p / 2 = 0 := by ring
      rw [h0, Real.rpow_zero, one_mul]
    have ha_sum : Summable fun m ↦ a m ^ 2 := by
      simpa only [ha_sq] using summable_latticeZetaSum hp
    have hb_sum : Summable fun m ↦ b m ^ 2 := by
      refine ((hcol_summ k).mul_left P).congr fun m ↦ ?_
      dsimp only [c]; rw [hb_sq]; field_simp [hP.ne']
    have hcs0 := tsum_mul_sq_le_tsum_sq_mul_tsum_sq ha_sum hb_sum
      ((hIk_hasSum k).congr_fun hab_eq)
    simp_rw [ha_sq, hb_sq] at hcs0
    calc
      P⁻¹ * (Ik k) ^ 2
        ≤ P⁻¹ * (latticeZetaSum d p *
            ∑' m : {m : Fin d → ℤ // m ≠ 0}, ‖v m.1‖ ^ p * (Ikm k m) ^ 2) := by
          rw [latticeZetaSum_def]
          exact mul_le_mul_of_nonneg_left hcs0 (inv_nonneg.mpr hP.le)
      _ = latticeZetaSum d p *
            (P⁻¹ * ∑' m : {m : Fin d → ℤ // m ≠ 0}, ‖v m.1‖ ^ p * (Ikm k m) ^ 2) := by ring
      _ = latticeZetaSum d p * ∑' m : {m : Fin d → ℤ // m ≠ 0}, c (m, k) := by
          rw [← tsum_mul_left]
          congr 1
          exact tsum_congr fun m ↦ by dsimp only [c]; ring
  have hsumm_Ik : Summable fun k : Fin d → ℕ ↦ P⁻¹ * (Ik k) ^ 2 :=
    Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (inv_nonneg.mpr hP.le) (sq_nonneg _))
      hCS (hsum_cols.mul_left (latticeZetaSum d p))
  have hS_nn : 0 ≤ latticeZetaSum d p := (latticeZetaSum_pos hd hp).le
  have hcomm :
      (∑' k : Fin d → ℕ, ∑' m : {m : Fin d → ℤ // m ≠ 0}, c (m, k)) =
        ∑' m : {m : Fin d → ℤ // m ≠ 0}, ∑' k : Fin d → ℕ, c (m, k) :=
    Summable.tsum_comm (f := fun m k ↦ c (m, k)) hc_summ
  have h2pow : (2 : ℝ) ^ d * (1 / 2 : ℝ) = (2 : ℝ) ^ (d - 1) := by
    have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
    conv_lhs => rw [hd_eq, pow_succ]
    ring
  refine ⟨summableCosTailEnergyRect_iff.mpr hsumm_Ik, ?_⟩
  rw [cosTailEnergyRect_def]
  calc
    ∑' k : Fin d → ℕ, P⁻¹ * (Ik k) ^ 2
      ≤ ∑' k : Fin d → ℕ, latticeZetaSum d p * ∑' m : {m : Fin d → ℤ // m ≠ 0}, c (m, k) :=
        Summable.tsum_le_tsum hCS hsumm_Ik (hsum_cols.mul_left _)
    _ = latticeZetaSum d p * ∑' k : Fin d → ℕ, ∑' m : {m : Fin d → ℤ // m ≠ 0}, c (m, k) :=
        tsum_mul_left
    _ = latticeZetaSum d p * ∑' m : {m : Fin d → ℤ // m ≠ 0}, ∑' k : Fin d → ℕ, c (m, k) := by
        rw [hcomm]
    _ ≤ latticeZetaSum d p *
          ∑' m : {m : Fin d → ℤ // m ≠ 0},
            (2 : ℝ) ^ d * (‖v m.1‖ ^ p * ∫ x in rectLatticeBox L m.1, f x ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Summable.tsum_le_tsum (fun m ↦ (hrow_parseval m).2) hsum_rows
            (hsumm_wL2.mul_left ((2 : ℝ) ^ d))) hS_nn
    _ = latticeZetaSum d p * ((2 : ℝ) ^ d *
          ∑' m : {m : Fin d → ℤ // m ≠ 0}, ‖v m.1‖ ^ p * ∫ x in rectLatticeBox L m.1, f x ^ 2) := by
        rw [tsum_mul_left]
    _ ≤ latticeZetaSum d p * ((2 : ℝ) ^ d *
          ((1 / 2 : ℝ) * (1 + (d : ℝ) ^ (p / 2)) * Lmin ^ (-p) *
            ∫ x in (rectSymmBox L)ᶜ, ‖x‖ ^ p * f x ^ 2)) := by
        gcongr
    _ = cosMomentConst d p * Lmin ^ (-p) * ∫ x in (rectSymmBox L)ᶜ, ‖x‖ ^ p * f x ^ 2 := by
        rw [cosMomentConst_def, ← h2pow]
        ring

/-- Modewise summability of the rectangular tail cosine energy series $B_d(L_1, \dots, L_d)$ when
all $L_i > 0$ and $\int_{\mathbb{R}^d} |x|^p |f(x)|^2\,dx < \infty$ ($p > d \ge 1$). -/
theorem summableCosTailEnergyRect_of_moment {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : (d : ℝ) < p)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hmom : Integrable (fun x ↦ ‖x‖ ^ p * f x ^ 2) volume)
    {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) :
    SummableCosTailEnergyRect d f L :=
  (summable_and_cosTailEnergyRect_le_aux hd hp hf1 hf2 hmom hL).1

/-- Weighted moment bound for rectangular truncation domains $\prod_{i=1}^d [-L_i, L_i]$ with
explicit constant $C_{d,p} (\min_i L_i)^{-p}$. -/
theorem cosTailEnergyRect_le_of_moment {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : (d : ℝ) < p)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hmom : Integrable (fun x ↦ ‖x‖ ^ p * f x ^ 2) volume)
    {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) :
    cosTailEnergyRect d f L ≤
      cosMomentConst d p * (Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ L) ^ (-p) *
        ∫ x in (rectSymmBox L)ᶜ, ‖x‖ ^ p * f x ^ 2 :=
  (summable_and_cosTailEnergyRect_le_aux hd hp hf1 hf2 hmom hL).2

/-- Modewise summability of the cubic tail cosine energy series $B_d(L)$ for $L > 0$ under the
weighted moment condition ($p > d \ge 1$). -/
theorem summableCosTailEnergy_of_moment {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : (d : ℝ) < p)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hmom : Integrable (fun x ↦ ‖x‖ ^ p * f x ^ 2) volume) {L : ℝ} (hL : 0 < L) :
    SummableCosTailEnergy d f L := by
  rw [← summableCosTailEnergyRect_const]
  exact summableCosTailEnergyRect_of_moment hd hp hf1 hf2 hmom fun _ ↦ hL

/-- Weighted $d$-dimensional COS bound on symmetric cubes $[-L, L]^d$ (`\label{prop:moment-d}`):
$B_d(L) \le C_{d,p} L^{-p} \int_{\mathbb{R}^d \setminus [-L, L]^d} |x|^p |f(x)|^2\,dx$. -/
theorem cosTailEnergy_le_of_moment {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : (d : ℝ) < p)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hmom : Integrable (fun x ↦ ‖x‖ ^ p * f x ^ 2) volume) {L : ℝ} (hL : 0 < L) :
    cosTailEnergy d f L ≤
      cosMomentConst d p * L ^ (-p) * ∫ x in (symmCube d L)ᶜ, ‖x‖ ^ p * f x ^ 2 := by
  have h := cosTailEnergyRect_le_of_moment hd hp hf1 hf2 hmom (L := fun _ : Fin d ↦ L)
    (fun _ ↦ hL)
  have hmin : Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun _ : Fin d ↦ L) = L :=
    Finset.inf'_const _ L
  simpa only [hmin, cosTailEnergyRect_const, rectSymmBox_const] using h

/-- Asymptotic $O(L^{-p})$ decay rate for the $d$-dimensional tail cosine energy $B_d(L)$. -/
theorem cosTailEnergy_isBigO_of_moment {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : (d : ℝ) < p)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hmom : Integrable (fun x ↦ ‖x‖ ^ p * f x ^ 2) volume) :
    cosTailEnergy d f =O[atTop] fun L : ℝ ↦ L ^ (-p) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨cosMomentConst d p * ∫ x, ‖x‖ ^ p * f x ^ 2, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have hle := cosTailEnergy_le_of_moment hd hp hf1 hf2 hmom hL
  have hint_le : ∫ x in (symmCube d L)ᶜ, ‖x‖ ^ p * f x ^ 2 ≤ ∫ x, ‖x‖ ^ p * f x ^ 2 :=
    setIntegral_le_integral hmom (Filter.Eventually.of_forall fun _ ↦ by positivity)
  have hC : 0 ≤ cosMomentConst d p := (cosMomentConst_pos hd hp).le
  have hLp : 0 < L ^ (-p) := Real.rpow_pos_of_pos hL (-p)
  rw [Real.norm_of_nonneg (cosTailEnergy_nonneg d f hL.le), Real.norm_of_nonneg hLp.le]
  calc
    cosTailEnergy d f L
      ≤ cosMomentConst d p * L ^ (-p) * ∫ x in (symmCube d L)ᶜ, ‖x‖ ^ p * f x ^ 2 := hle
    _ ≤ cosMomentConst d p * L ^ (-p) * ∫ x, ‖x‖ ^ p * f x ^ 2 := by gcongr
    _ = (cosMomentConst d p * ∫ x, ‖x‖ ^ p * f x ^ 2) * L ^ (-p) := by ring

/-- Weighted moment sufficiency for $d$-dimensional COS-admissibility (`\label{prop:moment-d}`): if
$f \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$ and $\int |x|^p |f(x)|^2\,dx < \infty$ for some
$p > d \ge 1$, then $f$ is $d$-dimensional COS-admissible. -/
theorem isCosAdmissible_of_moment {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : (d : ℝ) < p)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hmom : Integrable (fun x ↦ ‖x‖ ^ p * f x ^ 2) volume) :
    IsCosAdmissible d f := by
  rw [isCosAdmissible_iff]
  refine ⟨hf1, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact summableCosTailEnergy_of_moment hd hp hf1 hf2 hmom hL
  · have hp_pos : 0 < p := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hbigO := cosTailEnergy_isBigO_of_moment hd hp hf1 hf2 hmom
    exact hbigO.trans_tendsto (tendsto_rpow_neg_atTop hp_pos)

/-- Equivalence between $\min_i L_i \to \infty$ and coordinatewise divergence $L_i \to \infty$ for
all $i \in \{1, \dots, d\}$ ($d \ge 1$). -/
theorem tendsto_inf'_atTop_iff {d : ℕ} (hd : 1 ≤ d) {ι : Type*} {l : Filter ι}
    {L : ι → Fin d → ℝ} :
    Tendsto (fun α ↦ Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (L α)) l atTop ↔
      ∀ i : Fin d, Tendsto (fun α ↦ L α i) l atTop := by
  constructor
  · intro hmin i
    exact Filter.tendsto_atTop_mono
      (fun α ↦ Finset.inf'_le (L α) (Finset.mem_univ i)) hmin
  · intro hL
    rw [Filter.tendsto_atTop]
    intro M
    have hall : ∀ᶠ α in l, ∀ i : Fin d, M ≤ L α i :=
      Filter.eventually_all.mpr fun i ↦ (hL i).eventually (eventually_ge_atTop M)
    filter_upwards [hall] with α hα
    exact (Finset.le_inf'_iff _ _).mpr fun i _ ↦ hα i

/-- Asymptotic $O((\min_i L_i)^{-p})$ decay rate for rectangular truncation domains
$\prod_{i=1}^d [-L_i, L_i]$ as $\min_i L_i \to \infty$. -/
theorem cosTailEnergyRect_isBigO_of_moment {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : (d : ℝ) < p)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hmom : Integrable (fun x ↦ ‖x‖ ^ p * f x ^ 2) volume)
    {ι : Type*} {l : Filter ι} {L : ι → Fin d → ℝ}
    (hL : Tendsto (fun α ↦ Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (L α)) l atTop) :
    (fun α ↦ cosTailEnergyRect d f (L α)) =O[l]
      fun α ↦ (Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (L α)) ^ (-p) := by
  have hcoord := (tendsto_inf'_atTop_iff hd).mp hL
  rw [Asymptotics.isBigO_iff]
  refine ⟨cosMomentConst d p * ∫ x, ‖x‖ ^ p * f x ^ 2, ?_⟩
  have hpos : ∀ᶠ α in l, ∀ i : Fin d, 0 < L α i :=
    Filter.eventually_all.mpr fun i ↦ (hcoord i).eventually (eventually_gt_atTop (0 : ℝ))
  filter_upwards [hpos] with α hα
  let Lmin : ℝ := Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (L α)
  have hLmin_pos : 0 < Lmin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hα i
  have hle := cosTailEnergyRect_le_of_moment hd hp hf1 hf2 hmom hα
  have hint_le : ∫ x in (rectSymmBox (L α))ᶜ, ‖x‖ ^ p * f x ^ 2 ≤ ∫ x, ‖x‖ ^ p * f x ^ 2 :=
    setIntegral_le_integral hmom (Filter.Eventually.of_forall fun _ ↦ by positivity)
  have hC : 0 ≤ cosMomentConst d p := (cosMomentConst_pos hd hp).le
  have hLp : 0 < Lmin ^ (-p) := Real.rpow_pos_of_pos hLmin_pos (-p)
  rw [Real.norm_of_nonneg (cosTailEnergyRect_nonneg d f fun i ↦ (hα i).le),
    Real.norm_of_nonneg hLp.le]
  calc
    cosTailEnergyRect d f (L α)
      ≤ cosMomentConst d p * Lmin ^ (-p) * ∫ x in (rectSymmBox (L α))ᶜ, ‖x‖ ^ p * f x ^ 2 := hle
    _ ≤ cosMomentConst d p * Lmin ^ (-p) * ∫ x, ‖x‖ ^ p * f x ^ 2 := by gcongr
    _ = (cosMomentConst d p * ∫ x, ‖x‖ ^ p * f x ^ 2) * Lmin ^ (-p) := by ring

/-- Eventual modewise summability and convergence of the rectangular tail cosine energy
$B_d(L_1, \dots, L_d) \to 0$ whenever $\min_i L_i \to \infty$ along a filter. -/
theorem tendsto_cosTailEnergyRect_of_moment {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : (d : ℝ) < p)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hmom : Integrable (fun x ↦ ‖x‖ ^ p * f x ^ 2) volume)
    {ι : Type*} {l : Filter ι} {L : ι → Fin d → ℝ}
    (hL : Tendsto (fun α ↦ Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (L α)) l atTop) :
    (∀ᶠ α in l, SummableCosTailEnergyRect d f (L α)) ∧
      Tendsto (fun α ↦ cosTailEnergyRect d f (L α)) l (𝓝 0) := by
  have hcoord := (tendsto_inf'_atTop_iff hd).mp hL
  have hpos : ∀ᶠ α in l, ∀ i : Fin d, 0 < L α i :=
    Filter.eventually_all.mpr fun i ↦ (hcoord i).eventually (eventually_gt_atTop (0 : ℝ))
  refine ⟨hpos.mono fun α hα ↦ summableCosTailEnergyRect_of_moment hd hp hf1 hf2 hmom hα, ?_⟩
  have hp_pos : 0 < p := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hbigO := cosTailEnergyRect_isBigO_of_moment hd hp hf1 hf2 hmom hL
  exact hbigO.trans_tendsto ((tendsto_rpow_neg_atTop hp_pos).comp hL)

end MomentBounds

end Papers.arxiv_2512_02745
