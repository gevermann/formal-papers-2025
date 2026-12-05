module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Ground state energies of
   multipartite $p$-spin models -- partially lifted RDT view", arXiv:2509.05916,
   https://arxiv.org/abs/2509.05916. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05916.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Papers.arxiv_2509_05916.SeparableSlepian
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Main Multipartite and Single-Partite Comparison Bounds

Formalization of the main non-asymptotic and thermodynamic-limit comparison theorems of Stojnic
(`arXiv:2509.05916`), Sections 2 and 4.3:

1. `Theorem 1`, `Remark 1`, and `Remark 2`: non-asymptotic Slepian upper bounds `xi ≤ xiU` for
all `1 ≤ p` and
   lower bounds `xiL ≤ xi` for even `p ≥ 2`, together with the unequal-dimension extension
   `flexXiL ≤ flexXi ≤ flexXiU` for `n : Fin p → ℕ`.
2. `Corollary 1`: product-law factorization `(eq:cor1eq1)` of `xiU`,
   small-temperature limit `(eq:cor1eq2)` of `xiL` to `xiL0`, finite-$n$ and asymptotic
   sandwiching `(eq:cor1eq4)`, and identical-set specialization `(eq:cor1eq5)`–`(eq:cor1eq6)`.
3. `Corollary 2`: single-partite comparison `xiL0SingleC3 ≤ xiU0` valid
   for all `1 ≤ p` and `0 < c3`, plus the rescaled log-MGF bound used in the spherical and Ising
   LDP sections.
4. `Corollary 3`: multipartite-to-single-partite ground state energy
   identity `GSE(pMP(S̄)) = √p * GSE(pSP(S))` whenever the single-partite ground state energy
   matches the second-partial-lifting upper bound.

## Main declarations

* `Papers.arxiv_2509_05916.flexXi_le_flexXiU`,
  `Papers.arxiv_2509_05916.flexXiL_le_flexXi`,
  `Papers.arxiv_2509_05916.remark2_flex_bounds`: unequal-dimension comparison (`Remark 2`).
* `Papers.arxiv_2509_05916.xi_le_xiU`, `Papers.arxiv_2509_05916.xiL_le_xi`,
  `Papers.arxiv_2509_05916.theorem_1`: `Theorem 1` and `Remark 1`.
* `Papers.arxiv_2509_05916.xiU_eq_sum_log`,
  `Papers.arxiv_2509_05916.tendsto_xiL_nhdsGT_zero`,
  `Papers.arxiv_2509_05916.xiL0_le_expectation_varphi_le_xiU`,
  `Papers.arxiv_2509_05916.corollary_1_asymptotic`,
  `Papers.arxiv_2509_05916.xiU_const_eq_xiU0`,
  `Papers.arxiv_2509_05916.xiL0_const_eq_xiL0Single`,
  `Papers.arxiv_2509_05916.xiL0Single_eq_sqrt_mul_expectation_zeta`,
  `Papers.arxiv_2509_05916.xiL0Single_le_expectation_varphi_le_xiU0`,
  `Papers.arxiv_2509_05916.corollary_1_identical_asymptotic`: `Corollary 1`.
* `Papers.arxiv_2509_05916.xiL0SingleC3_eq_sup`,
  `Papers.arxiv_2509_05916.xiL0SingleC3_le_xiU0`,
  `Papers.arxiv_2509_05916.log_integral_exp_n_zeta_le`: `Corollary 2`.
* `Papers.arxiv_2509_05916.corollary_3_multipartite_gse`: `Corollary 3`.

## Source correspondence

* `multpartsph.tex`:
  - `Theorem 1` (`\label{thm:thm1}`, `(eq:thm1eq1)`–`(eq:thm1eq2)`, L952–1127) and `Remark 1`
    (`\label{rem:rem1}`, L1129–1132): `xi_le_xiU`, `xiL_le_xi`, `theorem_1`.
  - `Remark 2` (`\label{rem:rem2}`, L1134–1137): `flexXi_le_flexXiU`, `flexXiL_le_flexXi`,
    `remark2_flex_bounds`.
  - `Corollary 1` (`\label{cor:cor1}`, `(eq:cor1eq1)`–`(eq:cor1eq6)`, L1142–1205):
    `xiU_eq_sum_log`, `tendsto_xiL_nhdsGT_zero`, `xiL0_le_expectation_varphi_le_xiU`,
    `corollary_1_asymptotic`, `xiU_const_eq_xiU0`, `xiL0_const_eq_xiL0Single`,
    `xiL0Single_le_expectation_varphi_le_xiU0`, `corollary_1_identical_asymptotic`.
  - `Corollary 2` (`\label{cor:cor2}`, `(eq:cor2eq1)`–`(eq:cor2eq2)`, L1245–1312):
    `xiL0SingleC3_eq_sup`, `xiL0SingleC3_le_xiU0`, `log_integral_exp_n_zeta_le`.
  - `Corollary 3` (`\label{cor:cor3}`, `(eq:cor3eq1)`–`(eq:cor3eq2)`, L1942–1960):
    `corollary_3_multipartite_gse`.

## Formalization Notes

* `multpartsph.tex:954` writes `A^{(j)} ∈ ℝ^{n × n}` in the prose of `Theorem 1`, whereas the
  formula `(eq:thm1eq1)` (`multpartsph.tex:961`) uses `p`-tensors `A^{(j)} ∈ ℝ^{n × ⋯ × n}`.
* `multpartsph.tex:1953` (`eq:cor3eq2`) prints `GSE(pSP(\bcS)) = \sqrt{p} GSE(pSP(\cS))` with
  `pSP(\bcS)` instead of `pMP(\bcS)`; `corollary_3_multipartite_gse` formalizes the intended
  multipartite identity `GSE(pMP(\bcS)) = √p GSE(pSP(\cS))`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TopologicalSpace
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2509_05916

/-! ### Algebraic Inequalities and Spherical Bounds -/

private lemma one_sub_prod_le_sum_one_sub :
    ∀ (m : ℕ) (a : Fin m → ℝ), (∀ j : Fin m, |a j| ≤ 1) →
      |∏ j : Fin m, a j| ≤ 1 ∧ 1 - ∏ j : Fin m, a j ≤ ∑ j : Fin m, (1 - a j)
  | 0, _, _ => by simp
  | m + 1, a, ha => by
    have ih := one_sub_prod_le_sum_one_sub m (fun j : Fin m ↦ a j.succ) fun j ↦ ha j.succ
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    refine ⟨?_, ?_⟩
    · rw [abs_mul]
      nlinarith [abs_nonneg (a 0), abs_nonneg (∏ j : Fin m, a j.succ), ha 0, ih.1]
    · have hu : 0 ≤ 1 - a 0 := sub_nonneg.mpr (abs_le.mp (ha 0)).2
      have hP : 0 ≤ 1 - ∏ j : Fin m, a j.succ := sub_nonneg.mpr (abs_le.mp ih.1).2
      have hmul : 0 ≤ (1 - a 0) * (1 - ∏ j : Fin m, a j.succ) := mul_nonneg hu hP
      linarith [ih.2]

private lemma prod_add_sub_one_ge_sum {p : ℕ} (a : Fin p → ℝ) (ha : ∀ j : Fin p, |a j| ≤ 1) :
    ∑ j : Fin p, a j ≤ (∏ j : Fin p, a j) + ((p : ℝ) - 1) := by
  have h := (one_sub_prod_le_sum_one_sub p a ha).2
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at h
  linarith

private lemma p_mul_prod_le_sum_pow {p : ℕ} (hp : 1 ≤ p) (hp_even : Even p) (a : Fin p → ℝ) :
    (p : ℝ) * ∏ j : Fin p, a j ≤ ∑ j : Fin p, a j ^ p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  obtain ⟨k, hk⟩ := hp_even
  have hpow_abs (j : Fin p) : a j ^ p = |a j| ^ p := by
    rw [hk, ← two_mul, pow_mul, ← sq_abs, ← pow_mul, two_mul]
  have hrpow (j : Fin p) : |a j| = (a j ^ p) ^ ((p : ℝ)⁻¹) := by
    rw [hpow_abs j, ← Real.rpow_natCast (|a j|) p, ← Real.rpow_mul (abs_nonneg _),
      mul_inv_cancel₀ hp_ne, Real.rpow_one]
  have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin p ↦ (p : ℝ)⁻¹)
    (fun j : Fin p ↦ a j ^ p) (fun _ _ ↦ inv_nonneg.mpr hp_pos.le)
    (by simp [Finset.sum_const, hp_ne]) (fun j _ ↦ by rw [hpow_abs j]; positivity)
  have hprod : ∏ j : Fin p, a j ≤ ∏ j : Fin p, |a j| := by
    refine le_trans (le_abs_self _) ?_
    rw [Finset.abs_prod]
  have hprod2 : (∏ j : Fin p, |a j|) ≤ (p : ℝ)⁻¹ * ∑ j : Fin p, a j ^ p := by
    calc
      ∏ j : Fin p, |a j| = ∏ j : Fin p, (a j ^ p) ^ ((p : ℝ)⁻¹) :=
        Finset.prod_congr rfl fun j _ ↦ hrpow j
      _ ≤ ∑ j : Fin p, (p : ℝ)⁻¹ * a j ^ p := ham
      _ = (p : ℝ)⁻¹ * ∑ j : Fin p, a j ^ p := by rw [← Finset.mul_sum]
  calc
    (p : ℝ) * ∏ j : Fin p, a j ≤ (p : ℝ) * ((p : ℝ)⁻¹ * ∑ j : Fin p, a j ^ p) :=
      mul_le_mul_of_nonneg_left (hprod.trans hprod2) hp_pos.le
    _ = ∑ j : Fin p, a j ^ p := by field_simp [hp_ne]

private lemma unitSphere_coord_abs_le_one {m : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ unitSphere m) (i : Fin m) : |x i| ≤ 1 := by
  have hsum := mem_unitSphere_iff_sum_sq.mp hx
  have hsq : x i ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k)) (Finset.mem_univ i)
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x i + 1)], by nlinarith [sq_nonneg (x i - 1)]⟩

private lemma abs_inner_unitSphere_le_one {m : ℕ} {x y : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ unitSphere m) (hy : y ∈ unitSphere m) :
    |∑ i : Fin m, x i * y i| ≤ 1 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ x i) (fun i ↦ y i)
  rw [mem_unitSphere_iff_sum_sq.mp hx, mem_unitSphere_iff_sum_sq.mp hy, mul_one] at hcs
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg ((∑ i : Fin m, x i * y i) + 1)],
    by nlinarith [sq_nonneg ((∑ i : Fin m, x i * y i) - 1)]⟩

private lemma continuous_euclid_coord {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))} (i : Fin m) :
    Continuous fun x : ↥S ↦ (x : EuclideanSpace ℝ (Fin m)) i :=
  (EuclideanSpace.proj i).continuous.comp continuous_subtype_val

private lemma iSup_pi_sum_eq_sum_iSup {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ j, Nonempty (α j)] (f : (j : ι) → α j → ℝ)
    (hf : ∀ j : ι, BddAbove (Set.range (f j))) :
    (⨆ x : (j : ι) → α j, ∑ j : ι, f j (x j)) = ∑ j : ι, ⨆ y : α j, f j y := by
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun x ↦ Finset.sum_le_sum fun j _ ↦ le_ciSup (hf j) (x j)
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hc : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
    have hch : ∀ j : ι, ∃ y : α j,
        (⨆ z : α j, f j z) - ε / ((Fintype.card ι : ℝ) + 1) < f j y :=
      fun j ↦ exists_lt_of_lt_ciSup (by linarith [div_pos hε hc])
    choose y hy using hch
    have hbdd : BddAbove (Set.range fun x : (j : ι) → α j ↦ ∑ j : ι, f j (x j)) := by
      refine ⟨∑ j : ι, ⨆ z : α j, f j z, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact Finset.sum_le_sum fun j _ ↦ le_ciSup (hf j) (x j)
    have hsum_lt : (∑ j : ι, ⨆ z : α j, f j z) - ε < ∑ j : ι, f j (y j) := by
      calc
        (∑ j : ι, ⨆ z : α j, f j z) - ε <
            ∑ j : ι, ((⨆ z : α j, f j z) - ε / ((Fintype.card ι : ℝ) + 1)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hmul : (Fintype.card ι : ℝ) * (ε / ((Fintype.card ι : ℝ) + 1)) < ε := by
            rw [mul_div_assoc', div_lt_iff₀ hc]
            nlinarith
          linarith
        _ ≤ ∑ j : ι, f j (y j) := Finset.sum_le_sum fun j _ ↦ (hy j).le
    have hle_sup : ∑ j : ι, f j (y j) ≤ ⨆ x : (j : ι) → α j, ∑ j : ι, f j (x j) :=
      le_ciSup hbdd y
    linarith

/-! ### Theorem 1, Remark 1, and Remark 2 (Unequal Dimensions) -/

/-- Unequal-dimension Slepian upper bound (`Remark 2`, `Theorem 1`, `Remark 1`): for all `1 ≤ p`,
nonempty `S j ⊆ unitSphere (n j)`, and `0 < c3`, `flexXi p n S c3 ≤ flexXiU p n S c3`. -/
theorem flexXi_le_flexXiU {p : ℕ} (hp : 1 ≤ p) {n : Fin p → ℕ}
    {S : (j : Fin p) → Set (EuclideanSpace ℝ (Fin (n j)))}
    (hS_ne : ∀ j, (S j).Nonempty) (hS_sub : ∀ j, S j ⊆ unitSphere (n j))
    {c3 : ℝ} (hc3 : 0 < c3) :
    flexXi p n S c3 ≤ flexXiU p n S c3 := by
  let T := (j : Fin p) → ↥(S j)
  have : Nonempty T := ⟨fun j ↦ ⟨(hS_ne j).some, (hS_ne j).some_mem⟩⟩
  let ι₁ := Option ((j : Fin p) → Fin (n j))
  let ι₂ := (j : Fin p) × Fin (n j)
  let s := Real.sqrt ((p : ℝ) - 1)
  let A : T → ι₁ → ℝ := fun x a ↦ match a with
    | none => s
    | some idx => ∏ j : Fin p, (x j : EuclideanSpace ℝ (Fin (n j))) (idx j)
  let B : T → ι₂ → ℝ := fun x b ↦ (x b.1 : EuclideanSpace ℝ (Fin (n b.1))) b.2
  have hA_cont (a : ι₁) : Continuous fun x : T ↦ A x a := by
    cases a with
    | none => exact continuous_const
    | some idx =>
      exact continuous_finsetProd Finset.univ fun j _ ↦
        (continuous_euclid_coord (idx j)).comp (continuous_apply j)
  have hB_cont (b : ι₂) : Continuous fun x : T ↦ B x b :=
    (continuous_euclid_coord b.2).comp (continuous_apply b.1)
  let M := max 1 s
  have hM_A (x : T) (a : ι₁) : |A x a| ≤ M := by
    cases a with
    | none =>
      dsimp only [A]
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact le_max_right 1 s
    | some idx =>
      have hp1 : |∏ j : Fin p, (x j : EuclideanSpace ℝ (Fin (n j))) (idx j)| ≤ 1 := by
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
          unitSphere_coord_abs_le_one (hS_sub j (x j).2) (idx j)
      exact hp1.trans (le_max_left 1 s)
  have hM_B (x : T) (b : ι₂) : |B x b| ≤ M :=
    (unitSphere_coord_abs_le_one (hS_sub b.1 (x b.1).2) b.2).trans (le_max_left 1 s)
  have hdot (x y : T) :
      ∑ a : ι₁, A x a * A y a =
        (∏ j : Fin p, ∑ i : Fin (n j),
          (x j : EuclideanSpace ℝ (Fin (n j))) i * (y j : EuclideanSpace ℝ (Fin (n j))) i) +
          ((p : ℝ) - 1) ∧
      ∑ b : ι₂, B x b * B y b =
        ∑ j : Fin p, ∑ i : Fin (n j),
          (x j : EuclideanSpace ℝ (Fin (n j))) i * (y j : EuclideanSpace ℝ (Fin (n j))) i := by
    refine ⟨?_, ?_⟩
    · rw [Fintype.sum_option, add_comm]
      congr 1
      · simp_rw [A, ← Finset.prod_mul_distrib]
        exact (Fintype.prod_sum fun j i ↦
          (x j : EuclideanSpace ℝ (Fin (n j))) i * (y j : EuclideanSpace ℝ (Fin (n j))) i).symm
      · simp only [A, s]
        exact Real.mul_self_sqrt (sub_nonneg.mpr (by exact_mod_cast hp))
    · rw [Fintype.sum_sigma]
  have hdiag (x : T) : ∑ b : ι₂, (B x b) ^ 2 = ∑ a : ι₁, (A x a) ^ 2 := by
    simp_rw [sq]
    have hxy := hdot x x
    have h1 (j : Fin p) : ∑ i : Fin (n j),
        (x j : EuclideanSpace ℝ (Fin (n j))) i * (x j : EuclideanSpace ℝ (Fin (n j))) i = 1 := by
      simp_rw [← sq]
      exact mem_unitSphere_iff_sum_sq.mp (hS_sub j (x j).2)
    rw [hxy.1, hxy.2]
    simp only [h1, Finset.prod_const_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    ring
  have hoff (x y : T) (_ : x ≠ y) : ∑ b : ι₂, B x b * B y b ≤ ∑ a : ι₁, A x a * A y a := by
    have hxy := hdot x y
    rw [hxy.1, hxy.2]
    exact prod_add_sub_one_ge_sum
      (fun j ↦ ∑ i : Fin (n j),
        (x j : EuclideanSpace ℝ (Fin (n j))) i * (y j : EuclideanSpace ℝ (Fin (n j))) i)
      (fun j ↦ abs_inner_unitSphere_le_one (hS_sub j (x j).2) (hS_sub j (y j).2))
  have hslep := slepian_integral_exp_mul_iSup_linear_pi B A hB_cont hA_cont hM_B hM_A
    hdiag hoff hc3.le
  let A_lin : T → ((j : Fin p) → Fin (n j)) → ℝ := fun x idx ↦ A x (some idx)
  have hA_lin_bdd (z : ((j : Fin p) → Fin (n j)) → ℝ) :
      BddAbove (Set.range fun x : T ↦ ∑ idx, A_lin x idx * z idx) :=
    bddAbove_range_linear_pi A_lin (fun x idx ↦ hM_A x (some idx)) z
  have hlhs_eq :
      (∫ z : ι₁ → ℝ, Real.exp (c3 * ⨆ x : T, ∑ a : ι₁, A x a * z a) ∂stdGaussianOn ι₁) =
        (∫ idx_g : ((j : Fin p) → Fin (n j)) → ℝ,
          Real.exp (c3 * flexVarphi S idx_g) ∂stdGaussianOn ((j : Fin p) → Fin (n j))) *
          Real.exp ((c3 * s) ^ 2 / 2) := by
    have hrew : (fun z : ι₁ → ℝ ↦ Real.exp (c3 * ⨆ x : T, ∑ a : ι₁, A x a * z a)) =
        fun z : ι₁ → ℝ ↦ Real.exp (c3 * (flexVarphi S (fun idx ↦ z (some idx)) + s * z none)) := by
      ext z
      congr 2
      have hsplit (x : T) :
          (∑ a : ι₁, A x a * z a) =
            flexSpinForm (fun idx ↦ z (some idx)) (fun j ↦ (x j : EuclideanSpace ℝ (Fin (n j)))) +
              s * z none := by
        rw [Fintype.sum_option, add_comm]
        congr 1
        rw [flexSpinForm_def]
        refine Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _
      simp_rw [hsplit]
      rw [iSup_add_const _ _ (s * z none)]
      · rw [flexVarphi_def]
      · simpa only [flexSpinForm_def, mul_comm] using hA_lin_bdd (fun idx ↦ z (some idx))
    rw [hrew]
    exact integral_stdGaussianOn_option_exp_mul_add (flexVarphi S) c3 s
  have hrhs_eq :
      (∫ h : ι₂ → ℝ, Real.exp (c3 * ⨆ x : T, ∑ b : ι₂, B x b * h b) ∂stdGaussianOn ι₂) =
        ∫ h : ι₂ → ℝ, Real.exp (c3 * ⨆ x : T, ∑ j : Fin p, ∑ i : Fin (n j),
          h ⟨j, i⟩ * (x j : EuclideanSpace ℝ (Fin (n j))) i) ∂stdGaussianOn ι₂ := by
    have hsup (h : ι₂ → ℝ) :
        (⨆ x : T, ∑ b : ι₂, B x b * h b) =
          ⨆ x : T, ∑ j : Fin p, ∑ i : Fin (n j),
            h ⟨j, i⟩ * (x j : EuclideanSpace ℝ (Fin (n j))) i := by
      congr 1; ext x
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [B]; ring
    simp_rw [hsup]
  rw [hlhs_eq, hrhs_eq] at hslep
  have hpos_L : 0 < ∫ idx_g : ((j : Fin p) → Fin (n j)) → ℝ,
      Real.exp (c3 * flexVarphi S idx_g) ∂stdGaussianOn ((j : Fin p) → Fin (n j)) := by
    have hfn : flexVarphi S = fun idx_g ↦ ⨆ x : T, ∑ idx, A_lin x idx * idx_g idx := by
      ext idx_g
      rw [flexVarphi_def]
      congr 1; ext x
      rw [flexSpinForm_def]
      refine Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _
    rw [hfn]
    exact integral_exp_mul_iSup_linear_pi_pos A_lin
      (fun idx ↦ hA_cont (some idx)) (fun x idx ↦ hM_A x (some idx)) c3
  have hlog := Real.log_le_log (mul_pos hpos_L (Real.exp_pos _)) hslep
  rw [Real.log_mul hpos_L.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hs_sq : s ^ 2 = (p : ℝ) - 1 := by
    dsimp only [s]
    exact Real.sq_sqrt (sub_nonneg.mpr (by exact_mod_cast hp))
  have hmul : (c3 * s) ^ 2 / 2 = c3 ^ 2 / 2 * ((p : ℝ) - 1) := by
    rw [mul_pow, hs_sq]; ring
  rw [hmul] at hlog
  rw [flexXi_def, flexXiU_def]
  have hdiv := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hc3.le)
  have heq_lhs : c3⁻¹ * (Real.log (∫ idx_g : ((j : Fin p) → Fin (n j)) → ℝ,
      Real.exp (c3 * flexVarphi S idx_g) ∂stdGaussianOn ((j : Fin p) → Fin (n j))) +
      c3 ^ 2 / 2 * ((p : ℝ) - 1)) =
      c3⁻¹ * Real.log (∫ idx_g : ((j : Fin p) → Fin (n j)) → ℝ,
        Real.exp (c3 * flexVarphi S idx_g) ∂stdGaussianOn ((j : Fin p) → Fin (n j))) +
      c3 / 2 * ((p : ℝ) - 1) := by
    field_simp [hc3.ne']
  linarith [hdiv, heq_lhs]

/-- Unequal-dimension Slepian lower bound (`Remark 2` and `Theorem 1`): for `1 ≤ p` with `Even p`,
nonempty `S j ⊆ unitSphere (n j)`, and `0 < c3`, `flexXiL p n S c3 ≤ flexXi p n S c3`. -/
theorem flexXiL_le_flexXi {p : ℕ} (hp : 1 ≤ p) (hp_even : Even p) {n : Fin p → ℕ}
    {S : (j : Fin p) → Set (EuclideanSpace ℝ (Fin (n j)))}
    (hS_ne : ∀ j, (S j).Nonempty) (hS_sub : ∀ j, S j ⊆ unitSphere (n j))
    {c3 : ℝ} (hc3 : 0 < c3) :
    flexXiL p n S c3 ≤ flexXi p n S c3 := by
  let T := (j : Fin p) → ↥(S j)
  have : Nonempty T := ⟨fun j ↦ ⟨(hS_ne j).some, (hS_ne j).some_mem⟩⟩
  let ι₁ := (j : Fin p) → Fin (n j)
  let ι₂ := (j : Fin p) × (Fin p → Fin (n j))
  let srp := Real.sqrt p
  have hsrp_pos : 0 < srp := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  let A : T → ι₁ → ℝ := fun x idx ↦
    srp * ∏ j : Fin p, (x j : EuclideanSpace ℝ (Fin (n j))) (idx j)
  let B : T → ι₂ → ℝ := fun x b ↦
    ∏ k : Fin p, (x b.1 : EuclideanSpace ℝ (Fin (n b.1))) (b.2 k)
  have hA_cont (idx : ι₁) : Continuous fun x : T ↦ A x idx :=
    continuous_const.mul (continuous_finsetProd Finset.univ fun j _ ↦
      (continuous_euclid_coord (idx j)).comp (continuous_apply j))
  have hB_cont (b : ι₂) : Continuous fun x : T ↦ B x b :=
    continuous_finsetProd Finset.univ fun k _ ↦
      (continuous_euclid_coord (b.2 k)).comp (continuous_apply b.1)
  let M := max 1 srp
  have hM_A (x : T) (idx : ι₁) : |A x idx| ≤ M := by
    rw [abs_mul, abs_of_pos hsrp_pos, Finset.abs_prod]
    have hprod1 : ∏ j : Fin p, |(x j : EuclideanSpace ℝ (Fin (n j))) (idx j)| ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
        unitSphere_coord_abs_le_one (hS_sub j (x j).2) (idx j)
    calc
      srp * ∏ j : Fin p, |(x j : EuclideanSpace ℝ (Fin (n j))) (idx j)| ≤ srp * 1 :=
        mul_le_mul_of_nonneg_left hprod1 hsrp_pos.le
      _ = srp := mul_one _
      _ ≤ M := le_max_right 1 srp
  have hM_B (x : T) (b : ι₂) : |B x b| ≤ M := by
    have hprod1 : |B x b| ≤ 1 := by
      dsimp only [B]
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦
        unitSphere_coord_abs_le_one (hS_sub b.1 (x b.1).2) (b.2 k)
    exact hprod1.trans (le_max_left 1 srp)
  have hdot (x y : T) :
      ∑ idx : ι₁, A x idx * A y idx =
        (p : ℝ) * ∏ j : Fin p, ∑ i : Fin (n j),
          (x j : EuclideanSpace ℝ (Fin (n j))) i * (y j : EuclideanSpace ℝ (Fin (n j))) i ∧
      ∑ b : ι₂, B x b * B y b =
        ∑ j : Fin p, (∑ i : Fin (n j),
          (x j : EuclideanSpace ℝ (Fin (n j))) i * (y j : EuclideanSpace ℝ (Fin (n j))) i) ^ p := by
    refine ⟨?_, ?_⟩
    · have hsrp_sq : srp * srp = (p : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg p)
      calc
        ∑ idx : ι₁, A x idx * A y idx =
            ∑ idx : ι₁, (srp * srp) *
              ∏ j : Fin p, (x j : EuclideanSpace ℝ (Fin (n j))) (idx j) *
                (y j : EuclideanSpace ℝ (Fin (n j))) (idx j) := by
          refine Finset.sum_congr rfl fun idx _ ↦ ?_
          dsimp only [A]
          rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
        _ = (p : ℝ) * ∑ idx : ι₁,
              ∏ j : Fin p, (x j : EuclideanSpace ℝ (Fin (n j))) (idx j) *
                (y j : EuclideanSpace ℝ (Fin (n j))) (idx j) := by
          rw [← Finset.mul_sum, hsrp_sq]
        _ = (p : ℝ) * ∏ j : Fin p, ∑ i : Fin (n j),
              (x j : EuclideanSpace ℝ (Fin (n j))) i *
                (y j : EuclideanSpace ℝ (Fin (n j))) i := by
          rw [Fintype.prod_sum]
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [B]
      simp_rw [← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum fun (_ : Fin p) (i : Fin (n j)) ↦
        (x j : EuclideanSpace ℝ (Fin (n j))) i * (y j : EuclideanSpace ℝ (Fin (n j))) i]
      simp [Finset.prod_const]
  have hdiag (x : T) : ∑ idx : ι₁, (A x idx) ^ 2 = ∑ b : ι₂, (B x b) ^ 2 := by
    simp_rw [sq]
    have hxy := hdot x x
    have h1 (j : Fin p) : ∑ i : Fin (n j),
        (x j : EuclideanSpace ℝ (Fin (n j))) i * (x j : EuclideanSpace ℝ (Fin (n j))) i = 1 := by
      simp_rw [← sq]
      exact mem_unitSphere_iff_sum_sq.mp (hS_sub j (x j).2)
    rw [hxy.1, hxy.2]
    simp [h1]
  have hoff (x y : T) (_ : x ≠ y) :
      ∑ idx : ι₁, A x idx * A y idx ≤ ∑ b : ι₂, B x b * B y b := by
    have hxy := hdot x y
    rw [hxy.1, hxy.2]
    exact p_mul_prod_le_sum_pow hp hp_even _
  let c' := srp⁻¹ * c3
  have hc' : 0 ≤ c' := mul_nonneg (inv_nonneg.mpr hsrp_pos.le) hc3.le
  have hslep := slepian_integral_exp_mul_iSup_linear_pi A B hA_cont hB_cont hM_A hM_B
    hdiag hoff hc'
  have hlhs_eq :
      (∫ A' : ι₂ → ℝ, Real.exp (c' * ⨆ x : T, ∑ b : ι₂, B x b * A' b) ∂stdGaussianOn ι₂) =
        ∫ A' : ι₂ → ℝ, Real.exp (srp⁻¹ * c3 * ⨆ x : T, ∑ j : Fin p,
          singleSpinForm (fun idx ↦ A' ⟨j, idx⟩) (x j : EuclideanSpace ℝ (Fin (n j))))
          ∂stdGaussianOn ι₂ := by
    have hsup (A' : ι₂ → ℝ) :
        (⨆ x : T, ∑ b : ι₂, B x b * A' b) =
          ⨆ x : T, ∑ j : Fin p,
            singleSpinForm (fun idx ↦ A' ⟨j, idx⟩) (x j : EuclideanSpace ℝ (Fin (n j))) := by
      congr 1; ext x
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [singleSpinForm_def]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      dsimp only [B]; ring
    simp_rw [hsup, c']
  have hrhs_eq :
      (∫ A' : ι₁ → ℝ, Real.exp (c' * ⨆ x : T, ∑ idx : ι₁, A x idx * A' idx)
          ∂stdGaussianOn ι₁) =
        ∫ A' : ι₁ → ℝ, Real.exp (c3 * flexVarphi S A') ∂stdGaussianOn ι₁ := by
    congr 1; ext A'
    have hsup : (c' * ⨆ x : T, ∑ idx : ι₁, A x idx * A' idx) = c3 * flexVarphi S A' := by
      have hmul (x : T) : (∑ idx : ι₁, A x idx * A' idx) =
          srp * flexSpinForm A' (fun j ↦ (x j : EuclideanSpace ℝ (Fin (n j)))) := by
        rw [flexSpinForm_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        dsimp only [A]
        ring
      simp_rw [hmul, ← Real.mul_iSup_of_nonneg hsrp_pos.le]
      rw [← mul_assoc, show c' * srp = c3 from by dsimp only [c']; field_simp [hsrp_pos.ne']]
      rw [flexVarphi_def]
    rw [hsup]
  have hpos_L : 0 < ∫ A' : ι₂ → ℝ, Real.exp (c' * ⨆ x : T, ∑ b : ι₂, B x b * A' b)
      ∂stdGaussianOn ι₂ :=
    integral_exp_mul_iSup_linear_pi_pos B hB_cont hM_B c'
  rw [hlhs_eq] at hslep hpos_L
  rw [hrhs_eq] at hslep
  rw [flexXiL_def, flexXi_def]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos_L hslep) (inv_nonneg.mpr hc3.le)

/-- Combined two-sided unequal-dimension comparison (`Remark 2`, `multpartsph.tex:1134-1137`). -/
theorem remark2_flex_bounds {p : ℕ} (hp : 1 ≤ p) (hp_even : Even p) {n : Fin p → ℕ}
    {S : (j : Fin p) → Set (EuclideanSpace ℝ (Fin (n j)))}
    (hS_ne : ∀ j, (S j).Nonempty) (hS_sub : ∀ j, S j ⊆ unitSphere (n j))
    {c3l c3u : ℝ} (hc3l : 0 < c3l) (hc3u : 0 < c3u) :
    flexXiL p n S c3l ≤ flexXi p n S c3l ∧ flexXi p n S c3u ≤ flexXiU p n S c3u :=
  ⟨flexXiL_le_flexXi hp hp_even hS_ne hS_sub hc3l, flexXi_le_flexXiU hp hS_ne hS_sub hc3u⟩

/-! ### Constant-Dimension Specialization and Theorem 1 / Remark 1 -/

private lemma xi_eq_inv_sqrt_mul_flexXi (p n : ℕ)
    (S : Fin p → Set (EuclideanSpace ℝ (Fin n))) (c3 : ℝ) :
    xi p n S c3 = (Real.sqrt n)⁻¹ * flexXi p (fun _ ↦ n) S c3 := by
  have hvar (A : (Fin p → Fin n) → ℝ) :
      varphi p n S A = flexVarphi (n := fun _ ↦ n) S A := by
    rw [varphi_def, flexVarphi_def]
    congr 1; ext x
    exact (flexSpinForm_const A (fun j ↦ (x j : EuclideanSpace ℝ (Fin n)))).symm
  rw [xi_def, flexXi_def, mul_assoc]
  simp_rw [hvar]

private lemma xiU_eq_inv_sqrt_mul_flexXiU (p n : ℕ)
    (S : Fin p → Set (EuclideanSpace ℝ (Fin n))) (c3 : ℝ) :
    xiU p n S c3 = (Real.sqrt n)⁻¹ * flexXiU p (fun _ ↦ n) S c3 := by
  let e : ((j : Fin p) × Fin n) ≃ (Fin p × Fin n) := Equiv.sigmaEquivProd (Fin p) (Fin n)
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin p × Fin n ↦ gaussianReal 0 1) e
  have hint_eq :
      (∫ g : (Fin p × Fin n) → ℝ, Real.exp (c3 * ⨆ x : (j : Fin p) → ↥(S j),
          ∑ j : Fin p, ∑ i : Fin n, g (j, i) * (x j : EuclideanSpace ℝ (Fin n)) i)
          ∂stdGaussianOn (Fin p × Fin n)) =
        ∫ g : ((j : Fin p) × Fin n) → ℝ, Real.exp (c3 * ⨆ x : (j : Fin p) → ↥(S j),
          ∑ j : Fin p, ∑ i : Fin n, g ⟨j, i⟩ * (x j : EuclideanSpace ℝ (Fin n)) i)
          ∂stdGaussianOn ((j : Fin p) × Fin n) := by
    have h1 := hmp.integral_comp' (g := fun g : (Fin p × Fin n) → ℝ ↦
      Real.exp (c3 * ⨆ x : (j : Fin p) → ↥(S j),
        ∑ j : Fin p, ∑ i : Fin n, g (j, i) * (x j : EuclideanSpace ℝ (Fin n)) i))
    rw [stdGaussianOn_def, stdGaussianOn_def]
    exact h1.symm.trans rfl
  rw [xiU_def, flexXiU_def, hint_eq]

private lemma xiL_eq_inv_sqrt_mul_flexXiL (p n : ℕ)
    (S : Fin p → Set (EuclideanSpace ℝ (Fin n))) (c3 : ℝ) :
    xiL p n S c3 = (Real.sqrt n)⁻¹ * flexXiL p (fun _ ↦ n) S c3 := by
  let e : ((j : Fin p) × (Fin p → Fin n)) ≃ (Fin p × (Fin p → Fin n)) :=
    Equiv.sigmaEquivProd (Fin p) (Fin p → Fin n)
  have hmp := measurePreserving_piCongrLeft
    (fun _ : Fin p × (Fin p → Fin n) ↦ gaussianReal 0 1) e
  have hint_eq :
      (∫ A : (Fin p × (Fin p → Fin n)) → ℝ,
          Real.exp ((Real.sqrt p)⁻¹ * c3 * ⨆ x : (j : Fin p) → ↥(S j),
            ∑ j : Fin p, singleSpinForm (fun idx ↦ A (j, idx)) (x j : EuclideanSpace ℝ (Fin n)))
          ∂stdGaussianOn (Fin p × (Fin p → Fin n))) =
        ∫ A : ((j : Fin p) × (Fin p → Fin n)) → ℝ,
          Real.exp ((Real.sqrt p)⁻¹ * c3 * ⨆ x : (j : Fin p) → ↥(S j),
            ∑ j : Fin p, singleSpinForm (fun idx ↦ A ⟨j, idx⟩) (x j : EuclideanSpace ℝ (Fin n)))
          ∂stdGaussianOn ((j : Fin p) × (Fin p → Fin n)) := by
    have h1 := hmp.integral_comp' (g := fun A : (Fin p × (Fin p → Fin n)) → ℝ ↦
      Real.exp ((Real.sqrt p)⁻¹ * c3 * ⨆ x : (j : Fin p) → ↥(S j),
        ∑ j : Fin p, singleSpinForm (fun idx ↦ A (j, idx)) (x j : EuclideanSpace ℝ (Fin n))))
    rw [stdGaussianOn_def, stdGaussianOn_def]
    exact h1.symm.trans rfl
  rw [xiL_def, flexXiL_def, mul_assoc, hint_eq]

/-- Upper comparison bound (`Theorem 1` upper half and `Remark 1`, `multpartsph.tex:1129-1132`):
`xi p n S c3 ≤ xiU p n S c3` holds for all `1 ≤ p`, `n : ℕ`, nonempty `S j ⊆ unitSphere n`,
and `0 < c3`. -/
theorem xi_le_xiU {p n : ℕ} (hp : 1 ≤ p)
    {S : Fin p → Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : ∀ j, (S j).Nonempty) (hS_sub : ∀ j, S j ⊆ unitSphere n)
    {c3 : ℝ} (hc3 : 0 < c3) :
    xi p n S c3 ≤ xiU p n S c3 := by
  rw [xi_eq_inv_sqrt_mul_flexXi, xiU_eq_inv_sqrt_mul_flexXiU]
  exact mul_le_mul_of_nonneg_left
    (flexXi_le_flexXiU hp (n := fun _ ↦ n) hS_ne hS_sub hc3)
    (inv_nonneg.mpr (Real.sqrt_nonneg n))

/-- Lower comparison bound (`Theorem 1`, `multpartsph.tex:967`): for `1 ≤ p` with `Even p`,
`n : ℕ`, nonempty `S j ⊆ unitSphere n`, and `0 < c3`, `xiL p n S c3 ≤ xi p n S c3`. -/
theorem xiL_le_xi {p n : ℕ} (hp : 1 ≤ p) (hp_even : Even p)
    {S : Fin p → Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : ∀ j, (S j).Nonempty) (hS_sub : ∀ j, S j ⊆ unitSphere n)
    {c3 : ℝ} (hc3 : 0 < c3) :
    xiL p n S c3 ≤ xi p n S c3 := by
  rw [xiL_eq_inv_sqrt_mul_flexXiL, xi_eq_inv_sqrt_mul_flexXi]
  exact mul_le_mul_of_nonneg_left
    (flexXiL_le_flexXi hp hp_even (n := fun _ ↦ n) hS_ne hS_sub hc3)
    (inv_nonneg.mpr (Real.sqrt_nonneg n))

/-- **Theorem 1** (`\label{thm:thm1}`, `(eq:thm1eq2)`, `multpartsph.tex:952-969`): for `1 ≤ p`
with `Even p`, `n : ℕ`, nonempty `S j ⊆ unitSphere n`, and `c3l, c3u > 0`,
`xiL p n S c3l ≤ xi p n S c3l` and `xi p n S c3u ≤ xiU p n S c3u`. -/
theorem theorem_1 {p n : ℕ} (hp : 1 ≤ p) (hp_even : Even p)
    {S : Fin p → Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : ∀ j, (S j).Nonempty) (hS_sub : ∀ j, S j ⊆ unitSphere n)
    {c3l c3u : ℝ} (hc3l : 0 < c3l) (hc3u : 0 < c3u) :
    xiL p n S c3l ≤ xi p n S c3l ∧ xi p n S c3u ≤ xiU p n S c3u :=
  ⟨xiL_le_xi hp hp_even hS_ne hS_sub hc3l, xi_le_xiU hp hS_ne hS_sub hc3u⟩

/-! ### Corollary 1: Factorization, Small-Temperature Limit, and Identical Sets -/

private lemma bddAbove_single_vec_form {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_sub : S ⊆ unitSphere n) (g : Fin n → ℝ) :
    BddAbove (Set.range fun x : ↥S ↦ ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i) := by
  simpa only [mul_comm] using
    bddAbove_range_linear_pi (fun (x : ↥S) (i : Fin n) ↦ (x : EuclideanSpace ℝ (Fin n)) i)
      (fun x i ↦ unitSphere_coord_abs_le_one (hS_sub x.2) i) g

/-- Factorization of `xiU` across groups `j : Fin p` (`(eq:cor1eq1)`, `multpartsph.tex:1149`). -/
theorem xiU_eq_sum_log {p n : ℕ} {S : Fin p → Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : ∀ j, (S j).Nonempty) (hS_sub : ∀ j, S j ⊆ unitSphere n) (c3 : ℝ) :
    xiU p n S c3 = (Real.sqrt n)⁻¹ * (-(c3 / 2) * ((p : ℝ) - 1) +
      c3⁻¹ * ∑ j : Fin p, Real.log (∫ g : Fin n → ℝ, Real.exp (c3 * ⨆ x : ↥(S j),
        ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i) ∂stdGaussianOn (Fin n))) := by
  have (j : Fin p) : Nonempty ↥(S j) := ⟨⟨(hS_ne j).some, (hS_ne j).some_mem⟩⟩
  rw [xiU_def]
  congr 3
  have hsup (g : (Fin p × Fin n) → ℝ) :
      (⨆ x : (j : Fin p) → ↥(S j), ∑ j : Fin p, ∑ i : Fin n,
          g (j, i) * (x j : EuclideanSpace ℝ (Fin n)) i) =
        ∑ j : Fin p, ⨆ y : ↥(S j), ∑ i : Fin n, g (j, i) * (y : EuclideanSpace ℝ (Fin n)) i :=
    iSup_pi_sum_eq_sum_iSup
      (fun j (y : ↥(S j)) ↦ ∑ i : Fin n, g (j, i) * (y : EuclideanSpace ℝ (Fin n)) i)
      (fun j ↦ bddAbove_single_vec_form (hS_sub j) fun i ↦ g (j, i))
  have hexp :
      (∫ g : (Fin p × Fin n) → ℝ, Real.exp (c3 * ⨆ x : (j : Fin p) → ↥(S j),
          ∑ j : Fin p, ∑ i : Fin n, g (j, i) * (x j : EuclideanSpace ℝ (Fin n)) i)
          ∂stdGaussianOn (Fin p × Fin n)) =
        ∏ j : Fin p, ∫ g₀ : Fin n → ℝ, Real.exp (c3 * ⨆ y : ↥(S j),
          ∑ i : Fin n, g₀ i * (y : EuclideanSpace ℝ (Fin n)) i) ∂stdGaussianOn (Fin n) := by
    calc
      (∫ g : (Fin p × Fin n) → ℝ, Real.exp (c3 * ⨆ x : (j : Fin p) → ↥(S j),
            ∑ j : Fin p, ∑ i : Fin n, g (j, i) * (x j : EuclideanSpace ℝ (Fin n)) i)
            ∂stdGaussianOn (Fin p × Fin n)) =
          ∫ g : (Fin p × Fin n) → ℝ, ∏ j : Fin p, Real.exp (c3 * ⨆ y : ↥(S j),
            ∑ i : Fin n, g (j, i) * (y : EuclideanSpace ℝ (Fin n)) i)
            ∂stdGaussianOn (Fin p × Fin n) := by
        congr 1; ext g
        rw [hsup g, Finset.mul_sum, Real.exp_sum]
      _ = ∏ j : Fin p, ∫ g₀ : Fin n → ℝ, Real.exp (c3 * ⨆ y : ↥(S j),
            ∑ i : Fin n, g₀ i * (y : EuclideanSpace ℝ (Fin n)) i) ∂stdGaussianOn (Fin n) :=
        integral_stdGaussianOn_prod_fin_prod fun j g₀ ↦
          Real.exp (c3 * ⨆ y : ↥(S j), ∑ i : Fin n, g₀ i * (y : EuclideanSpace ℝ (Fin n)) i)
  have hne : ∀ j ∈ Finset.univ,
      (∫ g₀ : Fin n → ℝ, Real.exp (c3 * ⨆ y : ↥(S j),
        ∑ i : Fin n, g₀ i * (y : EuclideanSpace ℝ (Fin n)) i) ∂stdGaussianOn (Fin n)) ≠ 0 := by
    intro j _
    have hpos := integral_exp_mul_iSup_linear_pi_pos
      (fun (y : ↥(S j)) (i : Fin n) ↦ (y : EuclideanSpace ℝ (Fin n)) i)
      (fun i ↦ continuous_euclid_coord i)
      (fun y i ↦ unitSphere_coord_abs_le_one (hS_sub j y.2) i) c3
    simpa only [mul_comm] using hpos.ne'
  rw [hexp, Real.log_prod hne]

/-- Small-temperature limit `(eq:cor1eq2)` (`multpartsph.tex:1154`): as `c3 → 0+`,
`xiL p n S c3` converges to `xiL0 p n S` for all `1 ≤ p`. -/
theorem tendsto_xiL_nhdsGT_zero {p n : ℕ} (hp : 1 ≤ p)
    {S : Fin p → Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : ∀ j, (S j).Nonempty) (hS_sub : ∀ j, S j ⊆ unitSphere n) :
    Tendsto (fun c3 : ℝ ↦ xiL p n S c3) (𝓝[>] 0) (𝓝 (xiL0 p n S)) := by
  let T := (j : Fin p) → ↥(S j)
  have : Nonempty T := ⟨fun j ↦ ⟨(hS_ne j).some, (hS_ne j).some_mem⟩⟩
  let ι := Fin p × (Fin p → Fin n)
  let srp := Real.sqrt p
  have hsrp_pos : 0 < srp := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  let C : T → ι → ℝ := fun x ⟨j, idx⟩ ↦
    srp⁻¹ * ∏ k : Fin p, (x j : EuclideanSpace ℝ (Fin n)) (idx k)
  have hC_cont (a : ι) : Continuous fun x : T ↦ C x a :=
    continuous_const.mul (continuous_finsetProd Finset.univ fun k _ ↦
      (continuous_euclid_coord (a.2 k)).comp (continuous_apply a.1))
  have hC_bound (x : T) (a : ι) : |C x a| ≤ srp⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hsrp_pos), Finset.abs_prod]
    have h1 : ∏ k : Fin p, |(x a.1 : EuclideanSpace ℝ (Fin n)) (a.2 k)| ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦
        unitSphere_coord_abs_le_one (hS_sub a.1 (x a.1).2) (a.2 k)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hsrp_pos.le)
  let Φ : (ι → ℝ) → ℝ := fun A ↦ ⨆ x : T, ∑ a : ι, C x a * A a
  have hΦ_eq (A : ι → ℝ) :
      Φ A = srp⁻¹ * ⨆ x : T,
        ∑ j : Fin p, singleSpinForm (fun idx ↦ A (j, idx)) (x j : EuclideanSpace ℝ (Fin n)) := by
    have hsum (x : T) : (∑ a : ι, C x a * A a) =
        srp⁻¹ * ∑ j : Fin p,
          singleSpinForm (fun idx ↦ A (j, idx)) (x j : EuclideanSpace ℝ (Fin n)) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [singleSpinForm_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      dsimp only [C]
      ring
    simp_rw [Φ, hsum, Real.mul_iSup_of_nonneg (inv_nonneg.mpr hsrp_pos.le)]
  have ht := tendsto_inv_mul_log_integral_exp_nhdsGT_zero
    (measurable_iSup_linear_pi C hC_cont hC_bound)
    (abs_iSup_linear_pi_le C hC_bound)
  have ht_const := ht.const_mul (Real.sqrt n)⁻¹
  have hxiL_eq (c3 : ℝ) : xiL p n S c3 =
      (Real.sqrt n)⁻¹ * (c3⁻¹ * Real.log (∫ A : ι → ℝ, Real.exp (c3 * Φ A) ∂stdGaussianOn ι)) := by
    have hexp :
        (fun A : ι → ℝ ↦ Real.exp ((Real.sqrt p)⁻¹ * c3 * ⨆ x : T, ∑ j : Fin p,
          singleSpinForm (fun idx ↦ A (j, idx)) (x j : EuclideanSpace ℝ (Fin n)))) =
        fun A : ι → ℝ ↦ Real.exp (c3 * Φ A) := by
      ext A; congr 1
      rw [hΦ_eq A]; dsimp only [srp]; ring
    rw [xiL_def, mul_assoc, hexp]
  have hxiL0_eq : xiL0 p n S = (Real.sqrt n)⁻¹ * ∫ A : ι → ℝ, Φ A ∂stdGaussianOn ι := by
    rw [xiL0_def, show (Real.sqrt (p * n))⁻¹ = (Real.sqrt n)⁻¹ * srp⁻¹ by
      rw [Real.sqrt_mul (Nat.cast_nonneg p), mul_inv, mul_comm]]
    simp_rw [hΦ_eq, integral_const_mul]
    ring
  simpa only [hxiL_eq, hxiL0_eq] using ht_const

/-- Finite-`n` multipartite upper bound (`Remark 1` + `Corollary 1`): for all `1 ≤ p` (even or
odd), nonempty `S j ⊆ unitSphere n`, and `0 < c3`,
`(√n)⁻¹ ∫ varphi ≤ xi p n S c3 ≤ xiU p n S c3`. -/
theorem expectation_varphi_le_xiU {p n : ℕ} (hp : 1 ≤ p)
    {S : Fin p → Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : ∀ j, (S j).Nonempty) (hS_sub : ∀ j, S j ⊆ unitSphere n)
    {c3 : ℝ} (hc3 : 0 < c3) :
    (Real.sqrt n)⁻¹ * ∫ A, varphi p n S A ∂stdGaussianOn (Fin p → Fin n) ≤ xi p n S c3 ∧
      xi p n S c3 ≤ xiU p n S c3 := by
  let T := (j : Fin p) → ↥(S j)
  have : Nonempty T := ⟨fun j ↦ ⟨(hS_ne j).some, (hS_ne j).some_mem⟩⟩
  let A_coeff : T → (Fin p → Fin n) → ℝ := fun x idx ↦
    ∏ j : Fin p, (x j : EuclideanSpace ℝ (Fin n)) (idx j)
  have hA_cont (idx : Fin p → Fin n) : Continuous fun x : T ↦ A_coeff x idx :=
    continuous_finsetProd Finset.univ fun j _ ↦
      (continuous_euclid_coord (idx j)).comp (continuous_apply j)
  have hA_bound (x : T) (idx : Fin p → Fin n) : |A_coeff x idx| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
      unitSphere_coord_abs_le_one (hS_sub j (x j).2) (idx j)
  have hvarphi_eq (A : (Fin p → Fin n) → ℝ) :
      varphi p n S A = ⨆ x : T, ∑ idx : Fin p → Fin n, A_coeff x idx * A idx := by
    rw [varphi_def]
    congr 1; ext x
    rw [spinForm_def]
    refine Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _
  have hfn_φ : varphi p n S = fun A ↦ ⨆ x : T, ∑ idx : Fin p → Fin n, A_coeff x idx * A idx :=
    funext hvarphi_eq
  have hint_φ : Integrable (varphi p n S) (stdGaussianOn (Fin p → Fin n)) := by
    rw [hfn_φ]
    exact integrable_iSup_linear_pi A_coeff hA_cont hA_bound
  have hint_exp :
      Integrable (fun A ↦ Real.exp (c3 * varphi p n S A)) (stdGaussianOn (Fin p → Fin n)) := by
    simp_rw [hvarphi_eq]
    exact integrable_exp_mul_iSup_linear_pi A_coeff hA_cont hA_bound c3
  have hmid : (Real.sqrt n)⁻¹ * ∫ A, varphi p n S A ∂stdGaussianOn (Fin p → Fin n) ≤
      xi p n S c3 := by
    rw [xi_def, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (integral_le_inv_mul_log_integral_exp hint_φ hc3 hint_exp)
      (inv_nonneg.mpr (Real.sqrt_nonneg n))
  exact ⟨hmid, xi_le_xiU hp hS_ne hS_sub hc3⟩

/-- Finite-`n` sandwiching (`Corollary 1` + `(eq:mr17)`–`(eq:mr18)`): for `1 ≤ p` with `Even p`,
nonempty `S j ⊆ unitSphere n`, and `0 < c3`,
`xiL0 p n S ≤ (√n)⁻¹ ∫ varphi ≤ xi p n S c3 ≤ xiU p n S c3`. -/
theorem xiL0_le_expectation_varphi_le_xiU {p n : ℕ} (hp : 1 ≤ p) (hp_even : Even p)
    {S : Fin p → Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : ∀ j, (S j).Nonempty) (hS_sub : ∀ j, S j ⊆ unitSphere n)
    {c3 : ℝ} (hc3 : 0 < c3) :
    xiL0 p n S ≤ (Real.sqrt n)⁻¹ * ∫ A, varphi p n S A ∂stdGaussianOn (Fin p → Fin n) ∧
      (Real.sqrt n)⁻¹ * ∫ A, varphi p n S A ∂stdGaussianOn (Fin p → Fin n) ≤ xi p n S c3 ∧
      xi p n S c3 ≤ xiU p n S c3 := by
  let T := (j : Fin p) → ↥(S j)
  have : Nonempty T := ⟨fun j ↦ ⟨(hS_ne j).some, (hS_ne j).some_mem⟩⟩
  let A_coeff : T → (Fin p → Fin n) → ℝ := fun x idx ↦
    ∏ j : Fin p, (x j : EuclideanSpace ℝ (Fin n)) (idx j)
  have hA_cont (idx : Fin p → Fin n) : Continuous fun x : T ↦ A_coeff x idx :=
    continuous_finsetProd Finset.univ fun j _ ↦
      (continuous_euclid_coord (idx j)).comp (continuous_apply j)
  have hA_bound (x : T) (idx : Fin p → Fin n) : |A_coeff x idx| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
      unitSphere_coord_abs_le_one (hS_sub j (x j).2) (idx j)
  have hvarphi_eq (A : (Fin p → Fin n) → ℝ) :
      varphi p n S A = ⨆ x : T, ∑ idx : Fin p → Fin n, A_coeff x idx * A idx := by
    rw [varphi_def]
    congr 1; ext x
    rw [spinForm_def]
    refine Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _
  have hlow_c (c : ℝ) (hc : 0 < c) :
      xiL p n S c ≤ (Real.sqrt n)⁻¹ * c⁻¹ *
        Real.log (∫ A, Real.exp (c * varphi p n S A) ∂stdGaussianOn (Fin p → Fin n)) := by
    simpa only [xi_def] using xiL_le_xi hp hp_even hS_ne hS_sub hc
  have ht_rhs :
      Tendsto (fun c : ℝ ↦ (Real.sqrt n)⁻¹ * (c⁻¹ *
          Real.log (∫ A, Real.exp (c * varphi p n S A) ∂stdGaussianOn (Fin p → Fin n))))
        (𝓝[>] 0) (𝓝 ((Real.sqrt n)⁻¹ * ∫ A, varphi p n S A ∂stdGaussianOn (Fin p → Fin n))) := by
    have ht := tendsto_inv_mul_log_integral_exp_nhdsGT_zero
      (measurable_iSup_linear_pi A_coeff hA_cont hA_bound) (abs_iSup_linear_pi_le A_coeff hA_bound)
    simpa only [← hvarphi_eq] using ht.const_mul (Real.sqrt n)⁻¹
  have hlow : xiL0 p n S ≤
      (Real.sqrt n)⁻¹ * ∫ A, varphi p n S A ∂stdGaussianOn (Fin p → Fin n) := by
    refine le_of_tendsto_of_tendsto (tendsto_xiL_nhdsGT_zero hp hS_ne hS_sub) ht_rhs ?_
    refine eventually_nhdsWithin_of_forall fun c hc ↦ ?_
    simpa only [mul_assoc] using hlow_c c hc
  have hup := expectation_varphi_le_xiU hp hS_ne hS_sub hc3
  exact ⟨hlow, hup.1, hup.2⟩

/-- **Corollary 1 (general multipartite asymptotic)** (`\label{cor:cor1}`, `(eq:cor1eq4)`,
`multpartsph.tex:1166`): if the thermodynamic limits of `xiL0`, `(√n)⁻¹ E[φ]`, and `xiU(·, c3)`
exist for all `c3 > 0`, then `L_l ≤ L ≤ sInf (L_u '' Set.Ioi 0)`. -/
theorem corollary_1_asymptotic {p : ℕ} (hp : 1 ≤ p) (hp_even : Even p)
    (S : (n : ℕ) → Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (hS_ne : ∀ n, 1 ≤ n → ∀ j, (S n j).Nonempty)
    (hS_sub : ∀ n, 1 ≤ n → ∀ j, S n j ⊆ unitSphere n)
    {L_l L : ℝ} {L_u : ℝ → ℝ}
    (ht_l : Tendsto (fun n ↦ xiL0 p n (S n)) atTop (𝓝 L_l))
    (ht : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹ *
      ∫ A, varphi p n (S n) A ∂stdGaussianOn (Fin p → Fin n)) atTop (𝓝 L))
    (ht_u : ∀ c3 > 0, Tendsto (fun n ↦ xiU p n (S n) c3) atTop (𝓝 (L_u c3))) :
    L_l ≤ L ∧ L ≤ sInf (L_u '' Set.Ioi 0) := by
  have h1 : L_l ≤ L := le_of_tendsto_of_tendsto ht_l ht <| by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (xiL0_le_expectation_varphi_le_xiU hp hp_even (hS_ne n hn) (hS_sub n hn) one_pos).1
  have h2 (c3 : ℝ) (hc3 : 0 < c3) : L ≤ L_u c3 := le_of_tendsto_of_tendsto ht (ht_u c3 hc3) <| by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hs := expectation_varphi_le_xiU hp (hS_ne n hn) (hS_sub n hn) hc3
    exact hs.1.trans hs.2
  refine ⟨h1, le_csInf ⟨L_u 1, 1, one_pos, rfl⟩ ?_⟩
  rintro _ ⟨c3, hc3, rfl⟩
  exact h2 c3 hc3

/-- Identical-sets reduction of `xiU` (`(eq:cor1eq5)`, `multpartsph.tex:1171, 1204`):
`xiU p n (fun _ ↦ S₀) (c3 * √p) = xiU0 p n S₀ c3` for `1 ≤ p` and `c3 ≠ 0`. -/
theorem xiU_const_eq_xiU0 {p n : ℕ} (hp : 1 ≤ p)
    {S₀ : Set (EuclideanSpace ℝ (Fin n))} (hS_ne : S₀.Nonempty) (hS_sub : S₀ ⊆ unitSphere n)
    {c3 : ℝ} (hc3 : c3 ≠ 0) :
    xiU p n (fun _ ↦ S₀) (c3 * Real.sqrt p) = xiU0 p n S₀ c3 := by
  have hsrp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  rw [xiU_eq_sum_log (fun _ ↦ hS_ne) (fun _ ↦ hS_sub) (c3 * Real.sqrt p), xiU0_def]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have heq : (Real.sqrt n)⁻¹ * (-(c3 * Real.sqrt p / 2) * ((p : ℝ) - 1) +
      (c3 * Real.sqrt p)⁻¹ * ((p : ℝ) * Real.log (∫ g : Fin n → ℝ,
        Real.exp (c3 * Real.sqrt p * ⨆ x : ↥S₀,
          ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i) ∂stdGaussianOn (Fin n)))) =
      Real.sqrt p / Real.sqrt n * (-(c3 / 2) * ((p : ℝ) - 1) +
        c3⁻¹ * Real.log (∫ g : Fin n → ℝ, Real.exp (c3 * Real.sqrt p * ⨆ x : ↥S₀,
          ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i) ∂stdGaussianOn (Fin n))) := by
    field_simp [hc3, hsrp_pos.ne']
    rw [Real.sq_sqrt (Nat.cast_nonneg p)]
    ring
  exact heq

/-- Identical-sets reduction of `xiL0` to `xiL0Single` (`(eq:cor1eq5)`, `multpartsph.tex:1172`):
for `1 ≤ p` and nonempty `S₀ ⊆ unitSphere n`, `xiL0 p n (fun _ ↦ S₀) = xiL0Single p n S₀`. -/
theorem xiL0_const_eq_xiL0Single {p n : ℕ} (hp : 1 ≤ p)
    {S₀ : Set (EuclideanSpace ℝ (Fin n))} (hS_ne : S₀.Nonempty) (hS_sub : S₀ ⊆ unitSphere n) :
    xiL0 p n (fun _ ↦ S₀) = xiL0Single p n S₀ := by
  have : Nonempty ↥S₀ := ⟨⟨hS_ne.some, hS_ne.some_mem⟩⟩
  let T := Fin p → Fin n
  have hbdd_single (A₀ : T → ℝ) : BddAbove (Set.range fun y : ↥S₀ ↦ singleSpinForm A₀ y) := by
    simpa only [singleSpinForm_def, mul_comm] using
      bddAbove_range_linear_pi (fun (y : ↥S₀) (idx : T) ↦
          ∏ k : Fin p, (y : EuclideanSpace ℝ (Fin n)) (idx k))
        (fun y idx ↦ by
          rw [Finset.abs_prod]
          exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦
            unitSphere_coord_abs_le_one (hS_sub y.2) (idx k)) A₀
  have hsup (A : (Fin p × T) → ℝ) :
      (⨆ x : Fin p → ↥S₀, ∑ j : Fin p, singleSpinForm (fun idx ↦ A (j, idx)) (x j)) =
        ∑ j : Fin p, ⨆ y : ↥S₀, singleSpinForm (fun idx ↦ A (j, idx)) y :=
    iSup_pi_sum_eq_sum_iSup (fun j (y : ↥S₀) ↦ singleSpinForm (fun idx ↦ A (j, idx)) y)
      (fun j ↦ hbdd_single fun idx ↦ A (j, idx))
  let C₀ : ↥S₀ → T → ℝ := fun y idx ↦ ∏ k : Fin p, (y : EuclideanSpace ℝ (Fin n)) (idx k)
  have hC₀_cont (idx : T) : Continuous fun y : ↥S₀ ↦ C₀ y idx :=
    continuous_finsetProd Finset.univ fun k _ ↦ continuous_euclid_coord (idx k)
  have hC₀_bound (y : ↥S₀) (idx : T) : |C₀ y idx| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦
      unitSphere_coord_abs_le_one (hS_sub y.2) (idx k)
  let f₀ : (T → ℝ) → ℝ := fun A₀ ↦ ⨆ y : ↥S₀, singleSpinForm A₀ y
  have hf₀_eq (A₀ : T → ℝ) : f₀ A₀ = ⨆ y : ↥S₀, ∑ idx : T, C₀ y idx * A₀ idx := by
    dsimp only [f₀]
    congr 1; ext y
    rw [singleSpinForm_def]
    refine Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _
  have hf₀_int : Integrable f₀ (stdGaussianOn T) := by
    rw [show f₀ = fun A₀ ↦ ⨆ y : ↥S₀, ∑ idx : T, C₀ y idx * A₀ idx from funext hf₀_eq]
    exact integrable_iSup_linear_pi C₀ hC₀_cont hC₀_bound
  have hmp_j (j : Fin p) :
      MeasurePreserving (fun A : (Fin p × T) → ℝ ↦ fun idx ↦ A (j, idx))
        (stdGaussianOn (Fin p × T)) (stdGaussianOn T) := by
    let e : ((j' : Fin p) × T) ≃ (Fin p × T) := Equiv.sigmaEquivProd (Fin p) T
    have h1 := measurePreserving_piCongrLeft (fun _ : Fin p × T ↦ gaussianReal 0 1) e
    have h2 := TauCeti.measurePreserving_piCurry
      (fun (_ : Fin p) (_ : T) ↦ gaussianReal 0 1)
    have h3 := measurePreserving_eval (fun _ : Fin p ↦ Measure.pi fun _ : T ↦ gaussianReal 0 1) j
    have hcomp := (h3.comp h2).comp h1.symm
    have hfun :
        ((Function.eval j ∘ ⇑(MeasurableEquiv.piCurry (fun _ _ ↦ ℝ))) ∘
          ⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e).symm) =
        fun A : (Fin p × T) → ℝ ↦ fun idx : T ↦ A (j, idx) := by
      rfl
    rw [hfun] at hcomp
    simpa only [stdGaussianOn_def] using hcomp
  have hint_j (j : Fin p) :
      Integrable (fun A : (Fin p × T) → ℝ ↦ f₀ (fun idx ↦ A (j, idx)))
        (stdGaussianOn (Fin p × T)) :=
    (hmp_j j).integrable_comp_of_integrable hf₀_int
  have heq_j (j : Fin p) :
      (∫ A : (Fin p × T) → ℝ, f₀ (fun idx ↦ A (j, idx)) ∂stdGaussianOn (Fin p × T)) =
        ∫ A₀ : T → ℝ, f₀ A₀ ∂stdGaussianOn T := by
    have hfm : AEStronglyMeasurable f₀
        ((stdGaussianOn (Fin p × T)).map fun A : (Fin p × T) → ℝ ↦ fun idx ↦ A (j, idx)) := by
      rw [(hmp_j j).map_eq]
      exact hf₀_int.aestronglyMeasurable
    have him := integral_map (hmp_j j).measurable.aemeasurable hfm
    rw [(hmp_j j).map_eq] at him
    exact him.symm
  rw [xiL0_def, xiL0Single_def]
  simp_rw [hsup]
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
  simp_rw [heq_j, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hsrp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hsrp_sq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (Nat.cast_nonneg p)
  rw [Real.sqrt_mul (Nat.cast_nonneg p)]
  calc
    (Real.sqrt p * Real.sqrt n)⁻¹ * ((p : ℝ) * ∫ A₀ : T → ℝ, f₀ A₀ ∂stdGaussianOn T) =
        ((Real.sqrt p * Real.sqrt p) / Real.sqrt p / Real.sqrt n) *
          ∫ A₀ : T → ℝ, f₀ A₀ ∂stdGaussianOn T := by
      rw [hsrp_sq]; ring
    _ = Real.sqrt p / Real.sqrt n * ∫ A₀ : T → ℝ, f₀ A₀ ∂stdGaussianOn T := by
      field_simp [hsrp_pos.ne']

/-- Relation `xiL0Single p n S₀ = √p * ∫ A, zeta p n S₀ A ∂stdGaussianOn (Fin p → Fin n)`
for `1 ≤ n`. -/
theorem xiL0Single_eq_sqrt_mul_expectation_zeta {p n : ℕ} (hn : 1 ≤ n)
    (S₀ : Set (EuclideanSpace ℝ (Fin n))) :
    xiL0Single p n S₀ =
      Real.sqrt p * ∫ A, zeta p n S₀ A ∂stdGaussianOn (Fin p → Fin n) := by
  have hsrn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  rw [xiL0Single_def]
  simp_rw [zeta_def, integral_const_mul]
  field_simp [hsrn]

/-- Finite-`n` identical-sets upper bound (`Remark 1` + `(eq:cor1eq6)`): for all `1 ≤ p` (even or
odd), nonempty `S₀ ⊆ unitSphere n`, and `0 < c3`,
`(√n)⁻¹ E[varphi p n (fun _ ↦ S₀) A] ≤ xiU0 p n S₀ c3`. -/
theorem expectation_varphi_le_xiU0 {p n : ℕ} (hp : 1 ≤ p)
    {S₀ : Set (EuclideanSpace ℝ (Fin n))} (hS_ne : S₀.Nonempty) (hS_sub : S₀ ⊆ unitSphere n)
    {c3 : ℝ} (hc3 : 0 < c3) :
    (Real.sqrt n)⁻¹ * ∫ A, varphi p n (fun _ ↦ S₀) A ∂stdGaussianOn (Fin p → Fin n) ≤
      xiU0 p n S₀ c3 := by
  have hsrp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hs := expectation_varphi_le_xiU hp (S := fun _ ↦ S₀)
    (fun _ ↦ hS_ne) (fun _ ↦ hS_sub) (mul_pos hc3 hsrp_pos)
  simpa only [xiU_const_eq_xiU0 hp hS_ne hS_sub hc3.ne'] using hs.1.trans hs.2

/-- Finite-`n` identical-sets sandwiching (`(eq:cor1eq6)`):
`xiL0Single p n S₀ ≤ (√n)⁻¹ E[varphi] ≤ xiU0 p n S₀ c3` for `1 ≤ p`, `Even p`, nonempty
`S₀ ⊆ unitSphere n`, and `0 < c3`. -/
theorem xiL0Single_le_expectation_varphi_le_xiU0 {p n : ℕ} (hp : 1 ≤ p) (hp_even : Even p)
    {S₀ : Set (EuclideanSpace ℝ (Fin n))} (hS_ne : S₀.Nonempty) (hS_sub : S₀ ⊆ unitSphere n)
    {c3 : ℝ} (hc3 : 0 < c3) :
    xiL0Single p n S₀ ≤
        (Real.sqrt n)⁻¹ * ∫ A, varphi p n (fun _ ↦ S₀) A ∂stdGaussianOn (Fin p → Fin n) ∧
      (Real.sqrt n)⁻¹ * ∫ A, varphi p n (fun _ ↦ S₀) A ∂stdGaussianOn (Fin p → Fin n) ≤
        xiU0 p n S₀ c3 := by
  have hsrp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hs := xiL0_le_expectation_varphi_le_xiU hp hp_even (S := fun _ ↦ S₀)
    (fun _ ↦ hS_ne) (fun _ ↦ hS_sub) (mul_pos hc3 hsrp_pos)
  refine ⟨?_, expectation_varphi_le_xiU0 hp hS_ne hS_sub hc3⟩
  simpa only [xiL0_const_eq_xiL0Single hp hS_ne hS_sub] using hs.1

/-- **Corollary 1 (identical-sets asymptotic)** (`\label{cor:cor1}`, `(eq:cor1eq6)`,
`multpartsph.tex:1178`): `L_l^0 ≤ L ≤ sInf (L_u^0 '' Set.Ioi 0)`. -/
theorem corollary_1_identical_asymptotic {p : ℕ} (hp : 1 ≤ p) (hp_even : Even p)
    (S₀ : (n : ℕ) → Set (EuclideanSpace ℝ (Fin n)))
    (hS_ne : ∀ n, 1 ≤ n → (S₀ n).Nonempty) (hS_sub : ∀ n, 1 ≤ n → S₀ n ⊆ unitSphere n)
    {L_l L : ℝ} {L_u : ℝ → ℝ}
    (ht_l : Tendsto (fun n ↦ xiL0Single p n (S₀ n)) atTop (𝓝 L_l))
    (ht : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹ *
      ∫ A, varphi p n (fun _ ↦ S₀ n) A ∂stdGaussianOn (Fin p → Fin n)) atTop (𝓝 L))
    (ht_u : ∀ c3 > 0, Tendsto (fun n ↦ xiU0 p n (S₀ n) c3) atTop (𝓝 (L_u c3))) :
    L_l ≤ L ∧ L ≤ sInf (L_u '' Set.Ioi 0) := by
  have h1 : L_l ≤ L := le_of_tendsto_of_tendsto ht_l ht <| by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (xiL0Single_le_expectation_varphi_le_xiU0 hp hp_even
      (hS_ne n hn) (hS_sub n hn) one_pos).1
  have h2 (c3 : ℝ) (hc3 : 0 < c3) : L ≤ L_u c3 := le_of_tendsto_of_tendsto ht (ht_u c3 hc3) <| by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact expectation_varphi_le_xiU0 hp (hS_ne n hn) (hS_sub n hn) hc3
  refine ⟨h1, le_csInf ⟨L_u 1, 1, one_pos, rfl⟩ ?_⟩
  rintro _ ⟨c3, hc3, rfl⟩
  exact h2 c3 hc3

/-! ### Corollary 2: Single-Partite Exponential-Moment Comparison (All `1 ≤ p`) -/

/-- Second equality in `(eq:cor2eq1)` (`multpartsph.tex:1252`) for `1 ≤ n`:
`xiL0SingleC3 p n S c3 = (√p / √n) * c3⁻¹ * log ∫ exp(c3 * ⨆ x ∈ S, singleSpinForm A x)`. -/
theorem xiL0SingleC3_eq_sup {p n : ℕ} (hn : 1 ≤ n)
    (S : Set (EuclideanSpace ℝ (Fin n))) (c3 : ℝ) :
    xiL0SingleC3 p n S c3 = (Real.sqrt p / Real.sqrt n) * c3⁻¹ *
      Real.log (∫ A, Real.exp (c3 * ⨆ x : ↥S, singleSpinForm A (x : EuclideanSpace ℝ (Fin n)))
        ∂stdGaussianOn (Fin p → Fin n)) := by
  have hsrn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  have hzeta (A : (Fin p → Fin n) → ℝ) :
      c3 * Real.sqrt n * zeta p n S A =
        c3 * ⨆ x : ↥S, singleSpinForm A (x : EuclideanSpace ℝ (Fin n)) := by
    rw [zeta_def]
    field_simp [hsrn]
  rw [xiL0SingleC3_def]
  simp_rw [hzeta]

/-- **Corollary 2** (`\label{cor:cor2}`, `(eq:cor2eq2)`, `multpartsph.tex:1245-1312`): for **all**
`1 ≤ p` (not only even `p`), `n : ℕ`, nonempty `S ⊆ unitSphere n`, and `0 < c3`,
`xiL0SingleC3 p n S c3 ≤ xiU0 p n S c3`. -/
theorem xiL0SingleC3_le_xiU0 {p n : ℕ} (hp : 1 ≤ p)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_ne : S.Nonempty) (hS_sub : S ⊆ unitSphere n)
    {c3 : ℝ} (hc3 : 0 < c3) :
    xiL0SingleC3 p n S c3 ≤ xiU0 p n S c3 := by
  by_cases hn0 : n = 0
  · subst hn0
    simp [xiL0SingleC3_def, xiU0_def]
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have : Nonempty ↥S := ⟨⟨hS_ne.some, hS_ne.some_mem⟩⟩
  let ι₁ := Option (Fin p → Fin n)
  let ι₂ := Fin n
  let s := Real.sqrt ((p : ℝ) - 1)
  let srp := Real.sqrt p
  have hsrp_pos : 0 < srp := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  let A : ↥S → ι₁ → ℝ := fun x a ↦ match a with
    | none => s
    | some idx => ∏ k : Fin p, (x : EuclideanSpace ℝ (Fin n)) (idx k)
  let B : ↥S → ι₂ → ℝ := fun x i ↦ srp * (x : EuclideanSpace ℝ (Fin n)) i
  have hA_cont (a : ι₁) : Continuous fun x : ↥S ↦ A x a := by
    cases a with
    | none => exact continuous_const
    | some idx =>
      exact continuous_finsetProd Finset.univ fun k _ ↦ continuous_euclid_coord (idx k)
  have hB_cont (i : ι₂) : Continuous fun x : ↥S ↦ B x i :=
    continuous_const.mul (continuous_euclid_coord i)
  let M := max (max 1 s) srp
  have hM_A (x : ↥S) (a : ι₁) : |A x a| ≤ M := by
    cases a with
    | none =>
      dsimp only [A]
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (le_max_right 1 s).trans (le_max_left _ srp)
    | some idx =>
      have h1 : |∏ k : Fin p, (x : EuclideanSpace ℝ (Fin n)) (idx k)| ≤ 1 := by
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦
          unitSphere_coord_abs_le_one (hS_sub x.2) (idx k)
      exact h1.trans ((le_max_left 1 s).trans (le_max_left _ srp))
  have hM_B (x : ↥S) (i : ι₂) : |B x i| ≤ M := by
    rw [abs_mul, abs_of_pos hsrp_pos]
    have h1 : srp * |(x : EuclideanSpace ℝ (Fin n)) i| ≤ srp := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (unitSphere_coord_abs_le_one (hS_sub x.2) i) hsrp_pos.le
    exact h1.trans (le_max_right _ srp)
  have hdot (x y : ↥S) :
      ∑ a : ι₁, A x a * A y a =
        (∑ i : Fin n, (x : EuclideanSpace ℝ (Fin n)) i * (y : EuclideanSpace ℝ (Fin n)) i) ^ p +
          ((p : ℝ) - 1) ∧
      ∑ i : ι₂, B x i * B y i =
        (p : ℝ) * ∑ i : Fin n,
          (x : EuclideanSpace ℝ (Fin n)) i * (y : EuclideanSpace ℝ (Fin n)) i := by
    have hsrp_sq : srp * srp = p := Real.mul_self_sqrt (Nat.cast_nonneg p)
    refine ⟨?_, ?_⟩
    · rw [Fintype.sum_option, add_comm]
      congr 1
      · simp_rw [A, ← Finset.prod_mul_distrib]
        rw [← Fintype.prod_sum fun (_ : Fin p) (i : Fin n) ↦
          (x : EuclideanSpace ℝ (Fin n)) i * (y : EuclideanSpace ℝ (Fin n)) i]
        simp [Finset.prod_const]
      · simp only [A, s]
        exact Real.mul_self_sqrt (sub_nonneg.mpr (by exact_mod_cast hp))
    · calc
        ∑ i : Fin n, B x i * B y i =
            ∑ i : Fin n, (srp * srp) *
              ((x : EuclideanSpace ℝ (Fin n)) i * (y : EuclideanSpace ℝ (Fin n)) i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [B]; ring
        _ = (p : ℝ) * ∑ i : Fin n,
              (x : EuclideanSpace ℝ (Fin n)) i * (y : EuclideanSpace ℝ (Fin n)) i := by
          rw [← Finset.mul_sum, hsrp_sq]
  have hdiag (x : ↥S) : ∑ i : ι₂, (B x i) ^ 2 = ∑ a : ι₁, (A x a) ^ 2 := by
    simp_rw [sq]
    have hxy := hdot x x
    have h1 : ∑ i : Fin n,
        (x : EuclideanSpace ℝ (Fin n)) i * (x : EuclideanSpace ℝ (Fin n)) i = 1 := by
      simp_rw [← sq]
      exact mem_unitSphere_iff_sum_sq.mp (hS_sub x.2)
    rw [hxy.1, hxy.2, h1, one_pow, mul_one]
    ring
  have hoff (x y : ↥S) (_ : x ≠ y) :
      ∑ i : ι₂, B x i * B y i ≤ ∑ a : ι₁, A x a * A y a := by
    have hxy := hdot x y
    rw [hxy.1, hxy.2]
    let d := ∑ i : Fin n, (x : EuclideanSpace ℝ (Fin n)) i * (y : EuclideanSpace ℝ (Fin n)) i
    have hd : |d| ≤ 1 := abs_inner_unitSphere_le_one (hS_sub x.2) (hS_sub y.2)
    simpa only [Finset.prod_const, Finset.card_fin, Finset.sum_const, nsmul_eq_mul] using
      prod_add_sub_one_ge_sum (fun _ : Fin p ↦ d) (fun _ ↦ hd)
  have hslep := slepian_integral_exp_mul_iSup_linear_pi B A hB_cont hA_cont hM_B hM_A
    hdiag hoff hc3.le
  let A_lin : ↥S → (Fin p → Fin n) → ℝ := fun x idx ↦ A x (some idx)
  have hA_lin_bdd (A' : (Fin p → Fin n) → ℝ) :
      BddAbove (Set.range fun x : ↥S ↦ ∑ idx, A_lin x idx * A' idx) :=
    bddAbove_range_linear_pi A_lin (fun x idx ↦ hM_A x (some idx)) A'
  have hlhs_eq :
      (∫ z : ι₁ → ℝ, Real.exp (c3 * ⨆ x : ↥S, ∑ a : ι₁, A x a * z a) ∂stdGaussianOn ι₁) =
        (∫ A' : (Fin p → Fin n) → ℝ,
          Real.exp (c3 * ⨆ x : ↥S, singleSpinForm A' (x : EuclideanSpace ℝ (Fin n)))
            ∂stdGaussianOn (Fin p → Fin n)) * Real.exp ((c3 * s) ^ 2 / 2) := by
    have hrew : (fun z : ι₁ → ℝ ↦ Real.exp (c3 * ⨆ x : ↥S, ∑ a : ι₁, A x a * z a)) =
        fun z : ι₁ → ℝ ↦ Real.exp (c3 * ((⨆ x : ↥S, singleSpinForm (fun idx ↦ z (some idx))
          (x : EuclideanSpace ℝ (Fin n))) + s * z none)) := by
      ext z
      congr 2
      have hsplit (x : ↥S) : (∑ a : ι₁, A x a * z a) =
          singleSpinForm (fun idx ↦ z (some idx)) (x : EuclideanSpace ℝ (Fin n)) +
            s * z none := by
        rw [Fintype.sum_option, add_comm]
        congr 1
        rw [singleSpinForm_def]
        refine Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _
      have hbdd_s : BddAbove (Set.range fun x : ↥S ↦
          singleSpinForm (fun idx ↦ z (some idx)) (x : EuclideanSpace ℝ (Fin n))) := by
        simpa only [singleSpinForm_def, mul_comm] using hA_lin_bdd (fun idx ↦ z (some idx))
      simp_rw [hsplit]
      exact iSup_add_const _ hbdd_s (s * z none)
    rw [hrew]
    exact integral_stdGaussianOn_option_exp_mul_add
      (fun A' ↦ ⨆ x : ↥S, singleSpinForm A' (x : EuclideanSpace ℝ (Fin n))) c3 s
  have hrhs_eq :
      (∫ g : ι₂ → ℝ, Real.exp (c3 * ⨆ x : ↥S, ∑ i : ι₂, B x i * g i) ∂stdGaussianOn ι₂) =
        ∫ g : ι₂ → ℝ, Real.exp (c3 * srp * ⨆ x : ↥S,
          ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i) ∂stdGaussianOn ι₂ := by
    have hsup (g : ι₂ → ℝ) :
        (c3 * ⨆ x : ↥S, ∑ i : ι₂, B x i * g i) =
          c3 * srp * ⨆ x : ↥S, ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i := by
      have hsum (x : ↥S) : (∑ i : ι₂, B x i * g i) =
          srp * ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [B]; ring
      simp_rw [hsum]
      rw [← Real.mul_iSup_of_nonneg hsrp_pos.le, ← mul_assoc]
    simp_rw [hsup]
  rw [hlhs_eq, hrhs_eq] at hslep
  have hpos_L : 0 < ∫ A' : (Fin p → Fin n) → ℝ,
      Real.exp (c3 * ⨆ x : ↥S, singleSpinForm A' (x : EuclideanSpace ℝ (Fin n)))
        ∂stdGaussianOn (Fin p → Fin n) := by
    have hfn :
        (fun A' : (Fin p → Fin n) → ℝ ↦
          ⨆ x : ↥S, singleSpinForm A' (x : EuclideanSpace ℝ (Fin n))) =
        fun A' ↦ ⨆ x : ↥S, ∑ idx, A_lin x idx * A' idx := by
      ext A'
      congr 1; ext x
      rw [singleSpinForm_def]
      refine Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _
    rw [show (fun A' : (Fin p → Fin n) → ℝ ↦
          Real.exp (c3 * ⨆ x : ↥S, singleSpinForm A' (x : EuclideanSpace ℝ (Fin n)))) =
        fun A' ↦ Real.exp (c3 * ⨆ x : ↥S, ∑ idx, A_lin x idx * A' idx) from
      funext fun A' ↦ congrArg (fun t ↦ Real.exp (c3 * t)) (congrFun hfn A')]
    exact integral_exp_mul_iSup_linear_pi_pos A_lin (fun idx ↦ hA_cont (some idx))
      (fun x idx ↦ hM_A x (some idx)) c3
  have hlog := Real.log_le_log (mul_pos hpos_L (Real.exp_pos _)) hslep
  rw [Real.log_mul hpos_L.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hs_sq : s ^ 2 = (p : ℝ) - 1 := by
    dsimp only [s]
    exact Real.sq_sqrt (sub_nonneg.mpr (by exact_mod_cast hp))
  have hmul : (c3 * s) ^ 2 / 2 = c3 ^ 2 / 2 * ((p : ℝ) - 1) := by
    rw [mul_pow, hs_sq]; ring
  rw [hmul] at hlog
  rw [xiL0SingleC3_eq_sup hn, xiU0_def]
  have hpref : 0 ≤ Real.sqrt p / Real.sqrt n :=
    div_nonneg hsrp_pos.le (Real.sqrt_nonneg n)
  have hdiv := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hc3.le)
  have heq_in : c3⁻¹ * (Real.log (∫ A' : (Fin p → Fin n) → ℝ,
      Real.exp (c3 * ⨆ x : ↥S, singleSpinForm A' (x : EuclideanSpace ℝ (Fin n)))
        ∂stdGaussianOn (Fin p → Fin n)) + c3 ^ 2 / 2 * ((p : ℝ) - 1)) =
      c3⁻¹ * Real.log (∫ A' : (Fin p → Fin n) → ℝ,
        Real.exp (c3 * ⨆ x : ↥S, singleSpinForm A' (x : EuclideanSpace ℝ (Fin n)))
          ∂stdGaussianOn (Fin p → Fin n)) + c3 / 2 * ((p : ℝ) - 1) := by
    field_simp [hc3.ne']
  have hbound : c3⁻¹ * Real.log (∫ A' : (Fin p → Fin n) → ℝ,
      Real.exp (c3 * ⨆ x : ↥S, singleSpinForm A' (x : EuclideanSpace ℝ (Fin n)))
        ∂stdGaussianOn (Fin p → Fin n)) ≤
      -(c3 / 2) * ((p : ℝ) - 1) + c3⁻¹ * Real.log (∫ g : ι₂ → ℝ,
        Real.exp (c3 * srp * ⨆ x : ↥S, ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i)
        ∂stdGaussianOn ι₂) := by
    linarith [hdiv, heq_in]
  rw [mul_assoc (Real.sqrt p / Real.sqrt n)]
  exact mul_le_mul_of_nonneg_left hbound hpref

/-- Scaled log-MGF upper bound from `Corollary 2` (`(eq:ldpeq3)` and `(eq:ldpeq21)`) by setting
`c_3 ↦ c_3 √n`: for `1 ≤ p`, `1 ≤ n`, `S.Nonempty`, `S ⊆ unitSphere n`, and `0 < c3`,
`(1 / n) log E[exp (c3 n zeta)] ≤ -(c3^2 / 2)(p - 1) + (1 / n) log E[exp (c3 √(n p) max g^T x)]`.
-/
theorem log_integral_exp_n_zeta_le {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_ne : S.Nonempty) (hS_sub : S ⊆ unitSphere n)
    {c3 : ℝ} (hc3 : 0 < c3) :
    (n : ℝ)⁻¹ * Real.log (∫ A, Real.exp (c3 * (n : ℝ) * zeta p n S A)
        ∂stdGaussianOn (Fin p → Fin n)) ≤
      -(c3 ^ 2 / 2) * ((p : ℝ) - 1) +
        (n : ℝ)⁻¹ * Real.log (∫ g : Fin n → ℝ,
          Real.exp (c3 * Real.sqrt n * Real.sqrt p *
            ⨆ x : ↥S, ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i)
          ∂stdGaussianOn (Fin n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsrn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsrp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hc3' : 0 < c3 * Real.sqrt n := mul_pos hc3 hsrn_pos
  have hcor := xiL0SingleC3_le_xiU0 hp hS_ne hS_sub hc3'
  rw [xiL0SingleC3_def, xiU0_def] at hcor
  have hpref : 0 < Real.sqrt p / Real.sqrt n := div_pos hsrp_pos hsrn_pos
  have h1 : (c3 * Real.sqrt n)⁻¹ * Real.log (∫ A,
      Real.exp (c3 * Real.sqrt n * Real.sqrt n * zeta p n S A)
        ∂stdGaussianOn (Fin p → Fin n)) ≤
      -(c3 * Real.sqrt n / 2) * ((p : ℝ) - 1) + (c3 * Real.sqrt n)⁻¹ *
        Real.log (∫ g : Fin n → ℝ, Real.exp (c3 * Real.sqrt n * Real.sqrt p *
          ⨆ x : ↥S, ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i)
          ∂stdGaussianOn (Fin n)) := by
    rw [mul_assoc (Real.sqrt p / Real.sqrt n)] at hcor
    exact le_of_mul_le_mul_left hcor hpref
  have hsrn_sq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
  have hmul := mul_le_mul_of_nonneg_left h1 (div_pos hc3 hsrn_pos).le
  have hexp_eq : c3 * Real.sqrt n * Real.sqrt n = c3 * (n : ℝ) := by
    rw [mul_assoc, hsrn_sq]
  rw [hexp_eq] at hmul
  calc
    (n : ℝ)⁻¹ * Real.log (∫ A, Real.exp (c3 * (n : ℝ) * zeta p n S A)
        ∂stdGaussianOn (Fin p → Fin n)) =
        (c3 / Real.sqrt n) * ((c3 * Real.sqrt n)⁻¹ *
          Real.log (∫ A, Real.exp (c3 * (n : ℝ) * zeta p n S A)
            ∂stdGaussianOn (Fin p → Fin n))) := by
      field_simp [hc3.ne', hsrn_pos.ne']
      rw [Real.sq_sqrt hn_pos.le]
      ring
    _ ≤ (c3 / Real.sqrt n) * (-(c3 * Real.sqrt n / 2) * ((p : ℝ) - 1) +
          (c3 * Real.sqrt n)⁻¹ * Real.log (∫ g : Fin n → ℝ,
            Real.exp (c3 * Real.sqrt n * Real.sqrt p * ⨆ x : ↥S,
              ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i)
            ∂stdGaussianOn (Fin n))) := hmul
    _ = -(c3 ^ 2 / 2) * ((p : ℝ) - 1) +
          (n : ℝ)⁻¹ * Real.log (∫ g : Fin n → ℝ,
            Real.exp (c3 * Real.sqrt n * Real.sqrt p * ⨆ x : ↥S,
              ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i)
            ∂stdGaussianOn (Fin n)) := by
      field_simp [hc3.ne', hsrn_pos.ne']
      rw [Real.sq_sqrt hn_pos.le]
      ring

/-! ### Corollary 3: Exact Multipartite GSE When Single-Partite Achieves Second Partial Lifting -/

/-- **Corollary 3** (`\label{cor:cor3}`, `(eq:cor3eq1)`–`(eq:cor3eq2)`, `multpartsph.tex:1942`):
for `1 ≤ p` with `Even p`, if identical spin sets `S n ⊆ unitSphere n` have single-partite ground
state energy `u_sp` equal to the second-partial-lifting (`2-spl RDT`, `c3 ↦ c3 √n`) upper bound
`inf_{c3 > 0} lim_{n → ∞} (√p)⁻¹ xiU0(p; S n, n, c3 √n)`, then the multipartite ground state
energy equals `√p * u_sp`.

Note: `(eq:cor3eq2)` in `multpartsph.tex:1953` prints `GSE(pSP(\bcS))` as a typographical slip for
`GSE(pMP(\bcS))`; the theorem states the intended multipartite identity. -/
theorem corollary_3_multipartite_gse {p : ℕ} (hp : 1 ≤ p) (hp_even : Even p)
    (S : (n : ℕ) → Set (EuclideanSpace ℝ (Fin n)))
    (hS_ne : ∀ n, 1 ≤ n → (S n).Nonempty) (hS_sub : ∀ n, 1 ≤ n → S n ⊆ unitSphere n)
    {u_sp : ℝ}
    (hSP : Tendsto (fun n ↦ ∫ A, zeta p n (S n) A ∂stdGaussianOn (Fin p → Fin n))
      atTop (𝓝 u_sp))
    (h2L : ∀ ε > 0, ∃ c3 > 0, ∃ L_u : ℝ,
      Tendsto (fun n ↦ (Real.sqrt p)⁻¹ * xiU0 p n (S n) (c3 * Real.sqrt n)) atTop (𝓝 L_u) ∧
        L_u ≤ u_sp + ε) :
    Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹ *
      ∫ A, varphi p n (fun _ ↦ S n) A ∂stdGaussianOn (Fin p → Fin n))
      atTop (𝓝 (Real.sqrt p * u_sp)) := by
  have hsrp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨c3, hc3, L_u, hLu_tend, hLu_le⟩ := h2L (ε / (2 * Real.sqrt p)) (by positivity)
  have ht_low : Tendsto (fun n ↦ xiL0Single p n (S n)) atTop (𝓝 (Real.sqrt p * u_sp)) := by
    have ht1 := hSP.const_mul (Real.sqrt p)
    refine ht1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (xiL0Single_eq_sqrt_mul_expectation_zeta hn (S n)).symm
  have ht_high :
      Tendsto (fun n ↦ xiU0 p n (S n) (c3 * Real.sqrt n)) atTop (𝓝 (Real.sqrt p * L_u)) := by
    have ht1 := hLu_tend.const_mul (Real.sqrt p)
    refine ht1.congr' ?_
    filter_upwards with n
    field_simp [hsrp_pos.ne']
  rw [Metric.tendsto_atTop] at ht_low ht_high
  obtain ⟨N1, hN1⟩ := ht_low (ε / 2) (by linarith)
  obtain ⟨N2, hN2⟩ := ht_high (ε / 2) (by linarith)
  refine ⟨max 1 (max N1 N2), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hsrn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hlow := hN1 n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
  have hhigh := hN2 n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hsand := xiL0Single_le_expectation_varphi_le_xiU0 hp hp_even (hS_ne n hn1) (hS_sub n hn1)
    (mul_pos hc3 hsrn_pos)
  have hdiff_u : Real.sqrt p * L_u - Real.sqrt p * u_sp ≤ ε / 2 := by
    calc
      Real.sqrt p * L_u - Real.sqrt p * u_sp = Real.sqrt p * (L_u - u_sp) := by ring
      _ ≤ Real.sqrt p * (ε / (2 * Real.sqrt p)) :=
        mul_le_mul_of_nonneg_left (by linarith) hsrp_pos.le
      _ = ε / 2 := by field_simp [hsrp_pos.ne']
  rw [Real.dist_eq, abs_lt] at hlow hhigh ⊢
  refine ⟨by linarith [hsand.1], by linarith [hsand.2]⟩

end Papers.arxiv_2509_05916
