module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lulu Fang, Carlos Gustavo Moreira, Zhichao
   Wang, Yiwei Zhang, "On fast Lyapunov spectra for Markov-Rényi maps", arXiv:2506.16291v1,
   https://arxiv.org/abs/2506.16291v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16291.ClassicalSpectrumDefs
public import Papers.arxiv_2506_16291.Cylinders
public import Papers.arxiv_2506_16291.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Subadditive
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Geometric Pressure and Distortion Estimates for Markov-Rényi Maps

Properties of the geometric partition sums `Z_n(t)` and geometric pressure `P(t)` for a
Markov-Rényi map `M`, supporting the classical Lyapunov spectrum characterization (Theorem 1.5,
`MR_FMWZ.tex:184-217`, citing Iommi 2010, Section 3 & Theorem 4.1).
-/

@[expose] public section

namespace Papers.arxiv_2506_16291

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace MarkovRenyiMap

/-! ### Section 1: Mean-value cylinder derivatives and tempered distortion -/

private lemma deriv_iterate_eq_branchComp {M : MarkovRenyiMap} {n : ℕ}
    {w : Fin n → ℕ+} {x : ℝ} (hx : x ∈ M.cylinder w) :
    deriv (M.toFun^[n]) x = deriv (M.branchComp w) x :=
  ((M.iterate_eqOn_branchComp w).eventuallyEq_of_mem
    ((M.isOpen_cylinder w).mem_nhds hx)).deriv_eq

private lemma abs_deriv_iterate_bounds {M : MarkovRenyiMap} {n : ℕ} (hn : 1 ≤ n)
    {w : Fin n → ℕ+} {x : ℝ} (hx : x ∈ M.cylinder w) :
    M.C⁻¹ ^ n * (∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ M.γ ≤ |deriv (M.toFun^[n]) x| ∧
      |deriv (M.toFun^[n]) x| ≤ M.C ^ n * (∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ M.γ := by
  rw [M.deriv_iterate_eq_branchComp hx]
  exact M.deriv_branchComp_bounds hn w (Ioo_subset_Icc_self (M.cylinder_eq_Ioo hn w ▸ hx))

private lemma abs_deriv_iterate_pos {M : MarkovRenyiMap} {n : ℕ}
    {w : Fin n → ℕ+} {x : ℝ} (hx : x ∈ M.cylinder w) : 0 < |deriv (M.toFun^[n]) x| := by
  cases n with
  | zero => simp
  | succ m =>
    have hP : 0 < (∏ j : Fin (m + 1), ((w j : ℕ) : ℝ)) ^ M.γ :=
      Real.rpow_pos_of_pos (Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (w j).pos) M.γ
    exact lt_of_lt_of_le (mul_pos (pow_pos (inv_pos.mpr (zero_lt_one.trans M.hC)) _) hP)
      (M.abs_deriv_iterate_bounds (Nat.succ_pos m) hx).1

private lemma deriv_iterate_add {M : MarkovRenyiMap} {m n : ℕ}
    {u : Fin m → ℕ+} {v : Fin n → ℕ+} {x : ℝ}
    (hxu : x ∈ M.cylinder u) (hxv : (M.toFun^[m]) x ∈ M.cylinder v) :
    deriv (M.toFun^[m + n]) x = deriv (M.toFun^[m]) x * deriv (M.toFun^[n]) ((M.toFun^[m]) x) := by
  have hdm := ((M.contDiffOn_iterate_cylinder u).differentiableOn one_ne_zero).differentiableAt
    ((M.isOpen_cylinder u).mem_nhds hxu)
  have hdn := ((M.contDiffOn_iterate_cylinder v).differentiableOn one_ne_zero).differentiableAt
    ((M.isOpen_cylinder v).mem_nhds hxv)
  rw [Nat.add_comm m n, Function.iterate_add, deriv_comp x hdn hdm, mul_comm]

/-- Mean-value theorem on an order-`n` cylinder `I_n(w)` (`n ≥ 1`): there exists `ξ ∈ I_n(w)`
such that `|(T^n)'(ξ)| = diam(I_n(w))⁻¹`. -/
theorem exists_deriv_eq_inv_diam_cylinder {M : MarkovRenyiMap} {n : ℕ} (hn : 1 ≤ n)
    (w : Fin n → ℕ+) :
    ∃ ξ ∈ M.cylinder w, |deriv (M.toFun^[n]) ξ| = (Metric.diam (M.cylinder w))⁻¹ := by
  set a := M.cylLeft w; set b := M.cylRight w
  have hab : a < b := M.cylLeft_lt_cylRight hn w
  obtain ⟨_, _, hIcc_sub, hc1⟩ := M.exists_isOpen_contDiffOn_branchComp hn w
  obtain ⟨ξ, hξ_Ioo, hslope⟩ := exists_deriv_eq_slope (M.branchComp w) hab
    (hc1.continuousOn.mono hIcc_sub)
    ((hc1.differentiableOn one_ne_zero).mono (Ioo_subset_Icc_self.trans hIcc_sub))
  have ha_mem := left_mem_Icc.mpr hab.le; have hb_mem := right_mem_Icc.mpr hab.le
  have hbij := M.branchComp_bijOn_Icc hn w
  have hend : ∀ z ∈ Icc a b, z ∉ Ioo a b → M.branchComp w z = 0 ∨ M.branchComp w z = 1 :=
    fun z hz hz_not ↦ (eq_or_lt_of_le (hbij.mapsTo hz).1).imp Eq.symm fun h0 ↦
      le_antisymm (hbij.mapsTo hz).2 (not_lt.mp fun h1 ↦ by
        have himg : M.branchComp w z ∈ M.branchComp w '' Ioo a b := by
          rw [M.image_branchComp_Ioo hn w]; exact ⟨h0, h1⟩
        obtain ⟨y, hy, hfy⟩ := himg
        exact hz_not ((hbij.injOn (Ioo_subset_Icc_self hy) hz hfy) ▸ hy))
  have hab_ne : M.branchComp w a ≠ M.branchComp w b := fun h ↦ hab.ne (hbij.injOn ha_mem hb_mem h)
  have habs_end : |M.branchComp w b - M.branchComp w a| = 1 := by
    rcases hend a ha_mem (fun h ↦ h.1.ne rfl) with ha0 | ha1 <;>
      rcases hend b hb_mem (fun h ↦ h.2.ne rfl) with hb0 | hb1
    · exact absurd (ha0.trans hb0.symm) hab_ne
    · rw [ha0, hb1]; norm_num
    · rw [ha1, hb0]; norm_num
    · exact absurd (ha1.trans hb1.symm) hab_ne
  have hξ_cyl : ξ ∈ M.cylinder w := (M.cylinder_eq_Ioo hn w).symm ▸ hξ_Ioo
  refine ⟨ξ, hξ_cyl, ?_⟩
  rw [M.deriv_iterate_eq_branchComp hξ_cyl, hslope, abs_div, habs_end,
    abs_of_pos (sub_pos.mpr hab), one_div, M.diam_cylinder_eq hn w]

/-- Under tempered distortion, `|log |(T^n)'(x)| - log |(T^n)'(y)|| ≤ n * ρ n` for all
`x, y ∈ I_n(w)`. -/
theorem abs_log_deriv_sub_le_of_hasTemperedDistortion {M : MarkovRenyiMap} {ρ : ℕ → ℝ}
    (hdist : ∀ (n : ℕ) (w : Fin n → ℕ+) (x y : ℝ),
      x ∈ M.cylinder w → y ∈ M.cylinder w →
      |deriv (M.toFun^[n]) x| / |deriv (M.toFun^[n]) y| ≤ Real.exp ((n : ℝ) * ρ n))
    {n : ℕ} {w : Fin n → ℕ+} {x y : ℝ} (hx : x ∈ M.cylinder w) (hy : y ∈ M.cylinder w) :
    |Real.log (|deriv (M.toFun^[n]) x|) - Real.log (|deriv (M.toFun^[n]) y|)| ≤
      (n : ℝ) * ρ n := by
  have hdx := M.abs_deriv_iterate_pos hx; have hdy := M.abs_deriv_iterate_pos hy
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · rw [← Real.log_div hdx.ne' hdy.ne']
    exact (Real.log_le_log (div_pos hdx hdy) (hdist n w x y hx hy)).trans_eq (Real.log_exp _)
  · rw [← Real.log_div hdy.ne' hdx.ne']
    exact (Real.log_le_log (div_pos hdy hdx) (hdist n w y x hy hx)).trans_eq (Real.log_exp _)

/-- Under tempered distortion, `|log |(T^n)'(x)| + log diam(I_n(w))| ≤ n * ρ n` for `n ≥ 1`
and `x ∈ I_n(w)`. -/
theorem abs_log_deriv_add_log_diam_le {M : MarkovRenyiMap} {ρ : ℕ → ℝ}
    (hdist : ∀ (n : ℕ) (w : Fin n → ℕ+) (x y : ℝ),
      x ∈ M.cylinder w → y ∈ M.cylinder w →
      |deriv (M.toFun^[n]) x| / |deriv (M.toFun^[n]) y| ≤ Real.exp ((n : ℝ) * ρ n))
    {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ+} {x : ℝ} (hx : x ∈ M.cylinder w) :
    |Real.log (|deriv (M.toFun^[n]) x|) + Real.log (Metric.diam (M.cylinder w))| ≤
      (n : ℝ) * ρ n := by
  obtain ⟨ξ, hξ_cyl, hξ_deriv⟩ := M.exists_deriv_eq_inv_diam_cylinder hn w
  have h := M.abs_log_deriv_sub_le_of_hasTemperedDistortion hdist hx hξ_cyl
  rwa [hξ_deriv, Real.log_inv, sub_neg_eq_add] at h

/-- Concatenation formula for cylinders: `I_{m+n}(u ++ v) = I_m(u) ∩ T^{-m}(I_n(v))`. -/
theorem cylinder_append_eq {M : MarkovRenyiMap} {m n : ℕ} (u : Fin m → ℕ+) (v : Fin n → ℕ+) :
    M.cylinder (Fin.append u v) = M.cylinder u ∩ (M.toFun^[m]) ⁻¹' M.cylinder v := by
  ext x; simp only [mem_cylinder_iff, mem_inter_iff, mem_preimage]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨hu, hv⟩ ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)⟩
  · simpa only [Fin.append_left, Fin.val_castAdd] using h (Fin.castAdd n i)
  · have hj := h (Fin.natAdd m j)
    rwa [Fin.append_right, Fin.val_natAdd, add_comm m j.1, Function.iterate_add_apply] at hj
  · simpa only [Fin.append_left, Fin.val_castAdd] using hu i
  · simpa only [Fin.append_right, Fin.val_natAdd, add_comm m j.1,
      Function.iterate_add_apply] using hv j

private lemma le_exp_mul_of_abs_log_sub {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : |Real.log a - Real.log b| ≤ c) : a ≤ Real.exp c * b := by
  have hexp := Real.exp_le_exp.mpr (show Real.log a ≤ c + Real.log b by linarith [(abs_le.mp h).2])
  rwa [Real.exp_add, Real.exp_log ha, Real.exp_log hb] at hexp

/-- Quasi-multiplicativity of cylinder diameters under tempered distortion. -/
theorem diam_cylinder_append_bounds {M : MarkovRenyiMap} {ρ : ℕ → ℝ}
    (hdist : ∀ (n : ℕ) (w : Fin n → ℕ+) (x y : ℝ),
      x ∈ M.cylinder w → y ∈ M.cylinder w →
      |deriv (M.toFun^[n]) x| / |deriv (M.toFun^[n]) y| ≤ Real.exp ((n : ℝ) * ρ n))
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (u : Fin m → ℕ+) (v : Fin n → ℕ+) :
    Real.exp (-((m : ℝ) * ρ m + (n : ℝ) * ρ n)) *
        (Metric.diam (M.cylinder u) * Metric.diam (M.cylinder v)) ≤
      Metric.diam (M.cylinder (Fin.append u v)) ∧
    Metric.diam (M.cylinder (Fin.append u v)) ≤
      Real.exp ((m : ℝ) * ρ m + (n : ℝ) * ρ n) *
        (Metric.diam (M.cylinder u) * Metric.diam (M.cylinder v)) := by
  have hmn : 1 ≤ m + n := by omega
  obtain ⟨ξ, hξ_uv, hξ_deriv⟩ := M.exists_deriv_eq_inv_diam_cylinder hmn (Fin.append u v)
  obtain ⟨hξ_u, hξ_v⟩ : ξ ∈ M.cylinder u ∧ (M.toFun^[m]) ξ ∈ M.cylinder v := by
    simpa only [M.cylinder_append_eq u v, mem_inter_iff, mem_preimage] using hξ_uv
  have hdu := M.diam_cylinder_pos hm u; have hdv := M.diam_cylinder_pos hn v
  have hduv := M.diam_cylinder_pos hmn (Fin.append u v)
  have hlog_uv : Real.log (Metric.diam (M.cylinder (Fin.append u v))) =
      -(Real.log (|deriv (M.toFun^[m]) ξ|) +
        Real.log (|deriv (M.toFun^[n]) ((M.toFun^[m]) ξ)|)) := by
    rw [← neg_neg (Real.log (Metric.diam (M.cylinder (Fin.append u v)))), ← Real.log_inv,
      ← hξ_deriv, M.deriv_iterate_add hξ_u hξ_v, abs_mul,
      Real.log_mul (M.abs_deriv_iterate_pos hξ_u).ne' (M.abs_deriv_iterate_pos hξ_v).ne']
  have habs_diff : |Real.log (Metric.diam (M.cylinder (Fin.append u v))) -
      Real.log (Metric.diam (M.cylinder u) * Metric.diam (M.cylinder v))| ≤
      (m : ℝ) * ρ m + (n : ℝ) * ρ n := by
    rw [hlog_uv, Real.log_mul hdu.ne' hdv.ne',
      show -(Real.log |deriv (M.toFun^[m]) ξ| + Real.log |deriv (M.toFun^[n]) ((M.toFun^[m]) ξ)|) -
        (Real.log (Metric.diam (M.cylinder u)) + Real.log (Metric.diam (M.cylinder v))) =
        -((Real.log |deriv (M.toFun^[m]) ξ| + Real.log (Metric.diam (M.cylinder u))) +
          (Real.log |deriv (M.toFun^[n]) ((M.toFun^[m]) ξ)| +
            Real.log (Metric.diam (M.cylinder v)))) by ring, abs_neg]
    exact (abs_add_le _ _).trans (add_le_add
      (M.abs_log_deriv_add_log_diam_le hdist hm hξ_u)
      (M.abs_log_deriv_add_log_diam_le hdist hn hξ_v))
  refine ⟨?_, le_exp_mul_of_abs_log_sub hduv (mul_pos hdu hdv) habs_diff⟩
  set E := (m : ℝ) * ρ m + (n : ℝ) * ρ n
  have h2 := le_exp_mul_of_abs_log_sub (c := E) (mul_pos hdu hdv) hduv (by
    rw [abs_sub_comm]; exact habs_diff)
  calc Real.exp (-E) * (Metric.diam (M.cylinder u) * Metric.diam (M.cylinder v))
      ≤ Real.exp (-E) * (Real.exp E * Metric.diam (M.cylinder (Fin.append u v))) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = Metric.diam (M.cylinder (Fin.append u v)) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-! ### Section 2: Geometric partition sums `Z_n(t)` -/

private noncomputable def wordSup (M : MarkovRenyiMap) (t : ℝ) {n : ℕ}
    (w : Fin n → ℕ+) : ℝ≥0∞ :=
  ⨆ x ∈ M.cylinder w, ENNReal.ofReal (|deriv (M.toFun^[n]) x| ^ (-t))

private lemma le_wordSup {M : MarkovRenyiMap} (t : ℝ) {n : ℕ} {w : Fin n → ℕ+} {x : ℝ}
    (hx : x ∈ M.cylinder w) : ENNReal.ofReal (|deriv (M.toFun^[n]) x| ^ (-t)) ≤ M.wordSup t w :=
  le_biSup (fun y ↦ ENNReal.ofReal (|deriv (M.toFun^[n]) y| ^ (-t))) hx

/-- The order-`n` geometric partition sum `Z_n(t)` is strictly positive for all `t` and `n`. -/
theorem geometricPartitionSum_pos (M : MarkovRenyiMap) (t : ℝ) (n : ℕ) :
    0 < M.geometricPartitionSum t n := by
  let w₀ : Fin n → ℕ+ := fun _ ↦ 1
  obtain ⟨x₀, hx₀⟩ := M.cylinder_nonempty w₀
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos
    (M.abs_deriv_iterate_pos hx₀) (-t))) ((M.le_wordSup t hx₀).trans (le_tsum (M.wordSup t) w₀))

/-- Submultiplicativity of the geometric partition sums: `Z_{m+n}(t) ≤ Z_m(t) * Z_n(t)`. -/
theorem geometricPartitionSum_add_le (M : MarkovRenyiMap) (t : ℝ) (m n : ℕ) :
    M.geometricPartitionSum t (m + n) ≤
      M.geometricPartitionSum t m * M.geometricPartitionSum t n := by
  let e : (Fin m → ℕ+) × (Fin n → ℕ+) ≃ (Fin (m + n) → ℕ+) :=
    { toFun := fun p ↦ Fin.append p.1 p.2,
      invFun := fun w ↦ (fun i ↦ w (Fin.castAdd n i), fun j ↦ w (Fin.natAdd m j)),
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp),
      right_inv := fun w ↦ by ext k; cases k using Fin.addCases <;> simp }
  have hterm : ∀ u : Fin m → ℕ+, ∀ v : Fin n → ℕ+,
      M.wordSup t (Fin.append u v) ≤ M.wordSup t u * M.wordSup t v := fun u v ↦
    iSup₂_le fun x hx ↦ by
      obtain ⟨hxu, hxv⟩ : x ∈ M.cylinder u ∧ (M.toFun^[m]) x ∈ M.cylinder v := by
        simpa only [M.cylinder_append_eq u v, mem_inter_iff, mem_preimage] using hx
      rw [M.deriv_iterate_add hxu hxv, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
        ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
      exact mul_le_mul' (M.le_wordSup t hxu) (M.le_wordSup t hxv)
  change (∑' w : Fin (m + n) → ℕ+, M.wordSup t w) ≤
    (∑' u : Fin m → ℕ+, M.wordSup t u) * (∑' v : Fin n → ℕ+, M.wordSup t v)
  rw [← e.tsum_eq]
  calc ∑' p : (Fin m → ℕ+) × (Fin n → ℕ+), M.wordSup t (e p)
      ≤ ∑' p : (Fin m → ℕ+) × (Fin n → ℕ+), M.wordSup t p.1 * M.wordSup t p.2 :=
        tsum_le_tsum fun p ↦ hterm p.1 p.2
    _ = (∑' u : Fin m → ℕ+, M.wordSup t u) * (∑' v : Fin n → ℕ+, M.wordSup t v) := by
        rw [tsum_prod']; simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

private lemma summable_pnat_rpow_inv {p : ℝ} (hp : 1 < p) :
    Summable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ (-p) :=
  ((Real.summable_nat_rpow_inv.mpr hp).comp_injective PNat.coe_injective).congr fun _ ↦
    (Real.rpow_neg (Nat.cast_nonneg _) p).symm

private lemma tsum_fin_pnat_prod_rpow_ennreal_eq (n : ℕ) (p : ℝ) :
    (∑' w : Fin n → ℕ+, ENNReal.ofReal ((∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ (-p))) =
      (∑' k : ℕ+, ENNReal.ofReal (((k : ℕ) : ℝ) ^ (-p))) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e : (Fin n → ℕ+) × ℕ+ ≃ (Fin (n + 1) → ℕ+) :=
      { toFun := fun q ↦ Fin.snoc q.1 q.2, invFun := fun w ↦ (Fin.init w, w (Fin.last n)),
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp),
        right_inv := fun w ↦ Fin.snoc_init_self w }
    rw [← e.tsum_eq, tsum_prod']
    have hterm : ∀ (w : Fin n → ℕ+) (k : ℕ+),
        ENNReal.ofReal ((∏ j : Fin (n + 1), (((e (w, k)) j : ℕ) : ℝ)) ^ (-p)) =
          ENNReal.ofReal ((∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ (-p)) *
            ENNReal.ofReal (((k : ℕ) : ℝ) ^ (-p)) := fun w k ↦ by
      have hP : 0 ≤ ∏ j : Fin n, ((w j : ℕ) : ℝ) := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hprod : (∏ j : Fin (n + 1), (((e (w, k)) j : ℕ) : ℝ)) =
          (∏ j : Fin n, ((w j : ℕ) : ℝ)) * ((k : ℕ) : ℝ) := by
        rw [Fin.prod_univ_castSucc]; simp [e, Fin.snoc_castSucc, Fin.snoc_last]
      rw [hprod, Real.mul_rpow hP (Nat.cast_nonneg _), ENNReal.ofReal_mul (Real.rpow_nonneg hP _)]
    simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ih, pow_succ]

private lemma tsum_pnat_inv_eq_top : (∑' k : ℕ+, ENNReal.ofReal (((k : ℕ) : ℝ)⁻¹)) = ⊤ := by
  by_contra hne
  set S := (∑' k : ℕ+, ENNReal.ofReal (((k : ℕ) : ℝ)⁻¹)).toReal
  obtain ⟨N, hN⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop S).exists
  let f : ℕ → ℕ+ := fun i ↦ ⟨i + 1, Nat.succ_pos i⟩
  have hf_inj : Function.Injective f := fun a b h ↦ by simpa [f] using congrArg PNat.val h
  have hle : ENNReal.ofReal (∑ i ∈ Finset.range N, (1 / (i + 1 : ℝ))) ≤ ENNReal.ofReal S := by
    rw [ENNReal.ofReal_toReal hne, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    calc ∑ i ∈ Finset.range N, ENNReal.ofReal (1 / (i + 1 : ℝ))
        = ∑ k ∈ (Finset.range N).image f, ENNReal.ofReal (((k : ℕ) : ℝ)⁻¹) := by
          rw [Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp [f, one_div]
      _ ≤ ∑' k : ℕ+, ENNReal.ofReal (((k : ℕ) : ℝ)⁻¹) := sum_le_tsum _
  linarith [(ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle]

private lemma rpow_neg_abs_deriv_bounds {M : MarkovRenyiMap} {n : ℕ} (hn : 1 ≤ n)
    {w : Fin n → ℕ+} {x : ℝ} (hx : x ∈ M.cylinder w) {t : ℝ} (ht : 0 ≤ t) :
    (M.C ^ n) ^ (-t) * (∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ (-(t * M.γ)) ≤
      |deriv (M.toFun^[n]) x| ^ (-t) ∧
    |deriv (M.toFun^[n]) x| ^ (-t) ≤
      (M.C ^ n) ^ t * (∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ (-(t * M.γ)) := by
  have hC_pos := zero_lt_one.trans M.hC
  obtain ⟨hlo, hhi⟩ := M.abs_deriv_iterate_bounds hn hx
  have hP_pos : 0 < ∏ j : Fin n, ((w j : ℕ) : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (w j).pos
  refine ⟨?_, ?_⟩
  · have h1 := Real.rpow_le_rpow_of_nonpos (M.abs_deriv_iterate_pos hx) hhi (neg_nonpos.mpr ht)
    rwa [Real.mul_rpow (pow_pos hC_pos n).le (Real.rpow_nonneg hP_pos.le _),
      ← Real.rpow_mul hP_pos.le, show M.γ * -t = -(t * M.γ) by ring] at h1
  · have h1 := Real.rpow_le_rpow_of_nonpos
      (mul_pos (pow_pos (inv_pos.mpr hC_pos) n) (Real.rpow_pos_of_pos hP_pos M.γ))
      hlo (neg_nonpos.mpr ht)
    rwa [Real.mul_rpow (pow_pos (inv_pos.mpr hC_pos) _).le (Real.rpow_nonneg hP_pos.le _),
      inv_pow, Real.inv_rpow (pow_pos hC_pos _).le, ← Real.rpow_neg (pow_pos hC_pos _).le,
      neg_neg, ← Real.rpow_mul hP_pos.le, show M.γ * -t = -(t * M.γ) by ring] at h1

/-- For `t ≤ 1 / γ` and `n ≥ 1`, the geometric partition sum `Z_n(t)` diverges to `⊤`. -/
theorem geometricPartitionSum_eq_top_of_le (M : MarkovRenyiMap) {t : ℝ} (ht : t ≤ 1 / M.γ)
    {n : ℕ} (hn : 1 ≤ n) : M.geometricPartitionSum t n = ⊤ := by
  have hγ_pos := zero_lt_one.trans M.hγ; have hC_pos := zero_lt_one.trans M.hC
  let j₀ : Fin n := ⟨0, hn⟩
  let wSeq : ℕ+ → (Fin n → ℕ+) := fun k j ↦ if j = j₀ then k else 1
  have hwSeq_inj : Function.Injective wSeq := fun k₁ k₂ h ↦ by simpa [wSeq] using congrFun h j₀
  have hwSeq_prod : ∀ k : ℕ+, (∏ j : Fin n, ((wSeq k j : ℕ) : ℝ)) = ((k : ℕ) : ℝ) := fun k ↦ by
    rw [Finset.prod_eq_single j₀ (fun _ _ hj ↦ by simp [wSeq, hj])
      (fun h ↦ absurd (Finset.mem_univ j₀) h)]; simp [wSeq]
  let c : ℝ := min ((M.C ^ n) ^ (-t)) ((M.C⁻¹ ^ n) ^ (-t))
  have hc_pos : 0 < c := lt_min (Real.rpow_pos_of_pos (pow_pos hC_pos n) (-t))
    (Real.rpow_pos_of_pos (pow_pos (inv_pos.mpr hC_pos) n) (-t))
  have hterm : ∀ k : ℕ+, ENNReal.ofReal c * ENNReal.ofReal (((k : ℕ) : ℝ)⁻¹) ≤
      M.wordSup t (wSeq k) := fun k ↦ by
    obtain ⟨x, hx⟩ := M.cylinder_nonempty (wSeq k)
    have hk_pos : (0 : ℝ) < ((k : ℕ) : ℝ) := Nat.cast_pos.mpr k.pos
    have hk_ge1 : (1 : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
    have hle_rpow : c * ((k : ℕ) : ℝ)⁻¹ ≤ |deriv (M.toFun^[n]) x| ^ (-t) := by
      rcases le_or_gt 0 t with ht0 | ht0
      · have hrpow_k : ((k : ℕ) : ℝ)⁻¹ ≤ ((k : ℕ) : ℝ) ^ (-(t * M.γ)) := by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hk_ge1 (by nlinarith [(le_div_iff₀ hγ_pos).mp ht])
        have h1 := (M.rpow_neg_abs_deriv_bounds hn hx ht0).1
        rw [hwSeq_prod k] at h1
        exact (mul_le_mul (min_le_left _ _) hrpow_k (inv_nonneg.mpr hk_pos.le)
          (Real.rpow_pos_of_pos (pow_pos hC_pos n) (-t)).le).trans h1
      · obtain ⟨hlo, _⟩ := M.abs_deriv_iterate_bounds hn hx
        rw [hwSeq_prod k] at hlo
        have hlo_pow := Real.rpow_le_rpow (pow_pos (inv_pos.mpr hC_pos) n).le
          ((le_mul_of_one_le_right (pow_pos (inv_pos.mpr hC_pos) n).le
            (Real.one_le_rpow hk_ge1 hγ_pos.le)).trans hlo) (neg_nonneg.mpr ht0.le)
        exact (mul_le_mul (min_le_right _ _) (inv_le_one_of_one_le₀ hk_ge1)
          (inv_nonneg.mpr hk_pos.le)
          (Real.rpow_pos_of_pos (pow_pos (inv_pos.mpr hC_pos) n) (-t)).le).trans
          (by rwa [mul_one])
    rw [← ENNReal.ofReal_mul hc_pos.le]
    exact (ENNReal.ofReal_le_ofReal hle_rpow).trans (M.le_wordSup t hx)
  have hsum_le : ENNReal.ofReal c * ∑' k : ℕ+, ENNReal.ofReal (((k : ℕ) : ℝ)⁻¹) ≤
      M.geometricPartitionSum t n := by
    rw [← ENNReal.tsum_mul_left]
    exact (tsum_le_tsum hterm).trans (tsum_comp_le_tsum_of_injective hwSeq_inj (M.wordSup t))
  rw [tsum_pnat_inv_eq_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hsum_le
  exact top_unique hsum_le

/-- For `t > 1 / γ`, the geometric partition sum `Z_n(t)` is finite (`< ⊤`) for every `n : ℕ`. -/
theorem geometricPartitionSum_lt_top_of_gt (M : MarkovRenyiMap) {t : ℝ} (ht : 1 / M.γ < t)
    (n : ℕ) : M.geometricPartitionSum t n < ⊤ := by
  have hγ_pos := zero_lt_one.trans M.hγ; have hC_pos := zero_lt_one.trans M.hC
  have ht_pos := lt_trans (one_div_pos.mpr hγ_pos) ht
  have htγ_gt1 : 1 < t * M.γ := (div_lt_iff₀ hγ_pos).mp ht
  cases n with
  | zero =>
    rw [geometricPartitionSum_def,
      tsum_eq_single (fun _ ↦ 1) (fun _ h ↦ absurd (Subsingleton.elim _ _) h)]
    have huniv : (⨆ x ∈ (Set.univ : Set ℝ), (1 : ℝ≥0∞)) = 1 :=
      le_antisymm (iSup₂_le fun _ _ ↦ le_rfl) (le_biSup (fun _ : ℝ ↦ (1 : ℝ≥0∞)) (mem_univ 0))
    simpa only [wordSup, Function.iterate_zero, id_eq, deriv_id', abs_one, Real.one_rpow,
      ENNReal.ofReal_one, cylinder_zero, huniv] using ENNReal.one_lt_top
  | succ m =>
    have hterm : ∀ w : Fin (m + 1) → ℕ+, M.wordSup t w ≤ ENNReal.ofReal ((M.C ^ (m + 1)) ^ t) *
        ENNReal.ofReal ((∏ j : Fin (m + 1), ((w j : ℕ) : ℝ)) ^ (-(t * M.γ))) :=
      fun w ↦ iSup₂_le fun x hx ↦ by
        rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (pow_pos hC_pos _) t).le]
        exact ENNReal.ofReal_le_ofReal (M.rpow_neg_abs_deriv_bounds (Nat.succ_pos m) hx ht_pos.le).2
    calc M.geometricPartitionSum t (m + 1)
        ≤ ∑' w : Fin (m + 1) → ℕ+, ENNReal.ofReal ((M.C ^ (m + 1)) ^ t) *
            ENNReal.ofReal ((∏ j : Fin (m + 1), ((w j : ℕ) : ℝ)) ^ (-(t * M.γ))) :=
          tsum_le_tsum hterm
      _ = ENNReal.ofReal ((M.C ^ (m + 1)) ^ t) *
            (ENNReal.ofReal (∑' k : ℕ+, ((k : ℕ) : ℝ) ^ (-(t * M.γ)))) ^ (m + 1) := by
          rw [ENNReal.tsum_mul_left, tsum_fin_pnat_prod_rpow_ennreal_eq,
            ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
              (summable_pnat_rpow_inv htγ_gt1)]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)

/-! ### Section 3: Existence and finiteness of geometric pressure `P(t)` -/

private lemma geometricPartitionSum_toReal_pos {M : MarkovRenyiMap} {t : ℝ} (ht : 1 / M.γ < t)
    (n : ℕ) : 0 < (M.geometricPartitionSum t n).toReal :=
  ENNReal.toReal_pos (M.geometricPartitionSum_pos t n).ne'
    (M.geometricPartitionSum_lt_top_of_gt ht n).ne

private lemma exists_geometricPressure_eq_coe_of_gt {M : MarkovRenyiMap} {t : ℝ}
    (ht : 1 / M.γ < t) :
    ∃ r : ℝ, M.geometricPressure t = (r : EReal) ∧
      Tendsto (fun n : ℕ ↦ Real.log (M.geometricPartitionSum t n).toReal / (n : ℝ))
        atTop (𝓝 r) := by
  have ht_pos := lt_trans (one_div_pos.mpr (zero_lt_one.trans M.hγ)) ht
  have hC_pos := zero_lt_one.trans M.hC
  have hsub : Subadditive (fun n : ℕ ↦ Real.log (M.geometricPartitionSum t n).toReal) :=
    fun m n ↦ by
    have hle : (M.geometricPartitionSum t (m + n)).toReal ≤
        (M.geometricPartitionSum t m).toReal * (M.geometricPartitionSum t n).toReal := by
      rw [← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (M.geometricPartitionSum_lt_top_of_gt ht m).ne
        (M.geometricPartitionSum_lt_top_of_gt ht n).ne) (M.geometricPartitionSum_add_le t m n)
    exact (Real.log_le_log (M.geometricPartitionSum_toReal_pos ht (m + n)) hle).trans_eq
      (Real.log_mul (M.geometricPartitionSum_toReal_pos ht m).ne'
        (M.geometricPartitionSum_toReal_pos ht n).ne')
  have hbdd :
      BddBelow (range fun n : ℕ ↦ Real.log (M.geometricPartitionSum t n).toReal / (n : ℝ)) := by
    refine ⟨-t * Real.log M.C, ?_⟩
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => simp only [CharP.cast_eq_zero, div_zero]; nlinarith [Real.log_pos M.hC]
    | succ m =>
      let w₀ : Fin (m + 1) → ℕ+ := fun _ ↦ 1
      obtain ⟨x₀, hx₀⟩ := M.cylinder_nonempty w₀
      have hpow := (M.rpow_neg_abs_deriv_bounds (Nat.succ_pos m) hx₀ ht_pos.le).1
      simp only [w₀, PNat.one_coe, Nat.cast_one, Finset.prod_const_one, Real.one_rpow,
        mul_one] at hpow
      have hZ_toReal : (M.C ^ (m + 1)) ^ (-t) ≤ (M.geometricPartitionSum t (m + 1)).toReal := by
        rw [← ENNReal.toReal_ofReal (Real.rpow_pos_of_pos (pow_pos hC_pos _) (-t)).le]
        exact ENNReal.toReal_mono (M.geometricPartitionSum_lt_top_of_gt ht (m + 1)).ne
          ((ENNReal.ofReal_le_ofReal hpow).trans ((M.le_wordSup t hx₀).trans
            (le_tsum (M.wordSup t) w₀)))
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos (pow_pos hC_pos _) (-t)) hZ_toReal
      rw [Real.log_rpow (pow_pos hC_pos _), Real.log_pow,
        le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos m))] at *
      linarith
  have htend_real := hsub.tendsto_lim hbdd
  have htend_ereal :
      Tendsto (fun n : ℕ ↦ ENNReal.log (M.geometricPartitionSum t n) / ((n : ℝ) : EReal))
        atTop (𝓝 (hsub.lim : EReal)) := by
    refine (EReal.tendsto_coe.mpr htend_real).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [ENNReal.log_pos_real (M.geometricPartitionSum_pos t n).ne'
      (M.geometricPartitionSum_lt_top_of_gt ht n).ne, ← EReal.coe_div]
  exact ⟨hsub.lim, by rw [geometricPressure_def]; exact htend_ereal.liminf_eq, htend_real⟩

private lemma tendsto_geometricPartitionSum_log_div_of_le {M : MarkovRenyiMap} {t : ℝ}
    (ht : t ≤ 1 / M.γ) :
    Tendsto (fun n : ℕ ↦ ENNReal.log (M.geometricPartitionSum t n) / ((n : ℝ) : EReal))
      atTop (𝓝 ⊤) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [M.geometricPartitionSum_eq_top_of_le ht hn, ENNReal.log_top,
    EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr (Nat.cast_pos.mpr hn)) (EReal.coe_ne_top _)]

/-- For `t ≤ 1 / γ`, the geometric pressure equals `⊤`. -/
theorem geometricPressure_eq_top_of_le (M : MarkovRenyiMap) {t : ℝ} (ht : t ≤ 1 / M.γ) :
    M.geometricPressure t = ⊤ := by
  rw [geometricPressure_def]; exact (M.tendsto_geometricPartitionSum_log_div_of_le ht).liminf_eq

/-- Convergence of the normalized logarithm of `Z_n(t)` to the geometric pressure `P(t)` for
every `t : ℝ`. -/
theorem tendsto_geometricPartitionSum_log_div (M : MarkovRenyiMap) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ ENNReal.log (M.geometricPartitionSum t n) / ((n : ℝ) : EReal))
      atTop (𝓝 (M.geometricPressure t)) := by
  rcases le_or_gt t (1 / M.γ) with ht | ht
  · rw [M.geometricPressure_eq_top_of_le ht]
    exact M.tendsto_geometricPartitionSum_log_div_of_le ht
  · obtain ⟨r, hr_eq, hr_tend⟩ := M.exists_geometricPressure_eq_coe_of_gt ht
    rw [hr_eq]
    refine (EReal.tendsto_coe.mpr hr_tend).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [ENNReal.log_pos_real (M.geometricPartitionSum_pos t n).ne'
      (M.geometricPartitionSum_lt_top_of_gt ht n).ne, ← EReal.coe_div]

/-- For `t > 1 / γ`, the geometric pressure is not `⊤` (hence finite). -/
theorem geometricPressure_ne_top_of_gt (M : MarkovRenyiMap) {t : ℝ} (ht : 1 / M.γ < t) :
    M.geometricPressure t ≠ ⊤ := by
  obtain ⟨r, hr_eq, _⟩ := M.exists_geometricPressure_eq_coe_of_gt ht
  rw [hr_eq]; exact EReal.coe_ne_top r

/-- The geometric pressure `P(t)` never takes the value `⊥`. -/
theorem geometricPressure_ne_bot (M : MarkovRenyiMap) (t : ℝ) :
    M.geometricPressure t ≠ ⊥ := by
  rcases le_or_gt t (1 / M.γ) with ht | ht
  · rw [M.geometricPressure_eq_top_of_le ht]; exact top_ne_bot
  · obtain ⟨r, hr_eq, _⟩ := M.exists_geometricPressure_eq_coe_of_gt ht
    rw [hr_eq]; exact EReal.coe_ne_bot r

/-! ### Section 4: Repeller points in cylinders and monotonicity of `P(t)` -/

/-- Every order-`n` cylinder `I_n(w)` contains a point of the invariant repeller `Λ`. -/
theorem exists_mem_repeller_cylinder (M : MarkovRenyiMap) {n : ℕ} (w : Fin n → ℕ+) :
    ∃ x : ℝ, x ∈ M.repeller ∧ x ∈ M.cylinder w := by
  have hsub2 : Icc (M.l 2) (M.r 2) ⊆ Ioo (0 : ℝ) 1 := fun z hz ↦ by
    rcases M.leftToRight_or_rightToLeft with hlr | hrl
    · have h02 : (0 : ℝ) < M.l 2 :=
        calc (0 : ℝ) ≤ M.l 1 := M.l_nonneg 1
          _ < M.r 1 := M.l_lt_r 1
          _ = M.l 2 := hlr 1
      have h21 : M.r 2 < (1 : ℝ) :=
        calc M.r 2 = M.l 3 := hlr 2
          _ < M.r 3 := M.l_lt_r 3
          _ ≤ 1 := M.r_le_one 3
      exact ⟨lt_of_lt_of_le h02 hz.1, lt_of_le_of_lt hz.2 h21⟩
    · have h02 : (0 : ℝ) < M.l 2 :=
        calc (0 : ℝ) ≤ M.l 3 := M.l_nonneg 3
          _ < M.r 3 := M.l_lt_r 3
          _ = M.l 2 := (hrl 2).symm
      have h21 : M.r 2 < (1 : ℝ) :=
        calc M.r 2 = M.l 1 := (hrl 1).symm
          _ < M.r 1 := M.l_lt_r 1
          _ ≤ 1 := M.r_le_one 1
      exact ⟨lt_of_lt_of_le h02 hz.1, lt_of_le_of_lt hz.2 h21⟩
  let d : ℕ → ℕ+ := fun k ↦ if h : k < n then w ⟨k, h⟩ else 2
  let wSeq : ∀ k : ℕ, Fin (k + 1) → ℕ+ := fun k j ↦ d j.1
  have hwSeq_snoc : ∀ k : ℕ, wSeq (k + 1) = Fin.snoc (wSeq k) (d (k + 1)) := fun k ↦ by
    ext j; exact Fin.lastCases (by simp [wSeq]) (fun i ↦ by simp [wSeq]) j
  obtain ⟨x, hx_inter⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k ↦ closure (M.cylinder (wSeq k)))
    (fun k ↦ by rw [hwSeq_snoc k]; exact M.closure_cylinder_snoc_subset (wSeq k) (d (k + 1)))
    (fun k ↦ (M.cylinder_nonempty (wSeq k)).closure)
    (by rw [M.closure_cylinder_eq_Icc (Nat.succ_pos 0)]; exact isCompact_Icc)
    (fun _ ↦ isClosed_closure)
  have hx_K : ∀ k : ℕ, x ∈ closure (M.cylinder (wSeq k)) := mem_iInter.mp hx_inter
  have hx_cyl : ∀ m : ℕ, x ∈ M.cylinder (wSeq (m + n)) := fun m ↦ by
    set k := m + n
    have hd2 : d (k + 1) = 2 := by simp [d, show ¬ (k + 1 < n) by omega]
    have hx_snoc : x ∈ Icc (M.cylLeft (Fin.snoc (wSeq k) 2))
        (M.cylRight (Fin.snoc (wSeq k) 2)) := by
      rw [← M.closure_cylinder_eq_Icc (Nat.succ_pos (k + 1)), ← hd2, ← hwSeq_snoc k]
      exact hx_K (k + 1)
    have himg : M.branchComp (wSeq k) x ∈ Ioo (0 : ℝ) 1 :=
      hsub2 (M.image_branchComp_snoc_Icc (Nat.succ_pos k) (wSeq k) 2 ▸ mem_image_of_mem _ hx_snoc)
    obtain ⟨y, hy_Ioo, hy_eq⟩ := (M.image_branchComp_Ioo (Nat.succ_pos k) (wSeq k)).symm ▸ himg
    have hxy : y = x := (M.branchComp_bijOn_Icc (Nat.succ_pos k) (wSeq k)).injOn
      (Ioo_subset_Icc_self hy_Ioo)
      ((M.closure_cylinder_eq_Icc (Nat.succ_pos k) (wSeq k)).symm ▸ hx_K k) hy_eq
    rw [M.cylinder_eq_Ioo (Nat.succ_pos k) (wSeq k), ← hxy]; exact hy_Ioo
  refine ⟨x, (mem_repeller_iff M).mpr fun m ↦ (mem_openUnion_iff M).mpr
    ⟨wSeq (m + n) ⟨m, by omega⟩, (mem_cylinder_iff M).mp (hx_cyl m) ⟨m, by omega⟩⟩,
    (mem_cylinder_iff M).mpr fun j ↦ ?_⟩
  have hj_mem := (mem_cylinder_iff M).mp (hx_cyl 0) ⟨j.1, by omega⟩
  rwa [show wSeq (0 + n) ⟨j.1, by omega⟩ = w j by simp [wSeq, d, j.2]] at hj_mem

/-- The geometric pressure `P(t)` is non-increasing on `ℝ`. -/
theorem geometricPressure_antitone (M : MarkovRenyiMap) : Antitone M.geometricPressure := by
  intro t₁ t₂ ht
  obtain ⟨p, m, hm_pos, _, hp_fix, ⟨n₀, hp_icc, _, hp_deriv⟩, hexp_gt⟩ := M.hexp
  have hm_exp : ∀ z : ℝ, (∀ k < m, (M.toFun^[k]) z ∈ M.openUnion) →
      1 ≤ |deriv (M.toFun^[m]) z| := fun z hz ↦ by
    by_cases hzp : z = p
    · subst hzp
      have hp_open : z ∈ M.openUnion := by simpa using hz 0 hm_pos
      obtain ⟨n₁, hn₁⟩ := (mem_openUnion_iff M).mp hp_open
      have hn_eq : n₁ = n₀ := by
        by_contra hne
        have hdisj := (M.hdisj hne).closure_right (M.isOpen_interval n₁)
        rw [closure_Ioo (M.l_lt_r n₀).ne] at hdisj
        exact Set.disjoint_left.mp hdisj hn₁ hp_icc
      have hp_iter : ∀ k : ℕ, (M.toFun^[k]) z = z := fun k ↦ by
        induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, hp_fix]
      rw [M.deriv_iterate_eq_prod ((mem_repeller_iff M).mpr fun k ↦ by
        rw [hp_iter k]; exact hp_open) m]
      have hprod_eq : ∏ k ∈ Finset.range m, deriv M.toFun ((M.toFun^[k]) z) =
          (deriv (M.branchExt n₀) z) ^ m := by
        rw [Finset.prod_congr rfl fun k _ ↦ by
          rw [hp_iter k, M.deriv_toFun_eq_deriv_branchExt (hn_eq ▸ hn₁)], Finset.prod_const,
          Finset.card_range]
      rw [hprod_eq, abs_pow]; exact one_le_pow₀ hp_deriv
    · exact (hexp_gt z (by simpa [openUnion_def] using hz) hzp).le
  have hmul_deriv : ∀ q : ℕ, ∀ w : Fin (q * m) → ℕ+, ∀ x ∈ M.cylinder w,
      1 ≤ |deriv (M.toFun^[q * m]) x| := fun q w x hx ↦ by
    have hind : ∀ r : ℕ, r ≤ q →
        DifferentiableAt ℝ (M.toFun^[r * m]) x ∧ 1 ≤ |deriv (M.toFun^[r * m]) x| := fun r ↦ by
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hrq
        obtain ⟨hdiff_r, hge_r⟩ := ih (Nat.le_of_succ_le hrq)
        set y := (M.toFun^[r * m]) x
        have hlt_mul : ∀ k < m, r * m + k < q * m := fun k hk ↦ by
          calc r * m + k < r * m + m := Nat.add_lt_add_left hk (r * m)
            _ = (r + 1) * m := by ring
            _ ≤ q * m := Nat.mul_le_mul_right m hrq
        have hy_open : ∀ k < m, (M.toFun^[k]) y ∈ M.openUnion := fun k hk ↦ by
          refine (mem_openUnion_iff M).mpr ⟨w ⟨r * m + k, hlt_mul k hk⟩, ?_⟩
          dsimp only [y]; rw [← Function.iterate_add_apply, add_comm k (r * m)]
          exact (mem_cylinder_iff M).mp hx ⟨r * m + k, hlt_mul k hk⟩
        let wy : Fin m → ℕ+ := fun j ↦ w ⟨r * m + j.1, hlt_mul j.1 j.2⟩
        have hy_cyl : y ∈ M.cylinder wy := (mem_cylinder_iff M).mpr fun j ↦ by
          dsimp only [y, wy]; rw [← Function.iterate_add_apply, add_comm j.1 (r * m)]
          exact (mem_cylinder_iff M).mp hx ⟨r * m + j.1, hlt_mul j.1 j.2⟩
        have hdiff_m := ((M.contDiffOn_iterate_cylinder wy).differentiableOn
          one_ne_zero).differentiableAt ((M.isOpen_cylinder wy).mem_nhds hy_cyl)
        rw [show (r + 1) * m = m + r * m by ring, Function.iterate_add]
        refine ⟨hdiff_m.comp x hdiff_r, ?_⟩
        rw [deriv_comp x hdiff_m hdiff_r, abs_mul]
        exact one_le_mul_of_one_le_of_one_le (hm_exp y hy_open) hge_r
    exact (hind q le_rfl).2
  have hsum_le : ∀ q : ℕ,
      M.geometricPartitionSum t₂ (q * m) ≤ M.geometricPartitionSum t₁ (q * m) := fun q ↦
    tsum_le_tsum fun w ↦ iSup₂_le fun x hx ↦ (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le (hmul_deriv q w x hx) (neg_le_neg ht))).trans
      (M.le_wordSup t₁ hx)
  have hmul_tend : Tendsto (fun q : ℕ ↦ q * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun q hq ↦ hq.trans (Nat.le_mul_of_pos_right q hm_pos)⟩
  refine le_of_tendsto_of_tendsto' ((M.tendsto_geometricPartitionSum_log_div t₂).comp hmul_tend)
    ((M.tendsto_geometricPartitionSum_log_div t₁).comp hmul_tend) fun q ↦ ?_
  exact EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr (Nat.cast_nonneg _))
    (ENNReal.log_le_log (hsum_le q))

/-! ### Section 5: Convexity of `P(t)` and logarithmic singularity (Equation (5)) -/

private lemma wordSup_toReal_tsum {M : MarkovRenyiMap} {t : ℝ} (ht : 1 / M.γ < t) (n : ℕ) :
    ∑' w : Fin n → ℕ+, (M.wordSup t w).toReal = (M.geometricPartitionSum t n).toReal := by
  have hne := (M.geometricPartitionSum_lt_top_of_gt ht n).ne
  rw [geometricPartitionSum_def,
    ← ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg),
    ENNReal.ofReal_tsum_of_nonneg (f := fun w ↦ (M.wordSup t w).toReal)
      (fun _ ↦ ENNReal.toReal_nonneg) (ENNReal.summable_toReal hne)]
  congr 1
  exact tsum_congr fun w ↦ ENNReal.ofReal_toReal (ne_top_of_le_ne_top hne (le_tsum (M.wordSup t) w))

/-- On `(1 / γ, ∞)`, the real-valued geometric pressure `t ↦ (P(t)).toReal` is convex. -/
theorem convexOn_geometricPressure (M : MarkovRenyiMap) :
    ConvexOn ℝ (Ioi (1 / M.γ)) (fun t : ℝ ↦ (M.geometricPressure t).toReal) := by
  refine ⟨convex_Ioi (1 / M.γ), fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
  have ht₁' : 1 / M.γ < t₁ := ht₁; have ht₂' : 1 / M.γ < t₂ := ht₂
  have ht_comb : 1 / M.γ < a * t₁ + b * t₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using ht₂'
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        simpa [ha1] using ht₁'
      · calc 1 / M.γ = a * (1 / M.γ) + b * (1 / M.γ) := by rw [← add_mul, hab, one_mul]
          _ < a * t₁ + b * t₂ := add_lt_add (mul_lt_mul_of_pos_left ht₁' ha_pos)
              (mul_lt_mul_of_pos_left ht₂' hb_pos)
  have hpoint : ∀ n : ℕ, 1 ≤ n →
      Real.log (M.geometricPartitionSum (a * t₁ + b * t₂) n).toReal / (n : ℝ) ≤
        a * (Real.log (M.geometricPartitionSum t₁ n).toReal / (n : ℝ)) +
          b * (Real.log (M.geometricPartitionSum t₂ n).toReal / (n : ℝ)) := fun n hn ↦ by
    set Z₁ := (M.geometricPartitionSum t₁ n).toReal; set Z₂ := (M.geometricPartitionSum t₂ n).toReal
    set Zc := (M.geometricPartitionSum (a * t₁ + b * t₂) n).toReal
    have hZ₁ := M.geometricPartitionSum_toReal_pos ht₁' n
    have hZ₂ := M.geometricPartitionSum_toReal_pos ht₂' n
    have hZc := M.geometricPartitionSum_toReal_pos ht_comb n
    let s₁ : (Fin n → ℕ+) → ℝ := fun w ↦ (M.wordSup t₁ w).toReal
    let s₂ : (Fin n → ℕ+) → ℝ := fun w ↦ (M.wordSup t₂ w).toReal
    have hs₁_sum : Summable s₁ :=
      ENNReal.summable_toReal (M.geometricPartitionSum_lt_top_of_gt ht₁' n).ne
    have hs₂_sum : Summable s₂ :=
      ENNReal.summable_toReal (M.geometricPartitionSum_lt_top_of_gt ht₂' n).ne
    have hdx_le : ∀ {t : ℝ}, 1 / M.γ < t → ∀ w x, x ∈ M.cylinder w →
        |deriv (M.toFun^[n]) x| ^ (-t) ≤ (M.wordSup t w).toReal := fun {t} ht' w x hx ↦ by
      rw [← ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg _) _)]
      exact ENNReal.toReal_mono (ne_top_of_le_ne_top
        (M.geometricPartitionSum_lt_top_of_gt ht' n).ne (le_tsum (M.wordSup t) w))
        (M.le_wordSup t hx)
    have hword_le : ∀ w : Fin n → ℕ+,
        M.wordSup (a * t₁ + b * t₂) w ≤ ENNReal.ofReal (s₁ w ^ a * s₂ w ^ b) :=
      fun w ↦ iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal (by
        have hd := M.abs_deriv_iterate_pos hx
        have hsplit : |deriv (M.toFun^[n]) x| ^ (-(a * t₁ + b * t₂)) =
            (|deriv (M.toFun^[n]) x| ^ (-t₁)) ^ a * (|deriv (M.toFun^[n]) x| ^ (-t₂)) ^ b := by
          rw [← Real.rpow_mul hd.le, ← Real.rpow_mul hd.le, ← Real.rpow_add hd]; ring_nf
        rw [hsplit]
        exact mul_le_mul (Real.rpow_le_rpow (Real.rpow_nonneg hd.le _) (hdx_le ht₁' w x hx) ha)
          (Real.rpow_le_rpow (Real.rpow_nonneg hd.le _) (hdx_le ht₂' w x hx) hb)
          (Real.rpow_nonneg (Real.rpow_nonneg hd.le _) _)
          (Real.rpow_nonneg ENNReal.toReal_nonneg _))
    have hZp := mul_pos (Real.rpow_pos_of_pos hZ₁ a) (Real.rpow_pos_of_pos hZ₂ b)
    have hyoung : ∀ w : Fin n → ℕ+,
        (s₁ w ^ a * s₂ w ^ b) / (Z₁ ^ a * Z₂ ^ b) ≤ (a / Z₁) * s₁ w + (b / Z₂) * s₂ w := fun w ↦ by
      have hgm := Real.geom_mean_le_arith_mean2_weighted (p₁ := s₁ w / Z₁) (p₂ := s₂ w / Z₂)
        ha hb (div_nonneg ENNReal.toReal_nonneg hZ₁.le)
          (div_nonneg ENNReal.toReal_nonneg hZ₂.le) hab
      rw [Real.div_rpow ENNReal.toReal_nonneg hZ₁.le, Real.div_rpow ENNReal.toReal_nonneg hZ₂.le,
        div_mul_div_comm] at hgm
      simpa only [mul_comm_div] using hgm
    have hrhs_sum := (hs₁_sum.mul_left (a / Z₁)).add (hs₂_sum.mul_left (b / Z₂))
    have hlhs_sum : Summable (fun w ↦ (s₁ w ^ a * s₂ w ^ b) / (Z₁ ^ a * Z₂ ^ b)) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hyoung hrhs_sum
    have hprod_sum : Summable (fun w ↦ s₁ w ^ a * s₂ w ^ b) :=
      (hlhs_sum.mul_right (Z₁ ^ a * Z₂ ^ b)).congr fun w ↦ div_mul_cancel₀ _ hZp.ne'
    have htsum_le : ∑' w, s₁ w ^ a * s₂ w ^ b ≤ Z₁ ^ a * Z₂ ^ b := by
      have h1 := Summable.tsum_le_tsum hyoung hlhs_sum hrhs_sum
      rw [tsum_div_const, Summable.tsum_add (hs₁_sum.mul_left (a / Z₁))
        (hs₂_sum.mul_left (b / Z₂)), tsum_mul_left, tsum_mul_left,
        M.wordSup_toReal_tsum ht₁' n, M.wordSup_toReal_tsum ht₂' n,
        div_mul_cancel₀ _ hZ₁.ne', div_mul_cancel₀ _ hZ₂.ne', hab, div_le_one hZp] at h1
      exact h1
    have hZc_le : M.geometricPartitionSum (a * t₁ + b * t₂) n ≤
        ENNReal.ofReal (Z₁ ^ a * Z₂ ^ b) :=
      (tsum_le_tsum hword_le).trans ((ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        hprod_sum).symm.trans_le (ENNReal.ofReal_le_ofReal htsum_le))
    have hle_toReal : Zc ≤ Z₁ ^ a * Z₂ ^ b := by
      rw [← ENNReal.toReal_ofReal hZp.le]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hZc_le
    have hlog := Real.log_le_log hZc hle_toReal
    rw [Real.log_mul (Real.rpow_pos_of_pos hZ₁ a).ne' (Real.rpow_pos_of_pos hZ₂ b).ne',
      Real.log_rpow hZ₁, Real.log_rpow hZ₂] at hlog
    calc Real.log Zc / (n : ℝ) ≤ (a * Real.log Z₁ + b * Real.log Z₂) / (n : ℝ) :=
        div_le_div_of_nonneg_right hlog (Nat.cast_pos.mpr hn).le
      _ = a * (Real.log Z₁ / (n : ℝ)) + b * (Real.log Z₂ / (n : ℝ)) := by ring
  obtain ⟨r₁, hr₁_eq, hr₁_tend⟩ := M.exists_geometricPressure_eq_coe_of_gt ht₁'
  obtain ⟨r₂, hr₂_eq, hr₂_tend⟩ := M.exists_geometricPressure_eq_coe_of_gt ht₂'
  obtain ⟨rc, hrc_eq, hrc_tend⟩ := M.exists_geometricPressure_eq_coe_of_gt ht_comb
  dsimp only
  simp only [smul_eq_mul, hr₁_eq, hr₂_eq, hrc_eq, EReal.toReal_coe]
  exact le_of_tendsto_of_tendsto hrc_tend ((hr₁_tend.const_mul a).add (hr₂_tend.const_mul b))
    (eventually_atTop.mpr ⟨1, hpoint⟩)

/-- Lower bound (Equation (5), `MR_FMWZ.tex:211-213`): for `t > 1 / γ`,
`log (∑_{n ≥ 1} n^{-t γ}) - t log C ≤ P(t)`. -/
theorem geometricPressure_ge_log_tsum_rpow (M : MarkovRenyiMap) {t : ℝ} (ht : 1 / M.γ < t) :
    Real.log (∑' n : ℕ+, ((n : ℕ) : ℝ) ^ (-t * M.γ)) - t * Real.log M.C ≤
      (M.geometricPressure t).toReal := by
  have hγ_pos := zero_lt_one.trans M.hγ; have hC_pos := zero_lt_one.trans M.hC
  have ht_pos := lt_trans (one_div_pos.mpr hγ_pos) ht
  have htγ_gt1 : 1 < t * M.γ := (div_lt_iff₀ hγ_pos).mp ht
  set S := ∑' k : ℕ+, ((k : ℕ) : ℝ) ^ (-t * M.γ)
  have hS_eq : S = ∑' k : ℕ+, ((k : ℕ) : ℝ) ^ (-(t * M.γ)) := by simp only [S, neg_mul]
  have hS_pos : 0 < S := by
    have h1 : (1 : ℝ) ≤ ∑' k : ℕ+, ((k : ℕ) : ℝ) ^ (-(t * M.γ)) := by
      simpa using (summable_pnat_rpow_inv htγ_gt1).le_tsum (1 : ℕ+)
        (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith
  have hpoint : ∀ n : ℕ, 1 ≤ n →
      Real.log S - t * Real.log M.C ≤ Real.log (M.geometricPartitionSum t n).toReal / (n : ℝ) :=
    fun n hn ↦ by
    have hterm : ∀ w : Fin n → ℕ+, ENNReal.ofReal ((M.C ^ n) ^ (-t)) *
        ENNReal.ofReal ((∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ (-t * M.γ)) ≤ M.wordSup t w := fun w ↦ by
      obtain ⟨x, hx⟩ := M.cylinder_nonempty w
      have h1 := (M.rpow_neg_abs_deriv_bounds hn hx ht_pos.le).1
      rw [show -(t * M.γ) = -t * M.γ by ring] at h1
      rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (pow_pos hC_pos n) (-t)).le]
      exact (ENNReal.ofReal_le_ofReal h1).trans (M.le_wordSup t hx)
    have hZ_ge : ENNReal.ofReal ((M.C ^ n) ^ (-t) * S ^ n) ≤ M.geometricPartitionSum t n := by
      rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos (pow_pos hC_pos n) (-t)).le,
        ENNReal.ofReal_pow hS_pos.le, hS_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (summable_pnat_rpow_inv htγ_gt1),
        ← tsum_fin_pnat_prod_rpow_ennreal_eq]
      simp_rw [← neg_mul, ← ENNReal.tsum_mul_left]; exact tsum_le_tsum hterm
    have hprod_pos := mul_pos (Real.rpow_pos_of_pos (pow_pos hC_pos n) (-t)) (pow_pos hS_pos n)
    have hZ_toReal : (M.C ^ n) ^ (-t) * S ^ n ≤ (M.geometricPartitionSum t n).toReal := by
      rw [← ENNReal.toReal_ofReal hprod_pos.le]
      exact ENNReal.toReal_mono (M.geometricPartitionSum_lt_top_of_gt ht n).ne hZ_ge
    have hlog_ge := Real.log_le_log hprod_pos hZ_toReal
    rw [Real.log_mul (Real.rpow_pos_of_pos (pow_pos hC_pos n) (-t)).ne' (pow_pos hS_pos n).ne',
      Real.log_rpow (pow_pos hC_pos n), Real.log_pow, Real.log_pow] at hlog_ge
    exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr (by linarith)
  obtain ⟨r, hr_eq, hr_tend⟩ := M.exists_geometricPressure_eq_coe_of_gt ht
  rw [hr_eq, EReal.toReal_coe]
  exact ge_of_tendsto hr_tend (eventually_atTop.mpr ⟨1, hpoint⟩)

/-- Logarithmic blowup at `1 / γ`: `(P(t)).toReal → ∞` as `t → (1 / γ)⁺`. -/
theorem tendsto_geometricPressure_nhdsWithin_atTop (M : MarkovRenyiMap) :
    Tendsto (fun t : ℝ ↦ (M.geometricPressure t).toReal) (𝓝[>] (1 / M.γ)) atTop := by
  rw [tendsto_atTop]; intro B
  have hγ_pos := zero_lt_one.trans M.hγ
  set C₀ := (1 / M.γ + 1) * Real.log M.C
  obtain ⟨N, hN⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop
    (Real.exp (B + C₀) + 1)).exists
  let g : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (-t * M.γ)
  have hg_cont : Continuous g := by fun_prop
  have hg_at : g (1 / M.γ) = ∑ k ∈ Finset.range N, (1 / (k + 1 : ℝ)) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [show -(1 / M.γ) * M.γ = (-1 : ℝ) by field_simp, Real.rpow_neg_one, one_div]; norm_cast
  have hnhds_g : {t : ℝ | Real.exp (B + C₀) < g t} ∈ 𝓝 (1 / M.γ) :=
    hg_cont.continuousAt.eventually (lt_mem_nhds (by rw [hg_at]; linarith))
  have hIoo : Ioo (1 / M.γ) (1 / M.γ + 1) ∈ 𝓝[>] (1 / M.γ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (gt_mem_nhds (by linarith)))
  filter_upwards [nhdsWithin_le_nhds hnhds_g, hIoo] with t hgt ⟨ht_gt, ht_lt⟩
  have hsumm : Summable (fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ (-t * M.γ)) := by
    simpa only [neg_mul] using summable_pnat_rpow_inv ((div_lt_iff₀ hγ_pos).mp ht_gt)
  let f : ℕ → ℕ+ := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
  have hf_inj : Function.Injective f := fun a b h ↦ by simpa [f] using congrArg PNat.val h
  have hg_le_tsum : g t ≤ ∑' k : ℕ+, ((k : ℕ) : ℝ) ^ (-t * M.γ) := by
    calc g t = ∑ k ∈ (Finset.range N).image f, ((k : ℕ) : ℝ) ^ (-t * M.γ) := by
          rw [Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]; rfl
      _ ≤ ∑' k : ℕ+, ((k : ℕ) : ℝ) ^ (-t * M.γ) :=
          hsumm.sum_le_tsum _ (fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hlog_gt : B + C₀ < Real.log (∑' k : ℕ+, ((k : ℕ) : ℝ) ^ (-t * M.γ)) := by
    rw [← Real.log_exp (B + C₀)]
    exact Real.log_lt_log (Real.exp_pos _) (hgt.trans_le hg_le_tsum)
  have htC_le : t * Real.log M.C ≤ C₀ :=
    mul_le_mul_of_nonneg_right ht_lt.le (Real.log_pos M.hC).le
  linarith [M.geometricPressure_ge_log_tsum_rpow ht_gt]

/-! ### Section 6: `P(1) ≤ 0` and diameter-sum characterization under tempered distortion -/

private lemma partitionSum_vs_diamSum_of_tempered {M : MarkovRenyiMap} {ρ : ℕ → ℝ}
    (hdist : ∀ (n : ℕ) (w : Fin n → ℕ+) (x y : ℝ),
      x ∈ M.cylinder w → y ∈ M.cylinder w →
      |deriv (M.toFun^[n]) x| / |deriv (M.toFun^[n]) y| ≤ Real.exp ((n : ℝ) * ρ n))
    (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    M.geometricPartitionSum t n ≤
        ENNReal.ofReal (Real.exp (|t| * ((n : ℝ) * ρ n))) *
          ∑' w : Fin n → ℕ+, ENNReal.ofReal ((Metric.diam (M.cylinder w)) ^ t) ∧
      (∑' w : Fin n → ℕ+, ENNReal.ofReal ((Metric.diam (M.cylinder w)) ^ t)) ≤
        ENNReal.ofReal (Real.exp (|t| * ((n : ℝ) * ρ n))) *
          M.geometricPartitionSum t n := by
  set E : ℝ≥0∞ := ENNReal.ofReal (Real.exp (|t| * ((n : ℝ) * ρ n)))
  have hE_nn : 0 ≤ Real.exp (|t| * ((n : ℝ) * ρ n)) := (Real.exp_pos _).le
  have hpoint : ∀ (w : Fin n → ℕ+) (x : ℝ), x ∈ M.cylinder w →
      ENNReal.ofReal (|deriv (M.toFun^[n]) x| ^ (-t)) ≤
        E * ENNReal.ofReal ((Metric.diam (M.cylinder w)) ^ t) ∧
      ENNReal.ofReal ((Metric.diam (M.cylinder w)) ^ t) ≤
        E * ENNReal.ofReal (|deriv (M.toFun^[n]) x| ^ (-t)) := fun w x hx ↦ by
    have hd := M.abs_deriv_iterate_pos hx; have hδ := M.diam_cylinder_pos hn w
    have hdt := Real.rpow_pos_of_pos hd (-t); have hδt := Real.rpow_pos_of_pos hδ t
    have habs_diff :
        |Real.log (|deriv (M.toFun^[n]) x| ^ (-t)) -
          Real.log ((Metric.diam (M.cylinder w)) ^ t)| ≤ |t| * ((n : ℝ) * ρ n) := by
      rw [Real.log_rpow hd, Real.log_rpow hδ,
        show -t * Real.log (|deriv (M.toFun^[n]) x|) - t * Real.log (Metric.diam (M.cylinder w)) =
          (-t) * (Real.log (|deriv (M.toFun^[n]) x|) +
            Real.log (Metric.diam (M.cylinder w))) by ring, abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left (M.abs_log_deriv_add_log_diam_le hdist hn hx) (abs_nonneg t)
    rw [← ENNReal.ofReal_mul hE_nn, ← ENNReal.ofReal_mul hE_nn]
    exact ⟨ENNReal.ofReal_le_ofReal (le_exp_mul_of_abs_log_sub hdt hδt habs_diff),
      ENNReal.ofReal_le_ofReal
        (le_exp_mul_of_abs_log_sub hδt hdt (by rw [abs_sub_comm]; exact habs_diff))⟩
  refine ⟨?_, ?_⟩
  · rw [geometricPartitionSum_def, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun w ↦ iSup₂_le fun x hx ↦ (hpoint w x hx).1
  · rw [geometricPartitionSum_def, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun w ↦ ?_
    obtain ⟨x, hx⟩ := M.cylinder_nonempty w
    exact (hpoint w x hx).2.trans (mul_le_mul_of_nonneg_left (M.le_wordSup t hx) zero_le)

/-- Under tempered distortion, `P(1) ≤ 0`. -/
theorem geometricPressure_le_one_nonpos (M : MarkovRenyiMap) (htemp : M.HasTemperedDistortion) :
    M.geometricPressure 1 ≤ 0 := by
  obtain ⟨ρ, _, _, hρ_tend, hdist⟩ := htemp
  have hbound : ∀ n : ℕ, 1 ≤ n →
      ENNReal.log (M.geometricPartitionSum 1 n) / ((n : ℝ) : EReal) ≤ (ρ n : EReal) := by
    intro n hn
    obtain ⟨hZ_le, _⟩ := M.partitionSum_vs_diamSum_of_tempered hdist 1 hn
    have hdiam_sum_le :
        (∑' w : Fin n → ℕ+, ENNReal.ofReal ((Metric.diam (M.cylinder w)) ^ (1 : ℝ))) ≤ 1 := by
      simp_rw [Real.rpow_one, ← M.volume_cylinder_eq hn]
      rw [← MeasureTheory.measure_iUnion (M.pairwise_disjoint_cylinder n)
        (fun w ↦ (M.isOpen_cylinder w).measurableSet)]
      have hsub : (⋃ w : Fin n → ℕ+, M.cylinder w) ⊆ Ioo (0 : ℝ) 1 :=
        iUnion_subset fun w x hx ↦ M.interval_subset_Ioo_zero_one (w ⟨0, hn⟩)
          (by simpa using (mem_cylinder_iff M).mp hx ⟨0, hn⟩)
      exact (measure_mono hsub).trans_eq (by rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one])
    have hZ_le_exp : M.geometricPartitionSum 1 n ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * ρ n)) := by
      rw [abs_one, one_mul] at hZ_le
      exact hZ_le.trans ((mul_le_mul_of_nonneg_left hdiam_sum_le zero_le).trans_eq (mul_one _))
    have hlog_le := ENNReal.log_le_log hZ_le_exp
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog_le
    calc ENNReal.log (M.geometricPartitionSum 1 n) / ((n : ℝ) : EReal)
        ≤ (((n : ℝ) * ρ n : ℝ) : EReal) / ((n : ℝ) : EReal) :=
          EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr (Nat.cast_nonneg _)) hlog_le
      _ = (ρ n : EReal) := by
          rw [← EReal.coe_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  exact le_of_tendsto_of_tendsto (M.tendsto_geometricPartitionSum_log_div 1)
    (EReal.coe_zero ▸ EReal.tendsto_coe.mpr hρ_tend) (eventually_atTop.mpr ⟨1, hbound⟩)

/-- Under tempered distortion, `P(t)` equals the normalized logarithmic limit of the diameter
partition sums `∑_{w ∈ ℕ+^n} diam(I_n(w))^t` for every `t : ℝ`. -/
theorem tendsto_diam_partitionSum_log_div (M : MarkovRenyiMap) (htemp : M.HasTemperedDistortion)
    (t : ℝ) :
    Tendsto (fun n : ℕ ↦
      ENNReal.log (∑' w : Fin n → ℕ+, ENNReal.ofReal ((Metric.diam (M.cylinder w)) ^ t)) /
        ((n : ℝ) : EReal))
      atTop (𝓝 (M.geometricPressure t)) := by
  obtain ⟨ρ, _, _, hρ_tend, hdist⟩ := htemp
  let fZ : ℕ → EReal := fun n ↦ ENNReal.log (M.geometricPartitionSum t n) / ((n : ℝ) : EReal)
  let fD : ℕ → EReal := fun n ↦
    ENNReal.log (∑' w : Fin n → ℕ+, ENNReal.ofReal ((Metric.diam (M.cylinder w)) ^ t)) /
      ((n : ℝ) : EReal)
  let ε : ℕ → ℝ := fun n ↦ |t| * ρ n
  have hsub_iff : ∀ {a c : EReal} {r : ℝ}, a - (r : EReal) ≤ c ↔ a ≤ (r : EReal) + c :=
    fun {a c r} ↦ by induction a <;> induction c <;> simp [← EReal.coe_sub, ← EReal.coe_add,
      add_comm]
  have hbounds : ∀ n : ℕ, 1 ≤ n →
      fZ n - (ε n : EReal) ≤ fD n ∧ fD n ≤ (ε n : EReal) + fZ n := fun n hn ↦ by
    obtain ⟨hZ_le, hD_le⟩ := M.partitionSum_vs_diamSum_of_tempered hdist t hn
    have hn_nn : (0 : EReal) ≤ ((n : ℝ) : EReal) := EReal.coe_nonneg.mpr (Nat.cast_nonneg _)
    have hlogE : ENNReal.log (ENNReal.ofReal (Real.exp (|t| * ((n : ℝ) * ρ n)))) =
        (((n : ℝ) * ε n : ℝ) : EReal) := by
      rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
        show |t| * ((n : ℝ) * ρ n) = (n : ℝ) * ε n by dsimp only [ε]; ring]
    have hstep : ∀ {A B : ℝ≥0∞},
        A ≤ ENNReal.ofReal (Real.exp (|t| * ((n : ℝ) * ρ n))) * B →
        ENNReal.log A / ((n : ℝ) : EReal) ≤ (ε n : EReal) + ENNReal.log B / ((n : ℝ) : EReal) :=
      fun hAB ↦ by
        have hdiv := EReal.div_le_div_right_of_nonneg hn_nn
          (by simpa only [ENNReal.log_mul_add, hlogE] using ENNReal.log_le_log hAB)
        rwa [EReal.add_div_of_nonneg_right hn_nn, ← EReal.coe_div,
          mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))] at hdiv
    exact ⟨hsub_iff.mpr (hstep hZ_le), hstep hD_le⟩
  have htend_Z := M.tendsto_geometricPartitionSum_log_div t
  have htend_ε : Tendsto (fun n : ℕ ↦ (ε n : EReal)) atTop (𝓝 (0 : EReal)) :=
    EReal.coe_zero ▸ EReal.tendsto_coe.mpr (by simpa only [ε, mul_zero] using hρ_tend.const_mul |t|)
  have htend_lo : Tendsto (fun n ↦ fZ n - (ε n : EReal)) atTop (𝓝 (M.geometricPressure t)) := by
    simpa only [Function.comp_def, sub_eq_add_neg, add_zero] using
      (EReal.continuousAt_add (Or.inr EReal.zero_ne_bot) (Or.inr EReal.zero_ne_top)).tendsto.comp
        (htend_Z.prodMk_nhds (by simpa only [neg_zero] using htend_ε.neg))
  have htend_hi : Tendsto (fun n ↦ (ε n : EReal) + fZ n) atTop (𝓝 (M.geometricPressure t)) := by
    simpa only [Function.comp_def, zero_add] using
      (EReal.continuousAt_add (Or.inl EReal.zero_ne_top) (Or.inl EReal.zero_ne_bot)).tendsto.comp
        (htend_ε.prodMk_nhds htend_Z)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo htend_hi
    (eventually_atTop.mpr ⟨1, fun n hn ↦ (hbounds n hn).1⟩)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ (hbounds n hn).2⟩)

end MarkovRenyiMap

end Papers.arxiv_2506_16291
