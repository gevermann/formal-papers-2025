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

public import Mathlib.Data.PNat.Interval
public import Papers.arxiv_2506_16291.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Cylinder Geometry, Chain Rule, and Fast Lyapunov–Coding Bridges

Formalization of Sections 2.1–2.2 of Fang–Moreira–Wang–Zhang (`arXiv:2506.16291v1`), together with
cylinder geometry, sub-cylinder separation and contiguous-union diameter estimates, and the fast
Lyapunov to symbolic coding level-set equivalences used in Sections 2.3, 3, and 4.

## Main declarations

* `MarkovRenyiMap.branchComp`: `n`-fold composition `T_{w_{n-1}} ∘ ⋯ ∘ T_{w_0}` of `C¹` branch
  extensions.
* `MarkovRenyiMap.cylLeft`, `MarkovRenyiMap.cylRight`: endpoints `sInf (M.cylinder w)` and
  `sSup (M.cylinder w)` of an order-`n` cylinder.
* `MarkovRenyiMap.deriv_iterate_eq_prod`, `MarkovRenyiMap.log_abs_deriv_iterate`: chain rule on
  cylinders and on the invariant repeller `Λ` (Equation (8)).
* `MarkovRenyiMap.abs_gamma_mul_logCodingSum_sub_log_deriv_le`: Proposition 2.1,
  `|\gamma \sum_{k=1}^n \log a_k(x) - \log |(T^n)'(x)|| \le n \log C`.
* `MarkovRenyiMap.cylinder_eq_Ioo`, `MarkovRenyiMap.cylinder_diam_bounds`: Proposition 2.2,
  proving every order-`n` (`n ≥ 1`) cylinder is an open interval with
  `C^{-n} / (i_1 ⋯ i_n)^γ ≤ |I_n(i_1, …, i_n)| ≤ C^n / (i_1 ⋯ i_n)^γ`.
* `MarkovRenyiMap.closure_cylinder_sdiff_cylinder_subset_boundarySet`,
  `MarkovRenyiMap.cylinder_snoc_separated`, `MarkovRenyiMap.diam_biUnion_closure_cylinder_snoc_le`,
  `MarkovRenyiMap.ediam_iUnion_cylinder_snoc_le`: sub-cylinder nesting, boundary containment,
  separation, and contiguous-tail diameter bounds.
* `MarkovRenyiMap.fastLyapunovLevelSet_eq_fastCodingLevelSet`,
  `MarkovRenyiMap.upperFastLyapunovLevelSet_eq_upperFastCodingLevelSet`,
  `MarkovRenyiMap.lowerFastLyapunovLevelSet_eq_lowerFastCodingLevelSet`: identification of fast,
  upper fast, and lower fast Lyapunov level sets with the corresponding symbolic coding level sets.
* `MarkovRenyiMap.not_isParabolicFixedPt_of_isUniformlyExpanding`: uniform expansion rules out
  parabolic fixed points (`MR_FMWZ.tex`, Section 1.2).

## Source correspondence

* Section 1.2 (`MR_FMWZ.tex`, uniform expansion vs. parabolic fixed points):
  `MarkovRenyiMap.not_isParabolicFixedPt_of_isUniformlyExpanding`.
* Section 2.1 (`MR_FMWZ.tex`, Proposition 2.1, Equation (8)):
  `MarkovRenyiMap.log_abs_deriv_iterate` and
  `MarkovRenyiMap.abs_gamma_mul_logCodingSum_sub_log_deriv_le`.
* Section 2.2 (`MR_FMWZ.tex`, Proposition 2.2):
  `MarkovRenyiMap.cylinder_eq_Ioo`, `MarkovRenyiMap.cylinder_diam_bounds`.
-/

@[expose] public section

namespace Papers.arxiv_2506_16291

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace MarkovRenyiMap

variable (M : MarkovRenyiMap)

/-! ### Single-step derivatives and branch compositions -/

lemma toFun_eventuallyEq_branchExt {n : ℕ+} {x : ℝ} (hx : x ∈ M.interval n) :
    M.toFun =ᶠ[𝓝 x] M.branchExt n :=
  Filter.eventuallyEq_of_mem ((M.isOpen_interval n).mem_nhds hx) (M.hext_eq n)

lemma hasDerivAt_toFun {n : ℕ+} {x : ℝ} (hx : x ∈ M.interval n) :
    HasDerivAt M.toFun (deriv (M.branchExt n) x) x :=
  (M.branchExt_differentiableAt n (M.hnbhd_sub n (Ioo_subset_Icc_self hx))).hasDerivAt
    |>.congr_of_eventuallyEq (M.toFun_eventuallyEq_branchExt hx)

lemma differentiableAt_toFun {n : ℕ+} {x : ℝ} (hx : x ∈ M.interval n) :
    DifferentiableAt ℝ M.toFun x :=
  (M.hasDerivAt_toFun hx).differentiableAt

lemma deriv_toFun_eq_deriv_branchExt {n : ℕ+} {x : ℝ} (hx : x ∈ M.interval n) :
    deriv M.toFun x = deriv (M.branchExt n) x :=
  (M.hasDerivAt_toFun hx).deriv

lemma deriv_toFun_bounds {n : ℕ+} {x : ℝ} (hx : x ∈ M.interval n) :
    M.C⁻¹ * ((n : ℕ) : ℝ) ^ M.γ ≤ |deriv M.toFun x| ∧
      |deriv M.toFun x| ≤ M.C * ((n : ℕ) : ℝ) ^ M.γ := by
  rw [M.deriv_toFun_eq_deriv_branchExt hx]
  exact M.hderiv n x (Ioo_subset_Icc_self hx)

lemma deriv_toFun_ne_zero {n : ℕ+} {x : ℝ} (hx : x ∈ M.interval n) :
    deriv M.toFun x ≠ 0 := by
  rw [M.deriv_toFun_eq_deriv_branchExt hx]
  exact M.hext_deriv_ne n x (M.hnbhd_sub n (Ioo_subset_Icc_self hx))

/-- The `n`-fold composition `branchExt (w (n - 1)) ∘ ⋯ ∘ branchExt (w 0)` of `C¹` branch
extensions along a word `w : Fin n → ℕ+`. -/
def branchComp : {n : ℕ} → (Fin n → ℕ+) → ℝ → ℝ
  | 0, _ => id
  | _ + 1, w => M.branchExt (w (Fin.last _)) ∘ branchComp (Fin.init w)

@[simp]
lemma branchComp_zero (w : Fin 0 → ℕ+) : M.branchComp w = id := rfl

lemma branchComp_succ {n : ℕ} (w : Fin (n + 1) → ℕ+) :
    M.branchComp w = M.branchExt (w (Fin.last n)) ∘ M.branchComp (Fin.init w) := rfl

@[simp]
lemma branchComp_one (w : Fin 1 → ℕ+) : M.branchComp w = M.branchExt (w 0) := rfl

@[simp]
lemma branchComp_snoc {n : ℕ} (w : Fin n → ℕ+) (k : ℕ+) :
    M.branchComp (Fin.snoc w k) = M.branchExt k ∘ M.branchComp w := by
  rw [branchComp_succ, Fin.snoc_last, Fin.init_snoc]

lemma branchComp_cons {n : ℕ} (k : ℕ+) (w : Fin n → ℕ+) :
    M.branchComp (Fin.cons k w) = M.branchComp w ∘ M.branchExt k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [M.branchComp_succ (Fin.cons k w), M.branchComp_succ w]
    have hlast : (Fin.cons k w : Fin (n + 2) → ℕ+) (Fin.last (n + 1)) = w (Fin.last n) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    have hinit : Fin.init (Fin.cons k w : Fin (n + 2) → ℕ+) =
        (Fin.cons k (Fin.init w) : Fin (n + 1) → ℕ+) := by
      ext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    rw [hlast, hinit, ih (Fin.init w), Function.comp_assoc]

@[simp]
lemma cylinder_zero (w : Fin 0 → ℕ+) : M.cylinder w = Set.univ := by
  ext x; simp

lemma cylinder_one (w : Fin 1 → ℕ+) : M.cylinder w = M.interval (w 0) := by
  ext x
  simp only [mem_cylinder_iff, Fin.forall_fin_one, Fin.val_zero, Function.iterate_zero, id_eq]

lemma cylinder_snoc {n : ℕ} (w : Fin n → ℕ+) (k : ℕ+) :
    M.cylinder (Fin.snoc w k) = M.cylinder w ∩ (M.toFun^[n]) ⁻¹' M.interval k := by
  ext x
  simp only [mem_cylinder_iff, mem_inter_iff, mem_preimage, Fin.forall_fin_succ']
  simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]

lemma cylinder_succ {n : ℕ} (w : Fin (n + 1) → ℕ+) :
    M.cylinder w = M.cylinder (Fin.init w) ∩ (M.toFun^[n]) ⁻¹' M.interval (w (Fin.last n)) := by
  simpa only [Fin.snoc_init_self] using M.cylinder_snoc (Fin.init w) (w (Fin.last n))

lemma cylinder_snoc_subset {n : ℕ} (w : Fin n → ℕ+) (k : ℕ+) :
    M.cylinder (Fin.snoc w k) ⊆ M.cylinder w := by
  rw [cylinder_snoc]; exact inter_subset_left

lemma closure_cylinder_snoc_subset {n : ℕ} (w : Fin n → ℕ+) (k : ℕ+) :
    closure (M.cylinder (Fin.snoc w k)) ⊆ closure (M.cylinder w) :=
  closure_mono (M.cylinder_snoc_subset w k)

lemma iterate_eqOn_branchComp {n : ℕ} (w : Fin n → ℕ+) :
    EqOn (M.toFun^[n]) (M.branchComp w) (M.cylinder w) := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro x hx
    rw [cylinder_succ] at hx
    rw [Function.iterate_succ_apply', branchComp_succ, Function.comp_apply, ← ih (Fin.init w) hx.1]
    exact M.hext_eq (w (Fin.last n)) hx.2

lemma cylinder_succ_eq_preimage_branchComp {n : ℕ} (w : Fin (n + 1) → ℕ+) :
    M.cylinder w =
      M.cylinder (Fin.init w) ∩ M.branchComp (Fin.init w) ⁻¹' M.interval (w (Fin.last n)) := by
  ext x
  rw [cylinder_succ]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
  · simpa only [mem_preimage, ← M.iterate_eqOn_branchComp (Fin.init w) h1] using h2
  · simpa only [mem_preimage, M.iterate_eqOn_branchComp (Fin.init w) h1] using h2

lemma cylinder_snoc_eq_preimage_branchComp {n : ℕ} (w : Fin n → ℕ+) (k : ℕ+) :
    M.cylinder (Fin.snoc w k) = M.cylinder w ∩ M.branchComp w ⁻¹' M.interval k := by
  simpa only [Fin.init_snoc, Fin.snoc_last] using
    M.cylinder_succ_eq_preimage_branchComp (Fin.snoc w k)

lemma isOpen_and_contDiffOn_branchComp_cylinder {n : ℕ} (w : Fin n → ℕ+) :
    IsOpen (M.cylinder w) ∧ ContDiffOn ℝ 1 (M.branchComp w) (M.cylinder w) := by
  induction n with
  | zero =>
    exact ⟨by rw [cylinder_zero]; exact isOpen_univ, contDiffOn_id⟩
  | succ n ih =>
    obtain ⟨hopen', hc1'⟩ := ih (Fin.init w)
    have hopen : IsOpen (M.cylinder w) := by
      rw [cylinder_succ_eq_preimage_branchComp]
      exact hc1'.continuousOn.isOpen_inter_preimage hopen' (M.isOpen_interval (w (Fin.last n)))
    have hsub : M.cylinder w ⊆ M.cylinder (Fin.init w) := by
      rw [cylinder_succ]; exact inter_subset_left
    have hmaps : MapsTo (M.branchComp (Fin.init w)) (M.cylinder w)
        (M.branchNbhd (w (Fin.last n))) := fun x hx ↦ by
      rw [cylinder_succ_eq_preimage_branchComp] at hx
      exact M.hnbhd_sub (w (Fin.last n)) (Ioo_subset_Icc_self hx.2)
    exact ⟨hopen, (M.hext_c1 (w (Fin.last n))).comp (hc1'.mono hsub) hmaps⟩

lemma isOpen_cylinder {n : ℕ} (w : Fin n → ℕ+) : IsOpen (M.cylinder w) :=
  (M.isOpen_and_contDiffOn_branchComp_cylinder w).1

lemma contDiffOn_branchComp_cylinder {n : ℕ} (w : Fin n → ℕ+) :
    ContDiffOn ℝ 1 (M.branchComp w) (M.cylinder w) :=
  (M.isOpen_and_contDiffOn_branchComp_cylinder w).2

lemma contDiffOn_iterate_cylinder {n : ℕ} (w : Fin n → ℕ+) :
    ContDiffOn ℝ 1 (M.toFun^[n]) (M.cylinder w) :=
  (M.contDiffOn_branchComp_cylinder w).congr (M.iterate_eqOn_branchComp w)

/-! ### Chain rule on cylinders and on the repeller (Section 2.1, Equation (8)) -/

lemma hasDerivAt_iterate_of_mem_cylinder {n : ℕ} {w : Fin n → ℕ+} {x : ℝ}
    (hx : x ∈ M.cylinder w) :
    HasDerivAt (M.toFun^[n]) (∏ j : Fin n, deriv (M.branchExt (w j)) ((M.toFun^[j.1]) x)) x := by
  induction n with
  | zero =>
    simpa only [Function.iterate_zero, Fin.prod_univ_zero] using hasDerivAt_id x
  | succ n ih =>
    rw [cylinder_succ] at hx
    have hcomp := (M.hasDerivAt_toFun hx.2).comp x (ih hx.1)
    rw [← Function.iterate_succ'] at hcomp
    convert hcomp using 1
    rw [Fin.prod_univ_castSucc, mul_comm]; rfl

lemma deriv_iterate_eq_prod_of_mem_cylinder {n : ℕ} {w : Fin n → ℕ+} {x : ℝ}
    (hx : x ∈ M.cylinder w) :
    deriv (M.toFun^[n]) x = ∏ j : Fin n, deriv (M.branchExt (w j)) ((M.toFun^[j.1]) x) :=
  (M.hasDerivAt_iterate_of_mem_cylinder hx).deriv

lemma mem_cylinder_coding {x : ℝ} (hx : x ∈ M.repeller) (n : ℕ) :
    x ∈ M.cylinder (fun j : Fin n ↦ M.coding x j.1) :=
  (mem_cylinder_iff M).mpr fun j ↦ M.mem_interval_coding hx j.1

lemma coding_eq_of_mem_cylinder {n : ℕ} {w : Fin n → ℕ+} {x : ℝ}
    (hx : x ∈ M.cylinder w) (j : Fin n) : M.coding x j.1 = w j :=
  M.coding_eq_of_mem_interval ((mem_cylinder_iff M).mp hx j)

lemma repeller_inter_cylinder_eq {n : ℕ} (w : Fin n → ℕ+) :
    M.repeller ∩ M.cylinder w = {x ∈ M.repeller | ∀ j : Fin n, M.coding x j.1 = w j} := by
  ext x
  refine and_congr_right fun hx ↦ ⟨fun h j ↦ M.coding_eq_of_mem_cylinder h j, fun h ↦ ?_⟩
  rw [mem_cylinder_iff]
  intro j
  rw [← h j]
  exact M.mem_interval_coding hx j.1

lemma hasDerivAt_iterate_of_mem_repeller {x : ℝ} (hx : x ∈ M.repeller) (n : ℕ) :
    HasDerivAt (M.toFun^[n]) (∏ k ∈ Finset.range n, deriv M.toFun ((M.toFun^[k]) x)) x := by
  have h := M.hasDerivAt_iterate_of_mem_cylinder (M.mem_cylinder_coding hx n)
  convert h using 1
  rw [← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun j _ ↦
    M.deriv_toFun_eq_deriv_branchExt (M.mem_interval_coding hx j.1)

lemma differentiableAt_iterate_of_mem_repeller {x : ℝ} (hx : x ∈ M.repeller) (n : ℕ) :
    DifferentiableAt ℝ (M.toFun^[n]) x :=
  (M.hasDerivAt_iterate_of_mem_repeller hx n).differentiableAt

lemma deriv_iterate_eq_prod {x : ℝ} (hx : x ∈ M.repeller) (n : ℕ) :
    deriv (M.toFun^[n]) x = ∏ k ∈ Finset.range n, deriv M.toFun ((M.toFun^[k]) x) :=
  (M.hasDerivAt_iterate_of_mem_repeller hx n).deriv

lemma deriv_iterate_ne_zero_of_mem_repeller {x : ℝ} (hx : x ∈ M.repeller) (n : ℕ) :
    deriv (M.toFun^[n]) x ≠ 0 := by
  rw [M.deriv_iterate_eq_prod hx n]
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ M.deriv_toFun_ne_zero (M.mem_interval_coding hx k)

/-- Chain rule in logarithmic form (`MR_FMWZ.tex`, Equation (8)). -/
theorem log_abs_deriv_iterate {x : ℝ} (hx : x ∈ M.repeller) (n : ℕ) :
    Real.log |deriv (M.toFun^[n]) x| =
      ∑ k ∈ Finset.range n, Real.log |deriv M.toFun ((M.toFun^[k]) x)| := by
  rw [M.deriv_iterate_eq_prod hx n, Finset.abs_prod, Real.log_prod]
  exact fun k _ ↦ abs_ne_zero.mpr (M.deriv_toFun_ne_zero (M.mem_interval_coding hx k))

/-! ### Proposition 2.1 (`MR_FMWZ.tex`, Section 2.1) -/

/-- Proposition 2.1: for any `x ∈ Λ` and `n : ℕ`,
`|\gamma \sum_{k < n} \log a_{k+1}(x) - \log |(T^n)'(x)|| ≤ n \log C`. -/
theorem abs_gamma_mul_logCodingSum_sub_log_deriv_le {x : ℝ} (hx : x ∈ M.repeller) (n : ℕ) :
    |M.γ * M.logCodingSum x n - Real.log (|deriv (M.toFun^[n]) x|)| ≤ (n : ℝ) * Real.log M.C := by
  have hC_pos : 0 < M.C := zero_lt_one.trans M.hC
  have hstep : ∀ k ∈ Finset.range n,
      M.γ * Real.log ((M.coding x k : ℕ) : ℝ) - Real.log M.C ≤
        Real.log |deriv M.toFun ((M.toFun^[k]) x)| ∧
      Real.log |deriv M.toFun ((M.toFun^[k]) x)| ≤
        M.γ * Real.log ((M.coding x k : ℕ) : ℝ) + Real.log M.C := by
    intro k _
    have ha_pos : (0 : ℝ) < ((M.coding x k : ℕ) : ℝ) := Nat.cast_pos.mpr (M.coding x k).pos
    have hp_pos : (0 : ℝ) < ((M.coding x k : ℕ) : ℝ) ^ M.γ := Real.rpow_pos_of_pos ha_pos M.γ
    obtain ⟨hlo, hhi⟩ := M.deriv_toFun_bounds (M.mem_interval_coding hx k)
    have hd_pos : 0 < |deriv M.toFun ((M.toFun^[k]) x)| :=
      lt_of_lt_of_le (mul_pos (inv_pos.mpr hC_pos) hp_pos) hlo
    constructor
    · have h1 := Real.log_le_log (mul_pos (inv_pos.mpr hC_pos) hp_pos) hlo
      rw [Real.log_mul (inv_pos.mpr hC_pos).ne' hp_pos.ne', Real.log_inv, Real.log_rpow ha_pos]
        at h1
      linarith
    · have h2 := Real.log_le_log hd_pos hhi
      rw [Real.log_mul hC_pos.ne' hp_pos.ne', Real.log_rpow ha_pos] at h2
      linarith
  have hsum_def : ∑ k ∈ Finset.range n, Real.log ((M.coding x k : ℕ) : ℝ) = M.logCodingSum x n :=
    rfl
  have hsum_lo : M.γ * M.logCodingSum x n - (n : ℝ) * Real.log M.C ≤
      Real.log |deriv (M.toFun^[n]) x| := by
    rw [M.log_abs_deriv_iterate hx n]
    have h := Finset.sum_le_sum fun k hk ↦ (hstep k hk).1
    rwa [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, hsum_def] at h
  have hsum_hi : Real.log |deriv (M.toFun^[n]) x| ≤
      M.γ * M.logCodingSum x n + (n : ℝ) * Real.log M.C := by
    rw [M.log_abs_deriv_iterate hx n]
    have h := Finset.sum_le_sum fun k hk ↦ (hstep k hk).2
    rwa [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, hsum_def] at h
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-! ### Cylinder geometry and Proposition 2.2 (`MR_FMWZ.tex`, Section 2.2) -/

/-- Left endpoint of the cylinder `M.cylinder w` (`sInf (M.cylinder w)`). -/
noncomputable def cylLeft {n : ℕ} (w : Fin n → ℕ+) : ℝ := sInf (M.cylinder w)

/-- Right endpoint of the cylinder `M.cylinder w` (`sSup (M.cylinder w)`). -/
noncomputable def cylRight {n : ℕ} (w : Fin n → ℕ+) : ℝ := sSup (M.cylinder w)

private lemma image_Icc_and_Ioo_of_strictMonoOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hmono : StrictMonoOn f (Icc a b)) :
    f '' Icc a b = Icc (f a) (f b) ∧ f '' Ioo a b = Ioo (f a) (f b) := by
  refine ⟨Subset.antisymm ?_ (intermediate_value_Icc hab.le hcont), Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hmono.monotoneOn (left_mem_Icc.mpr hab.le) hx hx.1,
      hmono.monotoneOn hx (right_mem_Icc.mpr hab.le) hx.2⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hmono (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hx) hx.1,
      hmono (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hab.le) hx.2⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hab.le hcont (Ioo_subset_Icc_self hy)
    exact ⟨x, ⟨lt_of_le_of_ne hx.1 (fun h ↦ hy.1.ne (h ▸ rfl)),
      lt_of_le_of_ne hx.2 (fun h ↦ hy.2.ne (h ▸ rfl))⟩, rfl⟩

private lemma image_Icc_and_Ioo_of_strictAntiOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hanti : StrictAntiOn f (Icc a b)) :
    f '' Icc a b = Icc (f b) (f a) ∧ f '' Ioo a b = Ioo (f b) (f a) := by
  refine ⟨Subset.antisymm ?_ (intermediate_value_Icc' hab.le hcont), Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hanti.antitoneOn hx (right_mem_Icc.mpr hab.le) hx.2,
      hanti.antitoneOn (left_mem_Icc.mpr hab.le) hx hx.1⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hanti (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hab.le) hx.2,
      hanti (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hx) hx.1⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc' hab.le hcont (Ioo_subset_Icc_self hy)
    exact ⟨x, ⟨lt_of_le_of_ne hx.1 (fun h ↦ hy.2.ne (h ▸ rfl)),
      lt_of_le_of_ne hx.2 (fun h ↦ hy.1.ne (h ▸ rfl))⟩, rfl⟩

private lemma preimage_subinterval_of_strictMonoOn_or_strictAntiOn {f : ℝ → ℝ}
    {a' b' c d : ℝ} (hcd : c < d) (h0c : 0 ≤ c) (hd1 : d ≤ 1)
    (hcont : ContinuousOn f (Icc a' b'))
    (hmono : StrictMonoOn f (Icc a' b') ∨ StrictAntiOn f (Icc a' b'))
    (himg : f '' Icc a' b' = Icc (0 : ℝ) 1) :
    ∃ a b : ℝ, a' ≤ a ∧ a < b ∧ b ≤ b' ∧
      Ioo a' b' ∩ f ⁻¹' Ioo c d = Ioo a b ∧
      f '' Ioo a b = Ioo c d ∧ f '' Icc a b = Icc c d := by
  obtain ⟨u, hu, hfu⟩ : c ∈ f '' Icc a' b' := himg.symm ▸ ⟨h0c, hcd.le.trans hd1⟩
  obtain ⟨v, hv, hfv⟩ : d ∈ f '' Icc a' b' := himg.symm ▸ ⟨h0c.trans hcd.le, hd1⟩
  rcases hmono with hinc | hdec
  · have huv : u < v := by
      by_contra hle; push Not at hle
      linarith [hinc.monotoneOn hv hu hle, hfu, hfv]
    have hsub : Icc u v ⊆ Icc a' b' := Icc_subset_Icc hu.1 hv.2
    obtain ⟨hIcc, hIoo⟩ := image_Icc_and_Ioo_of_strictMonoOn huv (hcont.mono hsub) (hinc.mono hsub)
    rw [hfu, hfv] at hIcc hIoo
    refine ⟨u, v, hu.1, huv, hv.2, ?_, hIoo, hIcc⟩
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioo]
    refine ⟨fun ⟨hx', hfx⟩ ↦ ⟨by_contra fun hle ↦ ?_, by_contra fun hle ↦ ?_⟩,
      fun hx ↦ ⟨⟨lt_of_le_of_lt hu.1 hx.1, lt_of_lt_of_le hx.2 hv.2⟩,
        ⟨hfu ▸ hinc hu (hsub (Ioo_subset_Icc_self hx)) hx.1,
         hfv ▸ hinc (hsub (Ioo_subset_Icc_self hx)) hv hx.2⟩⟩⟩
    · push Not at hle; linarith [hinc.monotoneOn (Ioo_subset_Icc_self hx') hu hle, hfu, hfx.1]
    · push Not at hle; linarith [hinc.monotoneOn hv (Ioo_subset_Icc_self hx') hle, hfv, hfx.2]
  · have hvu : v < u := by
      by_contra hle; push Not at hle
      linarith [hdec.antitoneOn hu hv hle, hfu, hfv]
    have hsub : Icc v u ⊆ Icc a' b' := Icc_subset_Icc hv.1 hu.2
    obtain ⟨hIcc, hIoo⟩ := image_Icc_and_Ioo_of_strictAntiOn hvu (hcont.mono hsub) (hdec.mono hsub)
    rw [hfu, hfv] at hIcc hIoo
    refine ⟨v, u, hv.1, hvu, hu.2, ?_, hIoo, hIcc⟩
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioo]
    refine ⟨fun ⟨hx', hfx⟩ ↦ ⟨by_contra fun hle ↦ ?_, by_contra fun hle ↦ ?_⟩,
      fun hx ↦ ⟨⟨lt_of_le_of_lt hv.1 hx.1, lt_of_lt_of_le hx.2 hu.2⟩,
        ⟨hfu ▸ hdec (hsub (Ioo_subset_Icc_self hx)) hu hx.2,
         hfv ▸ hdec hv (hsub (Ioo_subset_Icc_self hx)) hx.1⟩⟩⟩
    · push Not at hle; linarith [hdec.antitoneOn (Ioo_subset_Icc_self hx') hv hle, hfv, hfx.2]
    · push Not at hle; linarith [hdec.antitoneOn hu (Ioo_subset_Icc_self hx') hle, hfu, hfx.1]

private lemma strictMono_or_strictAnti_comp {f g : ℝ → ℝ} {s t : Set ℝ}
    (hf : StrictMonoOn f s ∨ StrictAntiOn f s) (hg : StrictMonoOn g t ∨ StrictAntiOn g t)
    (hmaps : MapsTo f s t) :
    StrictMonoOn (g ∘ f) s ∨ StrictAntiOn (g ∘ f) s := by
  rcases hf with hfi | hfd <;> rcases hg with hgi | hgd
  · exact Or.inl fun x hx y hy hxy ↦ hgi (hmaps hx) (hmaps hy) (hfi hx hy hxy)
  · exact Or.inr fun x hx y hy hxy ↦ hgd (hmaps hx) (hmaps hy) (hfi hx hy hxy)
  · exact Or.inr fun x hx y hy hxy ↦ hgi (hmaps hy) (hmaps hx) (hfd hx hy hxy)
  · exact Or.inl fun x hx y hy hxy ↦ hgd (hmaps hy) (hmaps hx) (hfd hx hy hxy)

private lemma cylinder_geom_aux : ∀ (m : ℕ) (w : Fin (m + 1) → ℕ+),
    ∃ (a b : ℝ) (U : Set ℝ),
      0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      M.cylinder w = Ioo a b ∧
      IsOpen U ∧ Icc a b ⊆ U ∧
      ContDiffOn ℝ 1 (M.branchComp w) U ∧
      (StrictMonoOn (M.branchComp w) (Icc a b) ∨ StrictAntiOn (M.branchComp w) (Icc a b)) ∧
      M.branchComp w '' Ioo a b = Ioo (0 : ℝ) 1 ∧
      M.branchComp w '' Icc a b = Icc (0 : ℝ) 1 ∧
      ∀ x ∈ Icc a b,
        M.C⁻¹ ^ (m + 1) * (∏ j : Fin (m + 1), ((w j : ℕ) : ℝ)) ^ M.γ ≤
          |deriv (M.branchComp w) x| ∧
        |deriv (M.branchComp w) x| ≤
          M.C ^ (m + 1) * (∏ j : Fin (m + 1), ((w j : ℕ) : ℝ)) ^ M.γ := by
  intro m
  induction m with
  | zero =>
    intro w
    refine ⟨M.l (w 0), M.r (w 0), M.branchNbhd (w 0),
      M.l_nonneg (w 0), M.l_lt_r (w 0), M.r_le_one (w 0),
      M.cylinder_one w, M.hnbhd_open (w 0), M.hnbhd_sub (w 0), M.hext_c1 (w 0),
      (M.branchExt_strictMonoOn_or_strictAntiOn (w 0)).imp (·.2) (·.2),
      (M.image_interval_eq_Ioo (w 0)).2.1, (M.image_interval_eq_Ioo (w 0)).2.2, ?_⟩
    intro x hx
    have hprod : (∏ j : Fin (0 + 1), ((w j : ℕ) : ℝ)) = ((w 0 : ℕ) : ℝ) := by simp
    simpa only [branchComp_one, zero_add, pow_one, hprod] using M.hderiv (w 0) x hx
  | succ m ih =>
    intro w
    set w' := Fin.init w
    set k := w (Fin.last (m + 1))
    obtain ⟨a', b', U', h0a', _, hb'1, hcyl', hU'_open, hIcc'_sub, hc1', hmono',
      _, himg'_Icc, hderiv'⟩ := ih w'
    have hcont' : ContinuousOn (M.branchComp w') (Icc a' b') := hc1'.continuousOn.mono hIcc'_sub
    obtain ⟨a, b, ha'a, hab, hbb', hpre, hIoo_k, hIcc_k⟩ :=
      preimage_subinterval_of_strictMonoOn_or_strictAntiOn (M.l_lt_r k)
        (M.l_nonneg k) (M.r_le_one k) hcont' hmono' himg'_Icc
    have hIcc_sub' : Icc a b ⊆ Icc a' b' := Icc_subset_Icc ha'a hbb'
    have hcyl : M.cylinder w = Ioo a b := by
      rw [cylinder_succ_eq_preimage_branchComp, hcyl']; exact hpre
    set U := U' ∩ M.branchComp w' ⁻¹' M.branchNbhd k
    have hU_open : IsOpen U := hc1'.continuousOn.isOpen_inter_preimage hU'_open (M.hnbhd_open k)
    have hmaps_Icc : MapsTo (M.branchComp w') (Icc a b) (Icc (M.l k) (M.r k)) := fun x hx ↦
      hIcc_k ▸ mem_image_of_mem _ hx
    have hIcc_sub : Icc a b ⊆ U := fun x hx ↦
      ⟨hIcc'_sub (hIcc_sub' hx), M.hnbhd_sub k (hmaps_Icc hx)⟩
    have hc1 : ContDiffOn ℝ 1 (M.branchComp w) U :=
      (M.hext_c1 k).comp (hc1'.mono inter_subset_left) inter_subset_right
    have hmono : StrictMonoOn (M.branchComp w) (Icc a b) ∨
        StrictAntiOn (M.branchComp w) (Icc a b) :=
      strictMono_or_strictAnti_comp
        (hmono'.imp (fun h ↦ h.mono hIcc_sub') (fun h ↦ h.mono hIcc_sub'))
        ((M.branchExt_strictMonoOn_or_strictAntiOn k).imp (·.2) (·.2)) hmaps_Icc
    have himg_Ioo : M.branchComp w '' Ioo a b = Ioo (0 : ℝ) 1 := by
      rw [branchComp_succ, image_comp, hIoo_k]; exact (M.image_interval_eq_Ioo k).2.1
    have himg_Icc : M.branchComp w '' Icc a b = Icc (0 : ℝ) 1 := by
      rw [branchComp_succ, image_comp, hIcc_k]; exact (M.image_interval_eq_Ioo k).2.2
    refine ⟨a, b, U, h0a'.trans ha'a, hab, hbb'.trans hb'1, hcyl, hU_open, hIcc_sub, hc1, hmono,
      himg_Ioo, himg_Icc, ?_⟩
    intro x hx
    have hdiff' : DifferentiableAt ℝ (M.branchComp w') x :=
      (hc1'.differentiableOn one_ne_zero).differentiableAt
        (hU'_open.mem_nhds (hIcc'_sub (hIcc_sub' hx)))
    have hdiff_k : DifferentiableAt ℝ (M.branchExt k) (M.branchComp w' x) :=
      M.branchExt_differentiableAt k (M.hnbhd_sub k (hmaps_Icc hx))
    have hderiv_eq : deriv (M.branchComp w) x =
        deriv (M.branchExt k) (M.branchComp w' x) * deriv (M.branchComp w') x :=
      deriv_comp x hdiff_k hdiff'
    obtain ⟨hlo', hhi'⟩ := hderiv' x (hIcc_sub' hx)
    obtain ⟨hlo_k, hhi_k⟩ := M.hderiv k (M.branchComp w' x) (hmaps_Icc hx)
    have hP'_nonneg : 0 ≤ ∏ j : Fin (m + 1), ((w' j : ℕ) : ℝ) :=
      Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hk_nonneg : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
    have hC_pos : 0 < M.C := zero_lt_one.trans M.hC
    have hprod_eq : (∏ j : Fin (m + 2), ((w j : ℕ) : ℝ)) ^ M.γ =
        (∏ j : Fin (m + 1), ((w' j : ℕ) : ℝ)) ^ M.γ * ((k : ℕ) : ℝ) ^ M.γ := by
      rw [Fin.prod_univ_castSucc]
      exact Real.mul_rpow hP'_nonneg hk_nonneg
    rw [hderiv_eq, abs_mul, hprod_eq]
    constructor
    · calc
        M.C⁻¹ ^ (m + 2) * ((∏ j : Fin (m + 1), ((w' j : ℕ) : ℝ)) ^ M.γ * ((k : ℕ) : ℝ) ^ M.γ)
          = (M.C⁻¹ * ((k : ℕ) : ℝ) ^ M.γ) *
              (M.C⁻¹ ^ (m + 1) * (∏ j : Fin (m + 1), ((w' j : ℕ) : ℝ)) ^ M.γ) := by
            rw [pow_succ]; ring
        _ ≤ |deriv (M.branchExt k) (M.branchComp w' x)| * |deriv (M.branchComp w') x| :=
            mul_le_mul hlo_k hlo' (mul_nonneg (pow_nonneg (inv_nonneg.mpr hC_pos.le) _)
              (Real.rpow_nonneg hP'_nonneg _)) (abs_nonneg _)
    · calc
        |deriv (M.branchExt k) (M.branchComp w' x)| * |deriv (M.branchComp w') x|
          ≤ (M.C * ((k : ℕ) : ℝ) ^ M.γ) *
              (M.C ^ (m + 1) * (∏ j : Fin (m + 1), ((w' j : ℕ) : ℝ)) ^ M.γ) :=
            mul_le_mul hhi_k hhi' (abs_nonneg _)
              (mul_nonneg hC_pos.le (Real.rpow_nonneg hk_nonneg _))
        _ = M.C ^ (m + 2) *
              ((∏ j : Fin (m + 1), ((w' j : ℕ) : ℝ)) ^ M.γ * ((k : ℕ) : ℝ) ^ M.γ) := by
            rw [pow_succ]; ring

private lemma cylEndpoints_of_eq_Ioo {n : ℕ} {w : Fin n → ℕ+} {a b : ℝ}
    (hab : a < b) (hcyl : M.cylinder w = Ioo a b) :
    M.cylLeft w = a ∧ M.cylRight w = b := by
  rw [cylLeft, cylRight, hcyl, csInf_Ioo hab, csSup_Ioo hab]; exact ⟨rfl, rfl⟩

lemma cylinder_geom_props {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) :
    0 ≤ M.cylLeft w ∧ M.cylLeft w < M.cylRight w ∧ M.cylRight w ≤ 1 ∧
      M.cylinder w = Ioo (M.cylLeft w) (M.cylRight w) ∧
      (∃ U : Set ℝ, IsOpen U ∧ Icc (M.cylLeft w) (M.cylRight w) ⊆ U ∧
        ContDiffOn ℝ 1 (M.branchComp w) U) ∧
      (StrictMonoOn (M.branchComp w) (Icc (M.cylLeft w) (M.cylRight w)) ∨
        StrictAntiOn (M.branchComp w) (Icc (M.cylLeft w) (M.cylRight w))) ∧
      M.branchComp w '' Ioo (M.cylLeft w) (M.cylRight w) = Ioo (0 : ℝ) 1 ∧
      M.branchComp w '' Icc (M.cylLeft w) (M.cylRight w) = Icc (0 : ℝ) 1 ∧
      ∀ x ∈ Icc (M.cylLeft w) (M.cylRight w),
        M.C⁻¹ ^ n * (∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ M.γ ≤ |deriv (M.branchComp w) x| ∧
        |deriv (M.branchComp w) x| ≤ M.C ^ n * (∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ M.γ := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨a, b, U, h0a, hab, hb1, hcyl, hU_open, hIcc_sub, hc1, hmono, himg_Ioo, himg_Icc,
      hderiv⟩ := M.cylinder_geom_aux m w
    obtain ⟨hl, hr⟩ := M.cylEndpoints_of_eq_Ioo hab hcyl
    rw [hl, hr]
    exact ⟨h0a, hab, hb1, hcyl, ⟨U, hU_open, hIcc_sub, hc1⟩, hmono, himg_Ioo, himg_Icc, hderiv⟩

lemma cylLeft_nonneg {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) : 0 ≤ M.cylLeft w :=
  (M.cylinder_geom_props hn w).1

lemma cylLeft_lt_cylRight {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) : M.cylLeft w < M.cylRight w :=
  (M.cylinder_geom_props hn w).2.1

lemma cylRight_le_one {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) : M.cylRight w ≤ 1 :=
  (M.cylinder_geom_props hn w).2.2.1

lemma cylinder_eq_Ioo {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) :
    M.cylinder w = Ioo (M.cylLeft w) (M.cylRight w) :=
  (M.cylinder_geom_props hn w).2.2.2.1

lemma cylinder_isOpen_Ioo {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ M.cylinder w = Ioo a b :=
  ⟨M.cylLeft w, M.cylRight w, M.cylLeft_nonneg hn w, M.cylLeft_lt_cylRight hn w,
    M.cylRight_le_one hn w, M.cylinder_eq_Ioo hn w⟩

lemma closure_cylinder_eq_Icc {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) :
    closure (M.cylinder w) = Icc (M.cylLeft w) (M.cylRight w) := by
  rw [M.cylinder_eq_Ioo hn w, closure_Ioo (M.cylLeft_lt_cylRight hn w).ne]

lemma cylinder_nonempty {n : ℕ} (w : Fin n → ℕ+) : (M.cylinder w).Nonempty := by
  cases n with
  | zero => rw [cylinder_zero]; exact univ_nonempty
  | succ m =>
    rw [M.cylinder_eq_Ioo (Nat.succ_pos m) w]
    exact nonempty_Ioo.mpr (M.cylLeft_lt_cylRight (Nat.succ_pos m) w)

lemma cylLeft_one (w : Fin 1 → ℕ+) : M.cylLeft w = M.l (w 0) :=
  (M.cylEndpoints_of_eq_Ioo (M.l_lt_r (w 0)) (M.cylinder_one w)).1

lemma cylRight_one (w : Fin 1 → ℕ+) : M.cylRight w = M.r (w 0) :=
  (M.cylEndpoints_of_eq_Ioo (M.l_lt_r (w 0)) (M.cylinder_one w)).2

lemma exists_isOpen_contDiffOn_branchComp {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) :
    ∃ U : Set ℝ, IsOpen U ∧ Icc (M.cylLeft w) (M.cylRight w) ⊆ U ∧
      ContDiffOn ℝ 1 (M.branchComp w) U :=
  (M.cylinder_geom_props hn w).2.2.2.2.1

lemma contDiffOn_branchComp_closure_cylinder {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) :
    ContDiffOn ℝ 1 (M.branchComp w) (Icc (M.cylLeft w) (M.cylRight w)) := by
  obtain ⟨U, _, hsub, hc1⟩ := M.exists_isOpen_contDiffOn_branchComp hn w
  exact hc1.mono hsub

lemma branchComp_strictMonoOn_or_strictAntiOn {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) :
    StrictMonoOn (M.branchComp w) (Icc (M.cylLeft w) (M.cylRight w)) ∨
      StrictAntiOn (M.branchComp w) (Icc (M.cylLeft w) (M.cylRight w)) :=
  (M.cylinder_geom_props hn w).2.2.2.2.2.1

lemma image_branchComp_Ioo {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) :
    M.branchComp w '' Ioo (M.cylLeft w) (M.cylRight w) = Ioo (0 : ℝ) 1 :=
  (M.cylinder_geom_props hn w).2.2.2.2.2.2.1

lemma image_branchComp_Icc {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) :
    M.branchComp w '' Icc (M.cylLeft w) (M.cylRight w) = Icc (0 : ℝ) 1 :=
  (M.cylinder_geom_props hn w).2.2.2.2.2.2.2.1

lemma branchComp_bijOn_Icc {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) :
    BijOn (M.branchComp w) (Icc (M.cylLeft w) (M.cylRight w)) (Icc (0 : ℝ) 1) := by
  have himg := M.image_branchComp_Icc hn w
  have hinj : InjOn (M.branchComp w) (Icc (M.cylLeft w) (M.cylRight w)) :=
    (M.branchComp_strictMonoOn_or_strictAntiOn hn w).elim StrictMonoOn.injOn StrictAntiOn.injOn
  exact ⟨fun _ hx ↦ himg ▸ mem_image_of_mem _ hx, hinj, by rw [SurjOn, himg]⟩

lemma branchComp_bijOn_Ioo {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) :
    BijOn (M.branchComp w) (Ioo (M.cylLeft w) (M.cylRight w)) (Ioo (0 : ℝ) 1) := by
  have himg := M.image_branchComp_Ioo hn w
  have hinj : InjOn (M.branchComp w) (Ioo (M.cylLeft w) (M.cylRight w)) :=
    (M.branchComp_bijOn_Icc hn w).injOn.mono Ioo_subset_Icc_self
  exact ⟨fun _ hx ↦ himg ▸ mem_image_of_mem _ hx, hinj, by rw [SurjOn, himg]⟩

lemma deriv_branchComp_bounds {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) {x : ℝ}
    (hx : x ∈ Icc (M.cylLeft w) (M.cylRight w)) :
    M.C⁻¹ ^ n * (∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ M.γ ≤ |deriv (M.branchComp w) x| ∧
      |deriv (M.branchComp w) x| ≤ M.C ^ n * (∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ M.γ :=
  (M.cylinder_geom_props hn w).2.2.2.2.2.2.2.2 x hx

lemma diam_cylinder_eq {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) :
    Metric.diam (M.cylinder w) = M.cylRight w - M.cylLeft w := by
  rw [M.cylinder_eq_Ioo hn w, Real.diam_Ioo (M.cylLeft_lt_cylRight hn w).le]

lemma diam_closure_cylinder_eq {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) :
    Metric.diam (closure (M.cylinder w)) = Metric.diam (M.cylinder w) := by
  rw [M.closure_cylinder_eq_Icc hn w, Real.diam_Icc (M.cylLeft_lt_cylRight hn w).le,
    M.diam_cylinder_eq hn w]

lemma ediam_cylinder_eq {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) :
    Metric.ediam (M.cylinder w) = ENNReal.ofReal (Metric.diam (M.cylinder w)) := by
  rw [M.diam_cylinder_eq hn w, M.cylinder_eq_Ioo hn w, Real.ediam_Ioo]

lemma ediam_closure_cylinder_eq {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) :
    Metric.ediam (closure (M.cylinder w)) = ENNReal.ofReal (Metric.diam (M.cylinder w)) := by
  rw [M.diam_cylinder_eq hn w, M.closure_cylinder_eq_Icc hn w, Real.ediam_Icc]

lemma diam_cylinder_pos {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) :
    0 < Metric.diam (M.cylinder w) := by
  rw [M.diam_cylinder_eq hn w]
  exact sub_pos.mpr (M.cylLeft_lt_cylRight hn w)

private lemma endpoints_of_image_Ioo {f : ℝ → ℝ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hcont : ContinuousOn f (Icc a b)) (himg : f '' Ioo a b = Ioo c d) :
    (StrictMonoOn f (Icc a b) → f a = c ∧ f b = d) ∧
      (StrictAntiOn f (Icc a b) → f b = c ∧ f a = d) := by
  constructor
  · intro hinc
    obtain ⟨_, hIoo⟩ := image_Icc_and_Ioo_of_strictMonoOn hab hcont hinc
    have heq : Ioo (f a) (f b) = Ioo c d := hIoo.symm.trans himg
    have hlt : f a < f b := hinc (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
    exact ⟨by simpa only [csInf_Ioo hlt, csInf_Ioo hcd] using congrArg sInf heq,
      by simpa only [csSup_Ioo hlt, csSup_Ioo hcd] using congrArg sSup heq⟩
  · intro hdec
    obtain ⟨_, hIoo⟩ := image_Icc_and_Ioo_of_strictAntiOn hab hcont hdec
    have heq : Ioo (f b) (f a) = Ioo c d := hIoo.symm.trans himg
    have hlt : f b < f a := hdec (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
    exact ⟨by simpa only [csInf_Ioo hlt, csInf_Ioo hcd] using congrArg sInf heq,
      by simpa only [csSup_Ioo hlt, csSup_Ioo hcd] using congrArg sSup heq⟩

/-- Proposition 2.2: for `n ≥ 1` and `w : Fin n → ℕ+`, the diameter of `M.cylinder w`
satisfies `C^{-n} / (∏ w_j)^γ ≤ diam (M.cylinder w) ≤ C^n / (∏ w_j)^γ`. -/
theorem cylinder_diam_bounds {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) :
    M.C⁻¹ ^ n / (∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ M.γ ≤ Metric.diam (M.cylinder w) ∧
      Metric.diam (M.cylinder w) ≤ M.C ^ n / (∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ M.γ := by
  set a := M.cylLeft w
  set b := M.cylRight w
  have hab : a < b := M.cylLeft_lt_cylRight hn w
  obtain ⟨U, _, hIcc_sub, hc1⟩ := M.exists_isOpen_contDiffOn_branchComp hn w
  have hcont : ContinuousOn (M.branchComp w) (Icc a b) := hc1.continuousOn.mono hIcc_sub
  have hdiff : DifferentiableOn ℝ (M.branchComp w) (Ioo a b) :=
    (hc1.differentiableOn one_ne_zero).mono (Ioo_subset_Icc_self.trans hIcc_sub)
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (M.branchComp w) hab hcont hdiff
  have habs_end : |M.branchComp w b - M.branchComp w a| = 1 := by
    have hend := endpoints_of_image_Ioo hab zero_lt_one hcont (M.image_branchComp_Ioo hn w)
    rcases M.branchComp_strictMonoOn_or_strictAntiOn hn w with hinc | hdec
    · obtain ⟨ha0, hb1⟩ := hend.1 hinc; rw [ha0, hb1]; norm_num
    · obtain ⟨hb0, ha1⟩ := hend.2 hdec; rw [hb0, ha1]; norm_num
  have hderiv_abs : |deriv (M.branchComp w) c| = (b - a)⁻¹ := by
    rw [hslope, abs_div, habs_end, abs_of_pos (sub_pos.mpr hab), one_div]
  obtain ⟨hlo, hhi⟩ := M.deriv_branchComp_bounds hn w (Ioo_subset_Icc_self hc)
  have hC_pos : 0 < M.C := zero_lt_one.trans M.hC
  have hPγ_pos : 0 < (∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ M.γ :=
    Real.rpow_pos_of_pos (Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (w j).pos) M.γ
  have hlo_pos : 0 < M.C⁻¹ ^ n * (∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ M.γ :=
    mul_pos (pow_pos (inv_pos.mpr hC_pos) n) hPγ_pos
  have hd_pos : 0 < |deriv (M.branchComp w) c| := lt_of_lt_of_le hlo_pos hlo
  rw [M.diam_cylinder_eq hn w,
    show b - a = |deriv (M.branchComp w) c|⁻¹ by rw [hderiv_abs, inv_inv]]
  constructor
  · calc
      M.C⁻¹ ^ n / (∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ M.γ
        = (M.C ^ n * (∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ M.γ)⁻¹ := by
          rw [mul_inv, inv_pow, div_eq_mul_inv]
      _ ≤ |deriv (M.branchComp w) c|⁻¹ := inv_anti₀ hd_pos hhi
  · calc
      |deriv (M.branchComp w) c|⁻¹
        ≤ (M.C⁻¹ ^ n * (∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ M.γ)⁻¹ := inv_anti₀ hlo_pos hlo
      _ = M.C ^ n / (∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ M.γ := by
          rw [mul_inv, inv_pow, inv_inv, div_eq_mul_inv]

theorem volume_cylinder_eq {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) :
    volume (M.cylinder w) = ENNReal.ofReal (Metric.diam (M.cylinder w)) := by
  rw [M.diam_cylinder_eq hn w, M.cylinder_eq_Ioo hn w, Real.volume_Ioo]

theorem pairwise_disjoint_cylinder (n : ℕ) :
    Pairwise fun w₁ w₂ : Fin n → ℕ+ ↦ Disjoint (M.cylinder w₁) (M.cylinder w₂) := by
  intro w₁ w₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨j, hj⟩ : ∃ j : Fin n, w₁ j ≠ w₂ j := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  exact Set.disjoint_left.mp (M.hdisj hj)
    ((mem_cylinder_iff M).mp hx₁ j) ((mem_cylinder_iff M).mp hx₂ j)

/-! ### Sub-cylinder nesting, boundary containment, separation, and contiguous unions -/

lemma image_branchComp_snoc_Ioo {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) (k : ℕ+) :
    M.branchComp w '' Ioo (M.cylLeft (Fin.snoc w k)) (M.cylRight (Fin.snoc w k)) =
      Ioo (M.l k) (M.r k) := by
  rw [← M.cylinder_eq_Ioo (Nat.succ_pos n) (Fin.snoc w k),
    M.cylinder_snoc_eq_preimage_branchComp w k, image_inter_preimage,
    M.cylinder_eq_Ioo hn w, M.image_branchComp_Ioo hn w,
    inter_eq_right.mpr (M.interval_subset_Ioo_zero_one k)]
  rfl

lemma image_branchComp_snoc_Icc {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) (k : ℕ+) :
    M.branchComp w '' Icc (M.cylLeft (Fin.snoc w k)) (M.cylRight (Fin.snoc w k)) =
      Icc (M.l k) (M.r k) := by
  have hsub : Icc (M.cylLeft (Fin.snoc w k)) (M.cylRight (Fin.snoc w k)) ⊆
      Icc (M.cylLeft w) (M.cylRight w) := by
    rw [← M.closure_cylinder_eq_Icc (Nat.succ_pos n) (Fin.snoc w k),
      ← M.closure_cylinder_eq_Icc hn w]
    exact M.closure_cylinder_snoc_subset w k
  have hab := M.cylLeft_lt_cylRight (Nat.succ_pos n) (Fin.snoc w k)
  have hcont := (M.contDiffOn_branchComp_closure_cylinder hn w).continuousOn.mono hsub
  have hend := endpoints_of_image_Ioo hab (M.l_lt_r k) hcont (M.image_branchComp_snoc_Ioo hn w k)
  rcases M.branchComp_strictMonoOn_or_strictAntiOn hn w with hinc | hdec
  · obtain ⟨hl, hr⟩ := hend.1 (hinc.mono hsub)
    rw [(image_Icc_and_Ioo_of_strictMonoOn hab hcont (hinc.mono hsub)).1, hl, hr]
  · obtain ⟨hl, hr⟩ := hend.2 (hdec.mono hsub)
    rw [(image_Icc_and_Ioo_of_strictAntiOn hab hcont (hdec.mono hsub)).1, hl, hr]

/-- Every boundary point of a cylinder `M.cylinder w` lies in the countable boundary set
`M.boundarySet` (without requiring `IsFullInterval`). -/
theorem closure_cylinder_sdiff_cylinder_subset_boundarySet {n : ℕ} (w : Fin n → ℕ+) :
    closure (M.cylinder w) \ M.cylinder w ⊆ M.boundarySet := by
  induction n with
  | zero => rw [cylinder_zero, closure_univ, sdiff_self]; exact empty_subset _
  | succ m ih =>
    intro x ⟨hxcl, hxnot⟩
    have hx_dom : x ∈ M.domain := by
      have hsub : M.cylinder w ⊆ M.interval (w 0) := fun y hy ↦ by
        simpa using (mem_cylinder_iff M).mp hy 0
      rw [domain_def]
      exact mem_iUnion.mpr ⟨w 0, closure_mono hsub hxcl⟩
    cases m with
    | zero =>
      rw [cylinder_one] at hxcl hxnot
      refine ⟨hx_dom, mem_iUnion.mpr ⟨0, ?_, Or.inr (mem_iUnion.mpr ⟨w 0, ?_⟩)⟩⟩
      · exact mem_iInter.mpr fun j ↦ mem_iInter.mpr fun hj ↦ (Nat.not_lt_zero j hj).elim
      · rw [Function.iterate_zero, id_eq, frontier, (M.isOpen_interval (w 0)).interior_eq]
        exact ⟨hxcl, hxnot⟩
    | succ m =>
      set w' := Fin.init w
      set k := w (Fin.last (m + 1))
      have hw_eq : w = Fin.snoc w' k := (Fin.snoc_init_self w).symm
      by_cases hxw' : x ∈ M.cylinder w'
      · refine ⟨hx_dom, mem_iUnion.mpr ⟨m + 1, ?_, Or.inr (mem_iUnion.mpr ⟨k, ?_⟩)⟩⟩
        · exact mem_iInter.mpr fun j ↦ mem_iInter.mpr fun hj ↦
            (mem_openUnion_iff M).mpr ⟨w' ⟨j, hj⟩, (mem_cylinder_iff M).mp hxw' ⟨j, hj⟩⟩
        · rw [frontier, (M.isOpen_interval k).interior_eq]
          refine ⟨?_, fun hmem ↦ hxnot (by rw [cylinder_succ]; exact ⟨hxw', hmem⟩)⟩
          rw [M.iterate_eqOn_branchComp w' hxw', M.closure_interval_eq_Icc k]
          rw [hw_eq, M.closure_cylinder_eq_Icc (Nat.succ_pos (m + 1))] at hxcl
          rw [← M.image_branchComp_snoc_Icc (Nat.succ_pos m) w' k]
          exact mem_image_of_mem _ hxcl
      · exact ih w' ⟨by rw [hw_eq] at hxcl; exact M.closure_cylinder_snoc_subset w' k hxcl, hxw'⟩

/-- The sub-cylinders `M.cylinder (Fin.snoc w k)` (`k : ℕ+`) are arranged consecutively either
strictly left-to-right or strictly right-to-left. -/
theorem cylEndpoints_snoc_leftToRight_or_rightToLeft {n : ℕ} (w : Fin n → ℕ+) :
    (∀ k : ℕ+, M.cylRight (Fin.snoc w k) = M.cylLeft (Fin.snoc w (k + 1))) ∨
      (∀ k : ℕ+, M.cylLeft (Fin.snoc w k) = M.cylRight (Fin.snoc w (k + 1))) := by
  cases n with
  | zero =>
    have h0 : ∀ k : ℕ+, (Fin.snoc w k : Fin 1 → ℕ+) 0 = k := fun k ↦
      Fin.snoc_last (α := fun _ ↦ ℕ+) k w
    have hL : ∀ k : ℕ+, M.cylLeft (Fin.snoc w k) = M.l k := fun k ↦ by
      rw [M.cylLeft_one (Fin.snoc w k), h0 k]
    have hR : ∀ k : ℕ+, M.cylRight (Fin.snoc w k) = M.r k := fun k ↦ by
      rw [M.cylRight_one (Fin.snoc w k), h0 k]
    simpa only [hL, hR] using M.leftToRight_or_rightToLeft
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_pos m
    have hinj := (M.branchComp_bijOn_Icc hn w).injOn
    have hsub : ∀ k : ℕ+, Icc (M.cylLeft (Fin.snoc w k)) (M.cylRight (Fin.snoc w k)) ⊆
        Icc (M.cylLeft w) (M.cylRight w) := fun k ↦ by
      rw [← M.closure_cylinder_eq_Icc (Nat.succ_pos (m + 1)), ← M.closure_cylinder_eq_Icc hn]
      exact M.closure_cylinder_snoc_subset w k
    have hmemL : ∀ k : ℕ+, M.cylLeft (Fin.snoc w k) ∈ Icc (M.cylLeft w) (M.cylRight w) :=
      fun k ↦ hsub k (left_mem_Icc.mpr (M.cylLeft_lt_cylRight (Nat.succ_pos (m + 1)) _).le)
    have hmemR : ∀ k : ℕ+, M.cylRight (Fin.snoc w k) ∈ Icc (M.cylLeft w) (M.cylRight w) :=
      fun k ↦ hsub k (right_mem_Icc.mpr (M.cylLeft_lt_cylRight (Nat.succ_pos (m + 1)) _).le)
    have hcont := (M.contDiffOn_branchComp_closure_cylinder hn w).continuousOn
    rcases M.branchComp_strictMonoOn_or_strictAntiOn hn w with hinc | hdec
    · have hvals : ∀ k : ℕ+, M.branchComp w (M.cylLeft (Fin.snoc w k)) = M.l k ∧
          M.branchComp w (M.cylRight (Fin.snoc w k)) = M.r k := fun k ↦
        (endpoints_of_image_Ioo (M.cylLeft_lt_cylRight (Nat.succ_pos (m + 1)) _) (M.l_lt_r k)
          (hcont.mono (hsub k)) (M.image_branchComp_snoc_Ioo hn w k)).1 (hinc.mono (hsub k))
      rcases M.leftToRight_or_rightToLeft with hlr | hrl
      · exact Or.inl fun k ↦ hinj (hmemR k) (hmemL (k + 1))
          ((hvals k).2.trans ((hlr k).trans (hvals (k + 1)).1.symm))
      · exact Or.inr fun k ↦ hinj (hmemL k) (hmemR (k + 1))
          ((hvals k).1.trans ((hrl k).trans (hvals (k + 1)).2.symm))
    · have hvals : ∀ k : ℕ+, M.branchComp w (M.cylRight (Fin.snoc w k)) = M.l k ∧
          M.branchComp w (M.cylLeft (Fin.snoc w k)) = M.r k := fun k ↦
        (endpoints_of_image_Ioo (M.cylLeft_lt_cylRight (Nat.succ_pos (m + 1)) _) (M.l_lt_r k)
          (hcont.mono (hsub k)) (M.image_branchComp_snoc_Ioo hn w k)).2 (hdec.mono (hsub k))
      rcases M.leftToRight_or_rightToLeft with hlr | hrl
      · exact Or.inr fun k ↦ hinj (hmemL k) (hmemR (k + 1))
          ((hvals k).2.trans ((hlr k).trans (hvals (k + 1)).1.symm))
      · exact Or.inl fun k ↦ hinj (hmemR k) (hmemL (k + 1))
          ((hvals k).1.trans ((hrl k).trans (hvals (k + 1)).2.symm))

private lemma pnat_chain_mono {L R : ℕ+ → ℝ} (hlt : ∀ k, L k < R k)
    (hlr : ∀ k, R k = L (k + 1)) :
    Monotone L ∧ Monotone R ∧ ∀ {m n : ℕ+}, m < n → R m ≤ L n := by
  have hL : Monotone L := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show (a : ℕ) ≤ (b : ℕ) from hab)
    induction d generalizing b with
    | zero => rw [PNat.eq (show (b : ℕ) = (a : ℕ) by omega)]
    | succ d ih =>
      have ha_pos : 0 < (a : ℕ) := a.pos
      let b' : ℕ+ := ⟨(a : ℕ) + d, by omega⟩
      have hb : b = b' + 1 := PNat.eq (by change (b : ℕ) = ((a : ℕ) + d) + 1; omega)
      rw [hb, ← hlr b']
      exact (ih (show (a : ℕ) ≤ (a : ℕ) + d by omega) rfl).trans (hlt b').le
  have hR : Monotone R := fun a b hab ↦ by
    rw [hlr a, hlr b]
    exact hL (show (a : ℕ) + 1 ≤ (b : ℕ) + 1 from Nat.add_le_add_right hab 1)
  exact ⟨hL, hR, fun {m n} hmn ↦ (hlr m).symm ▸ hL (show m + 1 ≤ n from Nat.succ_le_of_lt hmn)⟩

private lemma pnat_chain_anti {L R : ℕ+ → ℝ} (hlt : ∀ k, L k < R k)
    (hrl : ∀ k, L k = R (k + 1)) :
    Antitone L ∧ Antitone R ∧ ∀ {m n : ℕ+}, m < n → R n ≤ L m := by
  obtain ⟨hR', hL', hsep'⟩ := pnat_chain_mono (L := fun k ↦ -R k) (R := fun k ↦ -L k)
    (fun k ↦ neg_lt_neg (hlt k)) (fun k ↦ congrArg Neg.neg (hrl k))
  exact ⟨fun _ _ h ↦ neg_le_neg_iff.mp (hL' h), fun _ _ h ↦ neg_le_neg_iff.mp (hR' h),
    fun h ↦ neg_le_neg_iff.mp (hsep' h)⟩

private lemma finset_Icc_pnat_succ (a b : ℕ+) (hab : a ≤ b) :
    Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_insert]
  change (a : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) ≤ (b : ℕ) + 1 ↔
    k = b + 1 ∨ (a : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) ≤ (b : ℕ)
  constructor
  · rintro ⟨hak, hkb⟩
    by_cases h : (k : ℕ) = (b : ℕ) + 1
    · exact Or.inl (PNat.eq h)
    · exact Or.inr ⟨hak, by omega⟩
  · rintro (rfl | ⟨hak, hkb⟩)
    · have : (a : ℕ) ≤ (b : ℕ) := hab
      change (a : ℕ) ≤ (b : ℕ) + 1 ∧ (b : ℕ) + 1 ≤ (b : ℕ) + 1; omega
    · exact ⟨hak, by omega⟩

private lemma pnat_chain_telescope_lr {L R : ℕ+ → ℝ} (hlr : ∀ k, R k = L (k + 1))
    {a b : ℕ+} (hab : a ≤ b) :
    R b - L a = ∑ k ∈ Finset.Icc a b, (R k - L k) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show (a : ℕ) ≤ (b : ℕ) from hab)
  induction d generalizing b with
  | zero =>
    rw [PNat.eq (show (b : ℕ) = (a : ℕ) by omega), Finset.Icc_self, Finset.sum_singleton]
  | succ d ih =>
    have ha_pos : 0 < (a : ℕ) := a.pos
    let b' : ℕ+ := ⟨(a : ℕ) + d, by omega⟩
    have hb : b = b' + 1 := PNat.eq (by change (b : ℕ) = ((a : ℕ) + d) + 1; omega)
    have hab' : a ≤ b' := show (a : ℕ) ≤ (a : ℕ) + d by omega
    have hnotmem : b' + 1 ∉ Finset.Icc a b' := by
      simp only [Finset.mem_Icc]
      rintro ⟨_, hle⟩; exact absurd (show (b' : ℕ) + 1 ≤ (b' : ℕ) from hle) (by omega)
    rw [hb, finset_Icc_pnat_succ a b' hab', Finset.sum_insert hnotmem, ← ih hab' rfl, hlr b']
    ring

private lemma pnat_chain_telescope_rl {L R : ℕ+ → ℝ} (hrl : ∀ k, L k = R (k + 1))
    {a b : ℕ+} (hab : a ≤ b) :
    R a - L b = ∑ k ∈ Finset.Icc a b, (R k - L k) := by
  have h := pnat_chain_telescope_lr (L := fun k ↦ -R k) (R := fun k ↦ -L k)
    (fun k ↦ congrArg Neg.neg (hrl k)) hab
  simpa only [sub_neg_eq_add, neg_add_eq_sub] using h

/-- Separation of non-adjacent sub-cylinders: if `k₁ + 2 ≤ k₂`, then every point of
`closure (M.cylinder (Fin.snoc w k₁))` and every point of `closure (M.cylinder (Fin.snoc w k₂))`
are separated by at least `Metric.diam (M.cylinder (Fin.snoc w (k₁ + 1)))`. -/
theorem cylinder_snoc_separated {n : ℕ} (w : Fin n → ℕ+) {k₁ k₂ : ℕ+}
    (hk : (k₁ : ℕ) + 2 ≤ (k₂ : ℕ)) {x y : ℝ}
    (hx : x ∈ closure (M.cylinder (Fin.snoc w k₁)))
    (hy : y ∈ closure (M.cylinder (Fin.snoc w k₂))) :
    Metric.diam (M.cylinder (Fin.snoc w (k₁ + 1))) ≤ |x - y| := by
  set L : ℕ+ → ℝ := fun k ↦ M.cylLeft (Fin.snoc w k)
  set R : ℕ+ → ℝ := fun k ↦ M.cylRight (Fin.snoc w k)
  have hlt : ∀ k, L k < R k := fun k ↦ M.cylLeft_lt_cylRight (Nat.succ_pos n) (Fin.snoc w k)
  rw [M.closure_cylinder_eq_Icc (Nat.succ_pos n)] at hx hy
  rw [M.diam_cylinder_eq (Nat.succ_pos n)]
  have hlt_k : k₁ + 1 < k₂ := show (k₁ : ℕ) + 1 < (k₂ : ℕ) by omega
  rcases M.cylEndpoints_snoc_leftToRight_or_rightToLeft w with hlr | hrl
  · obtain ⟨_, _, hsep⟩ := pnat_chain_mono hlt hlr
    have h1 : x ≤ L (k₁ + 1) := hx.2.trans (hlr k₁).le
    have h2 : R (k₁ + 1) ≤ y := (hsep hlt_k).trans hy.1
    rw [abs_sub_comm]; exact (by linarith : R (k₁ + 1) - L (k₁ + 1) ≤ y - x).trans (le_abs_self _)
  · obtain ⟨_, _, hsep⟩ := pnat_chain_anti hlt hrl
    have h1 : y ≤ L (k₁ + 1) := hy.2.trans (hsep hlt_k)
    have h2 : R (k₁ + 1) ≤ x := (hrl k₁).symm.le.trans hx.1
    exact (by linarith : R (k₁ + 1) - L (k₁ + 1) ≤ x - y).trans (le_abs_self _)

private lemma dist_le_sum_diam_of_mem_biUnion {n : ℕ} (w : Fin n → ℕ+) (a b : ℕ+)
    {x y : ℝ}
    (hx : x ∈ ⋃ k ∈ Finset.Icc a b, closure (M.cylinder (Fin.snoc w k)))
    (hy : y ∈ ⋃ k ∈ Finset.Icc a b, closure (M.cylinder (Fin.snoc w k))) :
    dist x y ≤ ∑ k ∈ Finset.Icc a b, Metric.diam (M.cylinder (Fin.snoc w k)) := by
  set L : ℕ+ → ℝ := fun k ↦ M.cylLeft (Fin.snoc w k)
  set R : ℕ+ → ℝ := fun k ↦ M.cylRight (Fin.snoc w k)
  have hlt : ∀ k, L k < R k := fun k ↦ M.cylLeft_lt_cylRight (Nat.succ_pos n) (Fin.snoc w k)
  simp only [mem_iUnion, exists_prop] at hx hy
  obtain ⟨k₁, hk₁, hxk₁⟩ := hx
  obtain ⟨k₂, hk₂, hyk₂⟩ := hy
  rw [Finset.mem_Icc] at hk₁ hk₂
  have hab : a ≤ b := hk₁.1.trans hk₁.2
  rw [M.closure_cylinder_eq_Icc (Nat.succ_pos n)] at hxk₁ hyk₂
  have hsum_eq : ∑ k ∈ Finset.Icc a b, Metric.diam (M.cylinder (Fin.snoc w k)) =
      ∑ k ∈ Finset.Icc a b, (R k - L k) :=
    Finset.sum_congr rfl fun k _ ↦ M.diam_cylinder_eq (Nat.succ_pos n) (Fin.snoc w k)
  rw [hsum_eq, Real.dist_eq]
  rcases M.cylEndpoints_snoc_leftToRight_or_rightToLeft w with hlr | hrl
  · obtain ⟨hL, hR, _⟩ := pnat_chain_mono hlt hlr
    rw [← pnat_chain_telescope_lr hlr hab]
    have hxL := (hL hk₁.1).trans hxk₁.1
    have hxR := hxk₁.2.trans (hR hk₁.2)
    have hyL := (hL hk₂.1).trans hyk₂.1
    have hyR := hyk₂.2.trans (hR hk₂.2)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨hL, hR, _⟩ := pnat_chain_anti hlt hrl
    rw [← pnat_chain_telescope_rl hrl hab]
    have hxL := (hL hk₁.2).trans hxk₁.1
    have hxR := hxk₁.2.trans (hR hk₁.1)
    have hyL := (hL hk₂.2).trans hyk₂.1
    have hyR := hyk₂.2.trans (hR hk₂.1)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Diameter bound for a contiguous finite block of closed sub-cylinders. -/
theorem diam_biUnion_closure_cylinder_snoc_le {n : ℕ} (w : Fin n → ℕ+) (a b : ℕ+) :
    Metric.diam (⋃ k ∈ Finset.Icc a b, closure (M.cylinder (Fin.snoc w k))) ≤
      ∑ k ∈ Finset.Icc a b, Metric.diam (M.cylinder (Fin.snoc w k)) :=
  Metric.diam_le_of_forall_dist_le (Finset.sum_nonneg fun _ _ ↦ Metric.diam_nonneg) fun _ hx _ hy ↦
    M.dist_le_sum_diam_of_mem_biUnion w a b hx hy

/-- Diameter bound for a contiguous finite block of open sub-cylinders. -/
theorem diam_biUnion_cylinder_snoc_le {n : ℕ} (w : Fin n → ℕ+) (a b : ℕ+) :
    Metric.diam (⋃ k ∈ Finset.Icc a b, M.cylinder (Fin.snoc w k)) ≤
      ∑ k ∈ Finset.Icc a b, Metric.diam (M.cylinder (Fin.snoc w k)) :=
  Metric.diam_le_of_forall_dist_le (Finset.sum_nonneg fun _ _ ↦ Metric.diam_nonneg)
    fun _ hx _ hy ↦ by
      have hsub : (⋃ k ∈ Finset.Icc a b, M.cylinder (Fin.snoc w k)) ⊆
          ⋃ k ∈ Finset.Icc a b, closure (M.cylinder (Fin.snoc w k)) :=
        iUnion₂_mono fun _ _ ↦ subset_closure
      exact M.dist_le_sum_diam_of_mem_biUnion w a b (hsub hx) (hsub hy)

/-- `ediam` bound for a contiguous finite block of closed sub-cylinders. -/
theorem ediam_biUnion_closure_cylinder_snoc_le {n : ℕ} (w : Fin n → ℕ+) (a b : ℕ+) :
    Metric.ediam (⋃ k ∈ Finset.Icc a b, closure (M.cylinder (Fin.snoc w k))) ≤
      ∑ k ∈ Finset.Icc a b, ENNReal.ofReal (Metric.diam (M.cylinder (Fin.snoc w k))) := by
  refine Metric.ediam_le fun x hx y hy ↦ ?_
  rw [edist_dist, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Metric.diam_nonneg)]
  exact ENNReal.ofReal_le_ofReal (M.dist_le_sum_diam_of_mem_biUnion w a b hx hy)

/-- Contiguous-tail `ediam` bound for closed sub-cylinders `{k : ℕ+ | k₀ ≤ k}`. -/
theorem ediam_iUnion_closure_cylinder_snoc_le {n : ℕ} (w : Fin n → ℕ+) (k₀ : ℕ+) :
    Metric.ediam (⋃ (k : ℕ+) (_ : k₀ ≤ k), closure (M.cylinder (Fin.snoc w k))) ≤
      ∑' (k : ℕ+), if k₀ ≤ k then ENNReal.ofReal (Metric.diam (M.cylinder (Fin.snoc w k)))
        else 0 := by
  refine Metric.ediam_le fun x hx y hy ↦ ?_
  simp only [mem_iUnion, exists_prop] at hx hy
  obtain ⟨k₁, hk₁, hxk₁⟩ := hx
  obtain ⟨k₂, hk₂, hyk₂⟩ := hy
  set m := max k₁ k₂
  have hx_blk : x ∈ ⋃ k ∈ Finset.Icc k₀ m, closure (M.cylinder (Fin.snoc w k)) :=
    mem_iUnion₂.mpr ⟨k₁, Finset.mem_Icc.mpr ⟨hk₁, le_max_left k₁ k₂⟩, hxk₁⟩
  have hy_blk : y ∈ ⋃ k ∈ Finset.Icc k₀ m, closure (M.cylinder (Fin.snoc w k)) :=
    mem_iUnion₂.mpr ⟨k₂, Finset.mem_Icc.mpr ⟨hk₂, le_max_right k₁ k₂⟩, hyk₂⟩
  calc
    edist x y ≤ Metric.ediam (⋃ k ∈ Finset.Icc k₀ m, closure (M.cylinder (Fin.snoc w k))) :=
      Metric.edist_le_ediam_of_mem hx_blk hy_blk
    _ ≤ ∑ k ∈ Finset.Icc k₀ m, ENNReal.ofReal (Metric.diam (M.cylinder (Fin.snoc w k))) :=
      M.ediam_biUnion_closure_cylinder_snoc_le w k₀ m
    _ = ∑ k ∈ Finset.Icc k₀ m,
          if k₀ ≤ k then ENNReal.ofReal (Metric.diam (M.cylinder (Fin.snoc w k))) else 0 :=
        Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_Icc.mp hk).1]
    _ ≤ ∑' (k : ℕ+),
          if k₀ ≤ k then ENNReal.ofReal (Metric.diam (M.cylinder (Fin.snoc w k))) else 0 :=
        sum_le_tsum (Finset.Icc k₀ m)

/-- Contiguous-tail `ediam` bound for open sub-cylinders `{k : ℕ+ | k₀ ≤ k}`. -/
theorem ediam_iUnion_cylinder_snoc_le {n : ℕ} (w : Fin n → ℕ+) (k₀ : ℕ+) :
    Metric.ediam (⋃ (k : ℕ+) (_ : k₀ ≤ k), M.cylinder (Fin.snoc w k)) ≤
      ∑' (k : ℕ+), if k₀ ≤ k then ENNReal.ofReal (Metric.diam (M.cylinder (Fin.snoc w k)))
        else 0 :=
  (Metric.ediam_mono (iUnion₂_mono fun _ _ ↦ subset_closure)).trans
    (M.ediam_iUnion_closure_cylinder_snoc_le w k₀)

/-! ### Fast Lyapunov to symbolic coding level-set bridges -/

private lemma ereal_eq_of_forall_le_coe_iff {A B : EReal}
    (h : ∀ r : ℝ, A ≤ (r : EReal) ↔ B ≤ (r : EReal)) : A = B := by
  refine le_antisymm (by_contra fun hnot ↦ ?_) (by_contra fun hnot ↦ ?_)
  · push Not at hnot
    obtain ⟨r, hBr, hrA⟩ := EReal.exists_between_coe_real hnot
    exact hrA.not_ge ((h r).mpr hBr.le)
  · push Not at hnot
    obtain ⟨r, hAr, hrB⟩ := EReal.exists_between_coe_real hnot
    exact hrB.not_ge ((h r).mp hAr.le)

private lemma ereal_eq_of_forall_coe_le_iff {A B : EReal}
    (h : ∀ r : ℝ, (r : EReal) ≤ A ↔ (r : EReal) ≤ B) : A = B := by
  refine le_antisymm (by_contra fun hnot ↦ ?_) (by_contra fun hnot ↦ ?_)
  · push Not at hnot
    obtain ⟨r, hBr, hrA⟩ := EReal.exists_between_coe_real hnot
    exact hBr.not_ge ((h r).mp hrA.le)
  · push Not at hnot
    obtain ⟨r, hAr, hrB⟩ := EReal.exists_between_coe_real hnot
    exact hAr.not_ge ((h r).mpr hrB.le)

private lemma ereal_coe_mul_le_coe_iff {c r : ℝ} (hc : 0 < c) (L : EReal) :
    (c : EReal) * L ≤ (r : EReal) ↔ L ≤ ((r / c : ℝ) : EReal) := by
  cases L with
  | bot => rw [EReal.coe_mul_bot_of_pos hc]; simp
  | coe a => rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, le_div_iff₀' hc]
  | top =>
    rw [EReal.coe_mul_top_of_pos hc]
    exact ⟨fun h ↦ (not_le_of_gt (EReal.coe_lt_top r) h).elim,
      fun h ↦ (not_le_of_gt (EReal.coe_lt_top (r / c)) h).elim⟩

private lemma ereal_coe_le_coe_mul_iff {c r : ℝ} (hc : 0 < c) (L : EReal) :
    (r : EReal) ≤ (c : EReal) * L ↔ ((r / c : ℝ) : EReal) ≤ L := by
  cases L with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos hc]
    exact ⟨fun h ↦ (not_le_of_gt (EReal.bot_lt_coe r) h).elim,
      fun h ↦ (not_le_of_gt (EReal.bot_lt_coe (r / c)) h).elim⟩
  | coe a => rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, div_le_iff₀' hc]
  | top => rw [EReal.coe_mul_top_of_pos hc]; simp

private lemma ereal_limsup_le_coe_iff (f : ℕ → ℝ) (r : ℝ) :
    limsup (fun n : ℕ ↦ (f n : EReal)) atTop ≤ (r : EReal) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, f n ≤ r + ε := by
  constructor
  · intro h ε hε
    have hlt : limsup (fun n : ℕ ↦ (f n : EReal)) atTop < ((r + ε : ℝ) : EReal) :=
      lt_of_le_of_lt h (EReal.coe_lt_coe_iff.mpr (by linarith))
    filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
    exact (EReal.coe_lt_coe_iff.mp hn).le
  · intro h
    by_contra hnot; push Not at hnot
    obtain ⟨x, hrx, hxlt⟩ := EReal.exists_between_coe_real hnot
    have hrx' : r < x := EReal.coe_lt_coe_iff.mp hrx
    have hle : limsup (fun n : ℕ ↦ (f n : EReal)) atTop ≤ ((r + (x - r) / 2 : ℝ) : EReal) :=
      limsup_le_of_le (by isBoundedDefault)
        ((h _ (by linarith)).mono fun n hn ↦ EReal.coe_le_coe_iff.mpr hn)
    exact ((EReal.coe_lt_coe_iff.mpr (by linarith)).trans hxlt).not_ge hle

private lemma ereal_coe_le_liminf_iff (f : ℕ → ℝ) (r : ℝ) :
    (r : EReal) ≤ liminf (fun n : ℕ ↦ (f n : EReal)) atTop ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, r - ε ≤ f n := by
  constructor
  · intro h ε hε
    have hlt : ((r - ε : ℝ) : EReal) < liminf (fun n : ℕ ↦ (f n : EReal)) atTop :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) h
    filter_upwards [eventually_lt_of_lt_liminf hlt] with n hn
    exact (EReal.coe_lt_coe_iff.mp hn).le
  · intro h
    by_contra hnot; push Not at hnot
    obtain ⟨x, hltx, hxr⟩ := EReal.exists_between_coe_real hnot
    have hxr' : x < r := EReal.coe_lt_coe_iff.mp hxr
    have hle : ((r - (r - x) / 2 : ℝ) : EReal) ≤ liminf (fun n : ℕ ↦ (f n : EReal)) atTop :=
      le_liminf_of_le (by isBoundedDefault)
        ((h _ (by linarith)).mono fun n hn ↦ EReal.coe_le_coe_iff.mpr hn)
    exact (hltx.trans (EReal.coe_lt_coe_iff.mpr (by linarith))).not_ge hle

private lemma ereal_limsup_eq_mul_of_sub_tendsto_zero {u v : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hdiff : Tendsto (fun n : ℕ ↦ u n - c * v n) atTop (𝓝 0)) :
    limsup (fun n : ℕ ↦ (u n : EReal)) atTop =
      (c : EReal) * limsup (fun n : ℕ ↦ (v n : EReal)) atTop := by
  refine ereal_eq_of_forall_le_coe_iff fun r ↦ ?_
  rw [ereal_coe_mul_le_coe_iff hc, ereal_limsup_le_coe_iff, ereal_limsup_le_coe_iff]
  have habs : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, |u n - c * v n| ≤ δ := fun δ hδ ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiff δ hδ
    filter_upwards [eventually_ge_atTop N] with n hn
    simpa only [Real.dist_eq, sub_zero] using (hN n hn).le
  constructor
  · intro h ε hε
    have hεc : 0 < c * ε / 2 := by positivity
    filter_upwards [h (c * ε / 2) hεc, habs (c * ε / 2) hεc] with n h1 h2
    have h4 : c * v n ≤ c * (r / c + ε) := by
      rw [mul_add, mul_div_cancel₀ r hc.ne']; linarith [(abs_le.mp h2).1]
    exact le_of_mul_le_mul_left h4 hc
  · intro h ε hε
    filter_upwards [h (ε / (2 * c)) (by positivity), habs (ε / 2) (by linarith)] with n h1 h2
    have hmul := mul_le_mul_of_nonneg_left h1 hc.le
    have hsimp : c * (r / c + ε / (2 * c)) = r + ε / 2 := by field_simp
    linarith [(abs_le.mp h2).2]

private lemma ereal_liminf_eq_mul_of_sub_tendsto_zero {u v : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hdiff : Tendsto (fun n : ℕ ↦ u n - c * v n) atTop (𝓝 0)) :
    liminf (fun n : ℕ ↦ (u n : EReal)) atTop =
      (c : EReal) * liminf (fun n : ℕ ↦ (v n : EReal)) atTop := by
  refine ereal_eq_of_forall_coe_le_iff fun r ↦ ?_
  rw [ereal_coe_le_coe_mul_iff hc, ereal_coe_le_liminf_iff, ereal_coe_le_liminf_iff]
  have habs : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, |u n - c * v n| ≤ δ := fun δ hδ ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiff δ hδ
    filter_upwards [eventually_ge_atTop N] with n hn
    simpa only [Real.dist_eq, sub_zero] using (hN n hn).le
  constructor
  · intro h ε hε
    have hεc : 0 < c * ε / 2 := by positivity
    filter_upwards [h (c * ε / 2) hεc, habs (c * ε / 2) hεc] with n h1 h2
    have h4 : c * (r / c - ε) ≤ c * v n := by
      rw [mul_sub, mul_div_cancel₀ r hc.ne']; linarith [(abs_le.mp h2).2]
    exact le_of_mul_le_mul_left h4 hc
  · intro h ε hε
    filter_upwards [h (ε / (2 * c)) (by positivity), habs (ε / 2) (by linarith)] with n h1 h2
    have hmul := mul_le_mul_of_nonneg_left h1 hc.le
    have hsimp : c * (r / c - ε / (2 * c)) = r - ε / 2 := by field_simp
    linarith [(abs_le.mp h2).1]

private lemma ereal_coe_mul_eq_coe_ennreal_iff {c : ℝ} (hc : 0 < c) (L : EReal) (α : ℝ≥0∞) :
    (c : EReal) * L = (α : EReal) ↔ L = ((α / ENNReal.ofReal c : ℝ≥0∞) : EReal) := by
  cases α with
  | top =>
    rw [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    cases L with
    | bot => rw [EReal.coe_mul_bot_of_pos hc]
    | coe a =>
      rw [← EReal.coe_mul]
      exact ⟨fun h ↦ (EReal.coe_ne_top _ h).elim, fun h ↦ (EReal.coe_ne_top _ h).elim⟩
    | top => rw [EReal.coe_mul_top_of_pos hc]
  | coe a =>
    let c' : NNReal := ⟨c, hc.le⟩
    have hc'_pos : (0 : NNReal) < c' := hc
    have hdiv : ((a : ℝ≥0∞) / ENNReal.ofReal c : ℝ≥0∞) = (((a / c' : NNReal) : ℝ≥0∞)) := by
      rw [ENNReal.ofReal_eq_coe_nnreal hc.le, ENNReal.coe_div hc'_pos.ne']; rfl
    rw [hdiv]
    change (c : EReal) * L = ((a : ℝ) : EReal) ↔ L = (((a : ℝ) / c : ℝ) : EReal)
    cases L with
    | bot => rw [EReal.coe_mul_bot_of_pos hc]; simp
    | top => rw [EReal.coe_mul_top_of_pos hc]; simp
    | coe r =>
      rw [← EReal.coe_mul, EReal.coe_eq_coe_iff, EReal.coe_eq_coe_iff]
      exact ⟨fun h ↦ by rw [← h, mul_div_cancel_left₀ r hc.ne'],
        fun h ↦ by rw [h, mul_div_cancel₀ _ hc.ne']⟩

lemma tendsto_lyapunov_sub_gamma_mul_coding_zero {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ)
    {x : ℝ} (hx : x ∈ M.repeller) :
    Tendsto
      (fun n : ℕ ↦ Real.log |deriv (M.toFun^[n]) x| / ψ n - M.γ * (M.logCodingSum x n / ψ n))
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ψ n) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hψ.2).congr fun n ↦ by simp [Function.comp_apply, inv_div]
  have hbound : Tendsto (fun n : ℕ ↦ (n : ℝ) / ψ n * Real.log M.C) atTop (𝓝 0) := by
    simpa only [zero_mul] using hinv.mul_const (Real.log M.C)
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hψ_pos : 0 < ψ n := hψ.1 n hn
  rw [Real.norm_eq_abs,
    show Real.log |deriv (M.toFun^[n]) x| / ψ n - M.γ * (M.logCodingSum x n / ψ n) =
      -(M.γ * M.logCodingSum x n - Real.log |deriv (M.toFun^[n]) x|) / ψ n by ring,
    abs_div, abs_neg, abs_of_pos hψ_pos]
  calc
    |M.γ * M.logCodingSum x n - Real.log (|deriv (M.toFun^[n]) x|)| / ψ n
      ≤ (n : ℝ) * Real.log M.C / ψ n :=
        div_le_div_of_nonneg_right (M.abs_gamma_mul_logCodingSum_sub_log_deriv_le hx n) hψ_pos.le
    _ = (n : ℝ) / ψ n * Real.log M.C := by ring

/-- Upper fast Lyapunov level set equals the rescaled upper fast symbolic coding level set. -/
theorem upperFastLyapunovLevelSet_eq_upperFastCodingLevelSet {ψ : ℕ → ℝ}
    (hψ : IsScalingFunction ψ) (α : ℝ≥0∞) :
    M.upperFastLyapunovLevelSet ψ α = M.upperFastCodingLevelSet ψ (α / ENNReal.ofReal M.γ) := by
  have hγ_pos : 0 < M.γ := zero_lt_one.trans M.hγ
  ext x
  refine and_congr_right fun hx ↦ ?_
  rw [ereal_limsup_eq_mul_of_sub_tendsto_zero hγ_pos
    (M.tendsto_lyapunov_sub_gamma_mul_coding_zero hψ hx)]
  exact ereal_coe_mul_eq_coe_ennreal_iff hγ_pos _ α

/-- Lower fast Lyapunov level set equals the rescaled lower fast symbolic coding level set. -/
theorem lowerFastLyapunovLevelSet_eq_lowerFastCodingLevelSet {ψ : ℕ → ℝ}
    (hψ : IsScalingFunction ψ) (α : ℝ≥0∞) :
    M.lowerFastLyapunovLevelSet ψ α = M.lowerFastCodingLevelSet ψ (α / ENNReal.ofReal M.γ) := by
  have hγ_pos : 0 < M.γ := zero_lt_one.trans M.hγ
  ext x
  refine and_congr_right fun hx ↦ ?_
  rw [ereal_liminf_eq_mul_of_sub_tendsto_zero hγ_pos
    (M.tendsto_lyapunov_sub_gamma_mul_coding_zero hψ hx)]
  exact ereal_coe_mul_eq_coe_ennreal_iff hγ_pos _ α

/-- Fast Lyapunov level set equals the rescaled fast symbolic coding level set. -/
theorem fastLyapunovLevelSet_eq_fastCodingLevelSet {ψ : ℕ → ℝ}
    (hψ : IsScalingFunction ψ) (α : ℝ≥0∞) :
    M.fastLyapunovLevelSet ψ α = M.fastCodingLevelSet ψ (α / ENNReal.ofReal M.γ) := by
  have hγ_pos : 0 < M.γ := zero_lt_one.trans M.hγ
  ext x
  refine and_congr_right fun hx ↦ ?_
  have hdiff := M.tendsto_lyapunov_sub_gamma_mul_coding_zero hψ hx
  have hsup := ereal_limsup_eq_mul_of_sub_tendsto_zero hγ_pos hdiff
  have hinf := ereal_liminf_eq_mul_of_sub_tendsto_zero hγ_pos hdiff
  constructor
  · intro ht
    have h1 := (ereal_coe_mul_eq_coe_ennreal_iff hγ_pos _ α).mp (hsup.symm.trans ht.limsup_eq)
    have h2 := (ereal_coe_mul_eq_coe_ennreal_iff hγ_pos _ α).mp (hinf.symm.trans ht.liminf_eq)
    exact tendsto_of_le_liminf_of_limsup_le h2.ge h1.le
  · intro ht
    have h1 := hsup.trans ((ereal_coe_mul_eq_coe_ennreal_iff hγ_pos _ α).mpr ht.limsup_eq)
    have h2 := hinf.trans ((ereal_coe_mul_eq_coe_ennreal_iff hγ_pos _ α).mpr ht.liminf_eq)
    exact tendsto_of_le_liminf_of_limsup_le h2.ge h1.le

/-- Every uniformly expanding Markov-Rényi map has no parabolic fixed points
(`MR_FMWZ.tex`, Section 1.2, L153). -/
theorem not_isParabolicFixedPt_of_isUniformlyExpanding
    (hUE : M.IsUniformlyExpanding) (p : ℝ) : ¬ M.IsParabolicFixedPt p := by
  obtain ⟨m, c, _, hc1, hUE⟩ := hUE
  rintro ⟨_, _, n, hp_cl, hp_ext, hp_deriv⟩
  have hp_icc : p ∈ Icc (M.l n) (M.r n) := by rwa [M.closure_interval_eq_Icc] at hp_cl
  set f := M.branchExt n
  set w : Fin m → ℕ+ := fun _ ↦ n
  have hf_cont : ContinuousAt f p :=
    (M.hext_c1 n).continuousOn.continuousAt ((M.hnbhd_open n).mem_nhds (M.hnbhd_sub n hp_icc))
  have hf_iter_fix : ∀ k : ℕ, (f^[k]) p = p := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; exact hp_ext
  have hf_iter_cont : ∀ k : ℕ, ContinuousAt (f^[k]) p := fun k ↦ by
    induction k with
    | zero => exact continuousAt_id
    | succ k ih =>
      rw [Function.iterate_succ']
      exact (hf_iter_fix k ▸ hf_cont).comp ih
  have hderiv_cont : ContinuousAt (fun x ↦ |deriv f x|) p :=
    (((M.hext_c1 n).continuousOn_deriv_of_isOpen (M.hnbhd_open n) le_rfl).continuousAt
      ((M.hnbhd_open n).mem_nhds (M.hnbhd_sub n hp_icc))).abs
  have hprod_tend :
      Tendsto (fun x ↦ ∏ j : Fin m, |deriv f ((f^[j.1]) x)|) (𝓝 p) (𝓝 1) := by
    have hstep : ∀ s : Finset (Fin m),
        ContinuousAt (fun x ↦ ∏ j ∈ s, |deriv f ((f^[j.1]) x)|) p := fun s ↦ by
      induction s using Finset.induction with
      | empty => simpa only [Finset.prod_empty] using continuousAt_const
      | insert a s ha ih =>
        simpa only [Finset.prod_insert ha] using
          ((hf_iter_fix a.1 ▸ hderiv_cont).comp (hf_iter_cont a.1)).mul ih
    simpa only [hf_iter_fix, hp_deriv, Finset.prod_const_one] using (hstep Finset.univ).tendsto
  have hU_mem : {x : ℝ | ∏ j : Fin m, |deriv f ((f^[j.1]) x)| < c} ∈ 𝓝 p :=
    hprod_tend.eventually (gt_mem_nhds hc1)
  have hex_x : ∃ x ∈ M.cylinder w, ∏ j : Fin m, |deriv f ((f^[j.1]) x)| < c := by
    by_cases hp_int : p ∈ M.interval n
    · refine ⟨p, (mem_cylinder_iff M).mpr fun j ↦ ?_, mem_of_mem_nhds hU_mem⟩
      have hiter : ∀ k : ℕ, (M.toFun^[k]) p = p := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih, M.hext_eq n hp_int]; exact hp_ext
      rw [hiter j.1]; exact hp_int
    · have hmono : StrictMonoOn f (Icc (M.l n) (M.r n)) := by
        rcases M.branchExt_strictMonoOn_or_strictAntiOn n with ⟨_, hmo⟩ | ⟨_, han⟩
        · exact hmo
        · exfalso
          have himg : f '' M.interval n = Ioo (0 : ℝ) 1 := (M.image_interval_eq_Ioo n).2.1
          have hfl : (1 : ℝ) ≤ f (M.l n) := by
            by_contra hlt; push Not at hlt
            obtain ⟨y, hy_int, hy_eq⟩ : (max 0 (f (M.l n)) + 1) / 2 ∈ f '' M.interval n := by
              rw [himg]; exact ⟨by linarith [le_max_left 0 (f (M.l n))],
                by linarith [max_lt zero_lt_one hlt]⟩
            have hlt' := han (left_mem_Icc.mpr (M.l_lt_r n).le)
              (Ioo_subset_Icc_self hy_int) hy_int.1
            linarith [le_max_right 0 (f (M.l n))]
          have hfr : f (M.r n) ≤ 0 := by
            by_contra hgt; push Not at hgt
            obtain ⟨y, hy_int, hy_eq⟩ : min 1 (f (M.r n)) / 2 ∈ f '' M.interval n := by
              rw [himg]; exact ⟨by linarith [lt_min zero_lt_one hgt],
                by linarith [min_le_left 1 (f (M.r n))]⟩
            have hlt' := han (Ioo_subset_Icc_self hy_int)
              (right_mem_Icc.mpr (M.l_lt_r n).le) hy_int.2
            linarith [min_le_right 1 (f (M.r n))]
          rcases eq_or_lt_of_le hp_icc.1 with hpl | hpl
          · rw [hpl, hp_ext] at hfl
            linarith [M.l_lt_r n, M.r_le_one n, hpl]
          · rcases eq_or_lt_of_le hp_icc.2 with hpr | hpr
            · rw [← hpr, hp_ext] at hfr
              linarith [M.l_nonneg n, M.l_lt_r n, hpr]
            · exact hp_int ⟨hpl, hpr⟩
      have hopen_iter : ∀ S : Set ℝ, IsOpen S → p ∈ S →
          (⋂ j : Fin m, (f^[j.1]) ⁻¹' S) ∈ 𝓝 p := fun S hS hpS ↦
        Filter.iInter_mem.mpr fun j ↦ (hf_iter_cont j.1).preimage_mem_nhds
          (hS.mem_nhds (by rw [hf_iter_fix j.1]; exact hpS))
      rcases eq_or_lt_of_le hp_icc.1 with hpl | hpl
      · have hV : ({x : ℝ | ∏ j : Fin m, |deriv f ((f^[j.1]) x)| < c} ∩
            ⋂ j : Fin m, (f^[j.1]) ⁻¹' Iio (M.r n)) ∈ 𝓝 p :=
          Filter.inter_mem hU_mem (hopen_iter (Iio (M.r n)) isOpen_Iio (hpl ▸ M.l_lt_r n))
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
        let x : ℝ := M.l n + min (δ / 2) ((M.r n - M.l n) / 2)
        have hx_ball : x ∈ Metric.ball p δ := by
          rw [Metric.mem_ball, Real.dist_eq, ← hpl]
          have hpos : 0 < min (δ / 2) ((M.r n - M.l n) / 2) :=
            lt_min (half_pos hδ) (half_pos (sub_pos.mpr (M.l_lt_r n)))
          rw [show x - M.l n = min (δ / 2) ((M.r n - M.l n) / 2) by dsimp [x]; ring,
            abs_of_pos hpos]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
        have hxV := hball hx_ball
        have hlt_r : ∀ k < m, (f^[k]) x < M.r n := fun k hk ↦
          mem_iInter.mp hxV.2 ⟨k, hk⟩
        have hmem_Ioo : ∀ k < m, (f^[k]) x ∈ M.interval n := fun k ↦ by
          induction k with
          | zero =>
            intro _
            have hpos : 0 < min (δ / 2) ((M.r n - M.l n) / 2) :=
              lt_min (half_pos hδ) (half_pos (sub_pos.mpr (M.l_lt_r n)))
            have hle : min (δ / 2) ((M.r n - M.l n) / 2) ≤ (M.r n - M.l n) / 2 :=
              min_le_right _ _
            exact ⟨by dsimp [x]; linarith, by dsimp [x]; linarith [M.l_lt_r n]⟩
          | succ k ih =>
            intro hkm
            have hy := ih (Nat.lt_of_succ_lt hkm)
            have hlt' : f ((f^[k]) x) < M.r n := by
              simpa only [Function.iterate_succ_apply'] using hlt_r (k + 1) hkm
            rw [Function.iterate_succ_apply']
            refine ⟨?_, hlt'⟩
            have hfl_eq : f (M.l n) = M.l n := hpl ▸ hp_ext
            exact hfl_eq ▸ hmono (left_mem_Icc.mpr (M.l_lt_r n).le)
              (Ioo_subset_Icc_self hy) hy.1
        have hiter_eq : ∀ k < m, (M.toFun^[k]) x = (f^[k]) x := fun k ↦ by
          induction k with
          | zero => intro _; rfl
          | succ k ih =>
            intro hkm
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              ih (Nat.lt_of_succ_lt hkm)]
            exact M.hext_eq n (hmem_Ioo k (Nat.lt_of_succ_lt hkm))
        exact ⟨x, (mem_cylinder_iff M).mpr fun j ↦ (hiter_eq j.1 j.2).symm ▸ hmem_Ioo j.1 j.2,
          hxV.1⟩
      · have hpr : p = M.r n := by
          rcases eq_or_lt_of_le hp_icc.2 with h | h
          · exact h
          · exact absurd ⟨hpl, h⟩ hp_int
        have hV : ({x : ℝ | ∏ j : Fin m, |deriv f ((f^[j.1]) x)| < c} ∩
            ⋂ j : Fin m, (f^[j.1]) ⁻¹' Ioi (M.l n)) ∈ 𝓝 p :=
          Filter.inter_mem hU_mem (hopen_iter (Ioi (M.l n)) isOpen_Ioi (hpr ▸ M.l_lt_r n))
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
        let x : ℝ := M.r n - min (δ / 2) ((M.r n - M.l n) / 2)
        have hx_ball : x ∈ Metric.ball p δ := by
          rw [Metric.mem_ball, Real.dist_eq, hpr]
          have hpos : 0 < min (δ / 2) ((M.r n - M.l n) / 2) :=
            lt_min (half_pos hδ) (half_pos (sub_pos.mpr (M.l_lt_r n)))
          rw [show x - M.r n = -min (δ / 2) ((M.r n - M.l n) / 2) by dsimp [x]; ring,
            abs_neg, abs_of_pos hpos]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
        have hxV := hball hx_ball
        have hgt_l : ∀ k < m, M.l n < (f^[k]) x := fun k hk ↦
          mem_iInter.mp hxV.2 ⟨k, hk⟩
        have hmem_Ioo : ∀ k < m, (f^[k]) x ∈ M.interval n := fun k ↦ by
          induction k with
          | zero =>
            intro _
            have hpos : 0 < min (δ / 2) ((M.r n - M.l n) / 2) :=
              lt_min (half_pos hδ) (half_pos (sub_pos.mpr (M.l_lt_r n)))
            have hle : min (δ / 2) ((M.r n - M.l n) / 2) ≤ (M.r n - M.l n) / 2 :=
              min_le_right _ _
            exact ⟨by dsimp [x]; linarith [M.l_lt_r n], by dsimp [x]; linarith⟩
          | succ k ih =>
            intro hkm
            have hy := ih (Nat.lt_of_succ_lt hkm)
            have hgt' : M.l n < f ((f^[k]) x) := by
              simpa only [Function.iterate_succ_apply'] using hgt_l (k + 1) hkm
            rw [Function.iterate_succ_apply']
            refine ⟨hgt', ?_⟩
            have hfr_eq : f (M.r n) = M.r n := hpr ▸ hp_ext
            exact hfr_eq ▸ hmono (Ioo_subset_Icc_self hy)
              (right_mem_Icc.mpr (M.l_lt_r n).le) hy.2
        have hiter_eq : ∀ k < m, (M.toFun^[k]) x = (f^[k]) x := fun k ↦ by
          induction k with
          | zero => intro _; rfl
          | succ k ih =>
            intro hkm
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              ih (Nat.lt_of_succ_lt hkm)]
            exact M.hext_eq n (hmem_Ioo k (Nat.lt_of_succ_lt hkm))
        exact ⟨x, (mem_cylinder_iff M).mpr fun j ↦ (hiter_eq j.1 j.2).symm ▸ hmem_Ioo j.1 j.2,
          hxV.1⟩
  obtain ⟨x, hx_cyl, hx_lt⟩ := hex_x
  have hopen : ∀ k < m, (M.toFun^[k]) x ∈ M.openUnion := fun k hk ↦
    (mem_openUnion_iff M).mpr ⟨n, (mem_cylinder_iff M).mp hx_cyl ⟨k, hk⟩⟩
  have hiter_eq : ∀ k < m, (M.toFun^[k]) x = (f^[k]) x := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hkm
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        M.hext_eq n ((mem_cylinder_iff M).mp hx_cyl ⟨k, Nat.lt_of_succ_lt hkm⟩),
        ih (Nat.lt_of_succ_lt hkm)]
  have hge := hUE x hopen
  rw [M.deriv_iterate_eq_prod_of_mem_cylinder hx_cyl, Finset.abs_prod] at hge
  have hprod_eq : ∏ j : Fin m, |deriv (M.branchExt (w j)) ((M.toFun^[j.1]) x)| =
      ∏ j : Fin m, |deriv f ((f^[j.1]) x)| :=
    Finset.prod_congr rfl fun j _ ↦ by dsimp only [w, f]; rw [hiter_eq j.1 j.2]
  linarith

end MarkovRenyiMap

end Papers.arxiv_2506_16291
