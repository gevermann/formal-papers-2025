module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Westerhout, Xin Guo, Hien Duy Nguyen,
   "Continuity conditions weaker than lower semi-continuity", arXiv:2504.07451,
   https://arxiv.org/abs/2504.07451v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07451.Defs
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Continuity Conditions Weaker Than Lower Semi-Continuity: Counterexamples (Part 2)

This module formalizes the second family of separating counterexamples from Jacob Westerhout,
Xin Guo, and Hien Duy Nguyen, *"Continuity conditions weaker than lower semi-continuity"*
(`arXiv:2504.07451v1`), establishing strictness of the remaining implications among generalized
lower semi-continuity notions:

1. **`RGI` and `BLSCA` do not imply `UBSLSCA` (`cex7Fun`)**: a piecewise-reciprocal step function on
   $\mathbb{R}$ that satisfies `IsRGI` and `IsBLSCA` but fails `IsUBSLSCA`.
2. **`ISLSC` does not imply `BSLSCA` (`cex8Fun`)**: a reciprocal-norm function supported on lines
   spanned by standard basis vectors in $\ell^2(\mathbb{R})$ with the weak topology (`WeakL2Seq`),
   proved `IsISLSC` via the uniform boundedness principle (`banach_steinhaus`) and shown to fail
   `IsBSLSCAAt` at $0$.
3. **`TLC` does not imply `SQRGI` (`cex9Fun`)**: a piecewise-linear function on $[-1, 1]$ that
   satisfies `IsTLC` but fails `IsSQRGIAt` at $1$.
4. **`PLC` does not imply `SLQC` (`cex10Fun`)**: a three-valued step function on $[0, 1]$ that
   satisfies `IsPLC` (via jump-point exclusion) but fails `IsSLQCAt` at $0$.
5. **`SM` does not imply `SPLC` (`cex11Fun`)**: an asymmetric tent function on $[0, 3]$ that
   satisfies `IsSM` for all nets but fails `IsSPLCAt` at $2$.
6. **`QRGI` does not imply `SQRGI` (`CocountableReal`, `cex12Fun`)**: a function on the product of
   $\mathbb{R}$ with the countable complement topology and Euclidean $\mathbb{R}$ that satisfies
   `IsQRGI` everywhere yet fails `IsSQRGIAt` at $(0, 0)$.

## Main declarations

- `cex7Fun`, `cex7Fun_def`, `cex7Fun_bounds`, `iInf_cex7Fun_eq_zero`, `isRGI_cex7Fun`,
  `isBLSCA_cex7Fun`, `not_isUBSLSCA_cex7Fun`
- `L2Seq`, `WeakL2Seq`, `cex8Fun`, `cex8Fun_def`, `cex8Fun_nonneg`, `iInf_cex8Fun_eq_zero`,
  `isISLSC_cex8Fun`, `not_isBSLSCAAt_cex8Fun`, `not_isBSLSCA_cex8Fun`
- `cex9Fun`, `cex9Fun_def`, `cex9Fun_bounds`, `iInf_cex9Fun_eq_zero`, `isTLC_cex9Fun`,
  `not_isSQRGIAt_cex9Fun`, `not_isSQRGI_cex9Fun`
- `cex10Fun`, `cex10Fun_def`, `cex10Fun_bounds`, `iInf_cex10Fun_eq_zero`, `isPLC_cex10Fun`,
  `not_isSLQCAt_cex10Fun`, `not_isSLQC_cex10Fun`
- `cex11Fun`, `cex11Fun_def`, `cex11Fun_bounds`, `isSM_cex11Fun`, `not_isSPLCAt_cex11Fun`,
  `not_isSPLC_cex11Fun`
- `CocountableReal`, `cocountableReal_eta`, `isOpen_cocountableReal_iff`, `cex12Fun`,
  `cex12Fun_def`, `cex12Fun_nonneg`, `iInf_cex12Fun_eq_zero`, `isQRGI_cex12Fun`,
  `not_isSQRGIAt_cex12Fun`, `not_isSQRGI_cex12Fun`

## Source correspondence

- Source file: `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_07451

open Filter Function Set Topology
open scoped ENNReal

/-! ### Shared Helper Lemmas -/

section Helpers

private theorem exists_pos_real_lt_of_pos_ereal {a : EReal} (ha : 0 < a) :
    ∃ r : ℝ, 0 < r ∧ (r : EReal) < a := by
  obtain ⟨b, hb0, hba⟩ := exists_between ha
  refine ⟨b.toReal, EReal.toReal_pos hb0 hba.ne_top, ?_⟩
  rwa [EReal.coe_toReal hba.ne_top hb0.ne_bot]

private theorem iInf_eq_zero_of_nonneg_of_mem {X : Type*} {f : X → EReal}
    (h0 : ∀ x, 0 ≤ f x) {x₀ : X} (hx₀ : f x₀ = 0) :
    (⨅ x, f x) = 0 :=
  le_antisymm ((iInf_le f x₀).trans_eq hx₀) (le_iInf h0)

private theorem tendsto_inv_add_nat_zero (k : ℝ) :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + k)) atTop (𝓝 0) := by
  simpa only [one_div] using
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)

private theorem tendsto_Icc_iff {a b : ℝ} {u : ℕ → Set.Icc a b} {x : Set.Icc a b} :
    Tendsto u atTop (𝓝 x) ↔ Tendsto (fun n ↦ (u n).1) atTop (𝓝 x.1) :=
  tendsto_subtype_rng

private theorem isBLSCA_of_isRGI {X : Type*} [TopologicalSpace X] {f : X → EReal}
    (hRGI : IsRGI f) (htop : (⨅ z, f z) < ⊤) :
    IsBLSCA f := by
  rw [isBLSCA_def]
  intro x
  rw [isBLSCAAt_def]
  rw [isRGI_def] at hRGI
  have hx := hRGI x
  rw [isRGIAt_def] at hx
  rcases hx with hfx | ⟨U, hU, hlt⟩
  · refine ⟨⊤, htop, fun u _ _ _ L hL ↦ ?_⟩
    exact ge_of_tendsto hL (Eventually.of_forall fun α ↦ hfx ▸ iInf_le f (u α))
  · obtain ⟨a, ha1, ha2⟩ := exists_between hlt
    refine ⟨a, ha1, fun u hu _ hua L _ ↦ ?_⟩
    obtain ⟨α, hα⟩ := (hu.eventually hU).exists
    exact False.elim (ha2.not_ge ((biInf_le f hα).trans (hua α)))

private theorem not_isSQRGIAt_of_witness {X : Type*} [TopologicalSpace X] {f : X → EReal} {x : X}
    (u : ℕ → X) (hu : Tendsto u atTop (𝓝 x)) (hmin : IsMinimizingSeq f u)
    (hno : ¬ ∃ v : ℕ → X, (∀ n, v n ∈ argmin f) ∧ Tendsto v atTop (𝓝 x)) :
    ¬ IsSQRGIAt f x := by
  rw [isSQRGIAt_def]
  rintro (hnone | hex)
  · exact hnone ⟨u, hu, hmin⟩
  · exact hno hex

private theorem isSMAt_of_continuousAt {X : Type*} [TopologicalSpace X] {f : X → EReal} {x : X}
    (hf : ContinuousAt f x) :
    IsSMAt f x := by
  rw [isSMAt_def]
  intro I _ _ _ u hu hanti α
  have h1 : Tendsto (f ∘ u) atTop (𝓝 (f x)) := hf.tendsto.comp hu
  have h2 : Tendsto (f ∘ u) atTop (𝓝 (⨅ β : I, f (u β))) :=
    tendsto_atTop_iInf_of_antitone hanti
  rw [tendsto_nhds_unique h1 h2]
  exact iInf_le (f ∘ u) α

end Helpers

/-! ### 1. `RGI` and `BLSCA` Do Not Imply `UBSLSCA` -/

section Counterexample7

/-- Piecewise-reciprocal step function on $\mathbb{R}$ equal to $0$ on $(-\infty, 0]$ and
$1 / \lceil x \rceil$ on $(0, \infty)$. -/
noncomputable def cex7Fun (x : ℝ) : EReal :=
  if x ≤ 0 then 0 else ((1 / (Nat.ceil x : ℝ) : ℝ) : EReal)

/-- Definitional unfolding of `cex7Fun`. -/
theorem cex7Fun_def (x : ℝ) :
    cex7Fun x = if x ≤ 0 then 0 else ((1 / (Nat.ceil x : ℝ) : ℝ) : EReal) :=
  rfl

/-- The values of `cex7Fun` lie in $[0, 1]$. -/
theorem cex7Fun_bounds (x : ℝ) : 0 ≤ cex7Fun x ∧ cex7Fun x ≤ 1 := by
  rw [cex7Fun_def]
  split_ifs with hx
  · exact ⟨le_rfl, zero_le_one⟩
  · have hxpos : 0 < x := lt_of_not_ge hx
    have hceil_pos : (0 : ℝ) < (Nat.ceil x : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr hxpos)
    have hceil_ge : (1 : ℝ) ≤ (Nat.ceil x : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.ceil_pos.mpr hxpos)
    refine ⟨EReal.coe_nonneg.mpr (by positivity), ?_⟩
    exact_mod_cast (div_le_one hceil_pos).mpr hceil_ge

/-- The global infimum of `cex7Fun` is $0$. -/
theorem iInf_cex7Fun_eq_zero : (⨅ x : ℝ, cex7Fun x) = 0 :=
  iInf_eq_zero_of_nonneg_of_mem (fun x ↦ (cex7Fun_bounds x).1)
    (by simp [cex7Fun_def] : cex7Fun 0 = 0)

/-- The function `cex7Fun` satisfies `IsRGI` everywhere on $\mathbb{R}$. -/
theorem isRGI_cex7Fun : IsRGI cex7Fun := by
  rw [isRGI_def]
  intro x
  rw [isRGIAt_def, iInf_cex7Fun_eq_zero]
  by_cases hx : x ≤ 0
  · exact Or.inl (by simp [cex7Fun_def, hx])
  · have hxpos : 0 < x := lt_of_not_ge hx
    refine Or.inr ⟨Set.Ioo 0 (x + 1), isOpen_Ioo.mem_nhds ⟨hxpos, lt_add_one x⟩, ?_⟩
    set m : ℕ := Nat.ceil (x + 1)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by linarith))
    have hle : ((1 / (m : ℝ) : ℝ) : EReal) ≤ ⨅ z ∈ Set.Ioo 0 (x + 1), cex7Fun z := by
      refine le_iInf₂ fun z hz ↦ ?_
      have hz_not_le : ¬ z ≤ 0 := not_le.mpr hz.1
      rw [cex7Fun_def, ite_eq_right hz_not_le, EReal.coe_le_coe_iff]
      have hz_ceil_pos : (0 : ℝ) < (Nat.ceil z : ℝ) :=
        Nat.cast_pos.mpr (Nat.ceil_pos.mpr hz.1)
      have hz_ceil_le : (Nat.ceil z : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Nat.ceil_mono hz.2.le
      exact one_div_le_one_div_of_le hz_ceil_pos hz_ceil_le
    exact (EReal.coe_pos.mpr (one_div_pos.mpr hm_pos)).trans_le hle

/-- The function `cex7Fun` satisfies `IsBLSCA` everywhere on $\mathbb{R}$. -/
theorem isBLSCA_cex7Fun : IsBLSCA cex7Fun :=
  isBLSCA_of_isRGI isRGI_cex7Fun (iInf_cex7Fun_eq_zero ▸ EReal.zero_lt_top)

/-- The function `cex7Fun` fails `IsUBSLSCA`. -/
theorem not_isUBSLSCA_cex7Fun : ¬ IsUBSLSCA cex7Fun := by
  rw [isUBSLSCA_def, iInf_cex7Fun_eq_zero]
  rintro ⟨a, ha, hmain⟩
  obtain ⟨r, hrpos, hra⟩ := exists_pos_real_lt_of_pos_ereal ha
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hrpos
  set N : ℕ := k + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hN1_lt : 1 / ((N : ℝ) + 1) < r := by
    have hlt : 1 / ((N : ℝ) + 1) < 1 / ((k : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by simp [N])
    exact hlt.trans hk
  let u : ℕ → ℝ := fun n ↦ (N : ℝ) + 1 / ((n : ℝ) + 1)
  have hu_val : ∀ n : ℕ, cex7Fun (u n) = ((1 / ((N : ℝ) + 1) : ℝ) : EReal) := by
    intro n
    have hpos_inv : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hle_inv : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) (by positivity)
    have hu_gt_N : (N : ℝ) < u n := by dsimp [u]; linarith
    have hu_pos : 0 < u n := hN_pos.trans hu_gt_N
    have hu_le_N1 : u n ≤ ((N + 1 : ℕ) : ℝ) := by
      dsimp [u]
      push_cast
      linarith
    have hceil_eq : Nat.ceil (u n) = N + 1 := by
      have h1 : N < Nat.ceil (u n) := Nat.lt_ceil.mpr hu_gt_N
      have h2 : Nat.ceil (u n) ≤ N + 1 := Nat.ceil_le.mpr hu_le_N1
      omega
    rw [cex7Fun_def, ite_eq_right (not_le.mpr hu_pos), hceil_eq]
    push_cast
    rfl
  have hu_lim : Tendsto u atTop (𝓝 (N : ℝ)) := by
    simpa [u] using tendsto_const_nhds.add (tendsto_inv_add_nat_zero 1)
  have hanti : Antitone (cex7Fun ∘ u) := fun m n _ ↦ by
    simp only [Function.comp_apply, hu_val, le_rfl]
  have hle_a : ∀ n : ℕ, cex7Fun (u n) ≤ a := fun n ↦ by
    rw [hu_val n]
    exact (EReal.coe_le_coe_iff.mpr hN1_lt.le).trans hra.le
  have hconv : Tendsto (cex7Fun ∘ u) atTop (𝓝 ((1 / ((N : ℝ) + 1) : ℝ) : EReal)) := by
    simp only [Function.comp_def, hu_val]
    exact tendsto_const_nhds
  have hle := hmain (N : ℝ) u hu_lim hanti hle_a _ hconv
  have hfN : cex7Fun (N : ℝ) = ((1 / (N : ℝ) : ℝ) : EReal) := by
    rw [cex7Fun_def, ite_eq_right (not_le.mpr hN_pos), Nat.ceil_natCast]
  rw [hfN, EReal.coe_le_coe_iff] at hle
  have hstrict : 1 / ((N : ℝ) + 1) < 1 / (N : ℝ) :=
    one_div_lt_one_div_of_lt hN_pos (lt_add_one (N : ℝ))
  linarith

end Counterexample7

/-! ### 2. `ISLSC` Does Not Imply `BSLSCA` -/

section Counterexample8

/-- The sequence space $\ell^2(\mathbb{N}, \mathbb{R})$. -/
abbrev L2Seq : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- The sequence space $\ell^2(\mathbb{N}, \mathbb{R})$ equipped with its weak topology. -/
abbrev WeakL2Seq : Type := WeakSpace ℝ L2Seq

/-- Reciprocal-norm function on `WeakL2Seq`, equal to $1 / \|x\|_2$ on nonzero scalar multiples of
standard basis vectors and $1$ elsewhere. -/
noncomputable def cex8Fun (x : WeakL2Seq) : EReal :=
  let y : L2Seq := (toWeakSpace ℝ L2Seq).symm x
  @ite _ (∃ n : ℕ, ∃ c : ℝ, c ≠ 0 ∧ y = c • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1)
    (Classical.propDecidable _) ((1 / ‖y‖ : ℝ) : EReal) 1

/-- Definitional unfolding of `cex8Fun`. -/
theorem cex8Fun_def (x : WeakL2Seq) :
    cex8Fun x =
      @ite _ (∃ n : ℕ, ∃ c : ℝ, c ≠ 0 ∧
          (toWeakSpace ℝ L2Seq).symm x = c • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1)
        (Classical.propDecidable _) ((1 / ‖(toWeakSpace ℝ L2Seq).symm x‖ : ℝ) : EReal) 1 :=
  rfl

private theorem norm_smul_single_two (c : ℝ) (n : ℕ) :
    ‖c • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1‖ = |c| := by
  have h12 : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  rw [norm_smul, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs,
    Real.norm_eq_abs, abs_one, mul_one]

private theorem cex8Fun_toWeakSpace_smul {c : ℝ} (hc : c ≠ 0) (n : ℕ) :
    cex8Fun (toWeakSpace ℝ L2Seq (c • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1)) =
      ((1 / |c| : ℝ) : EReal) := by
  classical
  rw [cex8Fun_def]
  split_ifs with hex
  · rw [LinearEquiv.symm_apply_apply, norm_smul_single_two]
  · exact False.elim (hex ⟨n, c, hc, rfl⟩)

private theorem cex8Fun_zero : cex8Fun 0 = 1 := by
  classical
  rw [cex8Fun_def]
  split_ifs with hex
  · rcases hex with ⟨n, c, hc, heq⟩
    have hnorm := congrArg norm heq
    rw [map_zero, norm_zero, norm_smul_single_two] at hnorm
    exact False.elim (hc (abs_eq_zero.mp hnorm.symm))
  · rfl

/-- Every value of `cex8Fun` is non-negative. -/
theorem cex8Fun_nonneg (x : WeakL2Seq) : 0 ≤ cex8Fun x := by
  classical
  rw [cex8Fun_def]
  split_ifs
  · exact EReal.coe_nonneg.mpr (by positivity)
  · exact zero_le_one

/-- The global infimum of `cex8Fun` is $0$. -/
theorem iInf_cex8Fun_eq_zero : (⨅ x : WeakL2Seq, cex8Fun x) = 0 := by
  refine le_antisymm ?_ (le_iInf cex8Fun_nonneg)
  by_contra hlt
  have hpos : 0 < ⨅ x : WeakL2Seq, cex8Fun x := not_le.mp hlt
  obtain ⟨r, hrpos, hrlt⟩ := exists_pos_real_lt_of_pos_ereal hpos
  set M : ℝ := 1 / r + 1
  have hM_pos : 0 < M := by positivity
  have hM_lt : 1 / M < r := by
    have h1 : 1 / r < M := lt_add_one (1 / r)
    exact (one_div_lt (by positivity) hrpos).mpr h1
  let w : WeakL2Seq := toWeakSpace ℝ L2Seq (M • lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1)
  have hfw : cex8Fun w = ((1 / M : ℝ) : EReal) := by
    rw [cex8Fun_toWeakSpace_smul hM_pos.ne' 0, abs_of_pos hM_pos]
  have hle : ⨅ x : WeakL2Seq, cex8Fun x ≤ cex8Fun w := iInf_le cex8Fun w
  rw [hfw] at hle
  exact (hle.trans_lt (EReal.coe_lt_coe_iff.mpr hM_lt)).not_gt hrlt

private theorem tendsto_weakL2Seq_iff {u : ℕ → WeakL2Seq} {x : WeakL2Seq} :
    Tendsto u atTop (𝓝 x) ↔
      ∀ φ : StrongDual ℝ L2Seq,
        Tendsto (fun n ↦ φ ((toWeakSpace ℝ L2Seq).symm (u n))) atTop
          (𝓝 (φ ((toWeakSpace ℝ L2Seq).symm x))) := by
  refine WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ L2Seq).flip fun a b hab ↦ ?_
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine NormedSpace.norm_le_dual_bound ℝ (a - b) le_rfl fun φ ↦ ?_
  have hφ : φ a = φ b := DFunLike.congr_fun hab φ
  simp [hφ]

private theorem bdd_of_tendsto_real {f : ℕ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L)) :
    ∃ C : ℝ, ∀ n : ℕ, ‖f n‖ ≤ C := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf 1 zero_lt_one
  let s : Finset ℕ := Finset.range (N + 1)
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  refine ⟨max (‖L‖ + 1) (s.sup' hs fun n ↦ ‖f n‖), fun n ↦ ?_⟩
  by_cases hn : n ≤ N
  · exact (Finset.le_sup' (fun k ↦ ‖f k‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans
      (le_max_right _ _)
  · have hdist : ‖f n - L‖ < 1 := by
      simpa [Real.dist_eq] using hN n (le_of_not_ge hn)
    have htri : ‖f n‖ ≤ ‖L‖ + 1 := by
      calc
        ‖f n‖ = ‖(f n - L) + L‖ := by ring_nf
        _ ≤ ‖f n - L‖ + ‖L‖ := norm_add_le _ _
        _ ≤ 1 + ‖L‖ := by linarith
        _ = ‖L‖ + 1 := add_comm _ _
    exact htri.trans (le_max_left _ _)

/-- The function `cex8Fun` satisfies `IsISLSC` everywhere on `WeakL2Seq`. -/
theorem isISLSC_cex8Fun : IsISLSC cex8Fun := by
  classical
  have h12 : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  rw [isISLSC_def]
  intro x
  rw [isISLSCAt_def]
  refine Or.inr ?_
  rintro ⟨u, hu, hmin⟩
  rw [isMinimizingSeq_def, iInf_cex8Fun_eq_zero] at hmin
  let g : ℕ → StrongDual ℝ L2Seq →L[ℝ] ℝ := fun n ↦
    NormedSpace.inclusionInDoubleDual ℝ L2Seq ((toWeakSpace ℝ L2Seq).symm (u n))
  have hpt : ∀ φ : StrongDual ℝ L2Seq, ∃ C : ℝ, ∀ n : ℕ, ‖g n φ‖ ≤ C := by
    intro φ
    simpa [g, NormedSpace.dual_def] using bdd_of_tendsto_real (tendsto_weakL2Seq_iff.mp hu φ)
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  set K : ℝ := max C 1 + 1
  have hK_gt_one : 1 < K := by dsimp [K]; linarith [le_max_right C 1]
  have hK_pos : 0 < K := zero_lt_one.trans hK_gt_one
  have hK_inv_pos : (0 : EReal) < ((1 / K : ℝ) : EReal) :=
    EReal.coe_pos.mpr (one_div_pos.mpr hK_pos)
  obtain ⟨n, hn⟩ := (hmin.eventually_lt_const hK_inv_pos).exists
  let y : L2Seq := (toWeakSpace ℝ L2Seq).symm (u n)
  have hy_norm_le : ‖y‖ ≤ C := by
    have hgn : ‖g n‖ = ‖y‖ :=
      (NormedSpace.inclusionInDoubleDualLi (E := L2Seq) ℝ).norm_map y
    exact hgn ▸ hC n
  have hex : ∃ m : ℕ, ∃ c : ℝ, c ≠ 0 ∧ y = c • lp.single (E := fun _ : ℕ ↦ ℝ) 2 m 1 := by
    by_contra hno
    have hval : cex8Fun (u n) = 1 := by
      rw [cex8Fun_def]
      split_ifs with h
      · exact False.elim (hno h)
      · rfl
    rw [Function.comp_apply, hval] at hn
    have hlt : (1 : ℝ) < 1 / K := by exact_mod_cast hn
    have h1 : 1 * K < 1 := (lt_div_iff₀ hK_pos).mp hlt
    linarith
  obtain ⟨m, c, hc, hy_eq⟩ := hex
  have hy_val : cex8Fun (u n) = ((1 / ‖y‖ : ℝ) : EReal) := by
    rw [cex8Fun_def]
    split_ifs with h
    · rfl
    · exact False.elim (h ⟨m, c, hc, hy_eq⟩)
  have hy_pos : 0 < ‖y‖ := by
    rw [hy_eq, norm_smul_single_two]
    exact abs_pos.mpr hc
  rw [Function.comp_apply, hy_val, EReal.coe_lt_coe_iff] at hn
  have hK_lt_norm : K < ‖y‖ := (one_div_lt_one_div hy_pos hK_pos).mp hn
  have hC_lt_K : C < K := by dsimp [K]; linarith [le_max_left C 1]
  linarith

private theorem bessel_sum_le_norm_sq (φ : StrongDual ℝ L2Seq) (s : Finset ℕ) :
    ∑ n ∈ s, (φ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1)) ^ 2 ≤ ‖φ‖ ^ 2 := by
  have h12 : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let a : ℕ → ℝ := fun n ↦ φ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1)
  let v : L2Seq := ∑ n ∈ s, lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (a n)
  set S : ℝ := ∑ n ∈ s, (a n) ^ 2
  have hφv : φ v = S := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hsmul :
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (a n) =
          a n • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1 := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, smul_eq_mul, sq]
  have hv_norm : ‖v‖ ^ 2 = S := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hsum := lp.norm_sum_single hp a s
    have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    rw [h2] at hsum
    simpa [v, S, Real.norm_eq_abs, sq_abs] using hsum
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun n _ ↦ sq_nonneg (a n)
  have hle_op : S ≤ ‖φ‖ * ‖v‖ := by
    calc
      S = φ v := hφv.symm
      _ ≤ ‖φ v‖ := Real.le_norm_self _
      _ ≤ ‖φ‖ * ‖v‖ := φ.le_opNorm v
  by_cases hS0 : S = 0
  · rw [hS0]
    exact sq_nonneg ‖φ‖
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    have hsq : S * S ≤ ‖φ‖ ^ 2 * S := by
      calc
        S * S = S ^ 2 := (sq S).symm
        _ ≤ (‖φ‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ hS_nonneg hle_op 2
        _ = ‖φ‖ ^ 2 * ‖v‖ ^ 2 := mul_pow ‖φ‖ ‖v‖ 2
        _ = ‖φ‖ ^ 2 * S := by rw [hv_norm]
    exact le_of_mul_le_mul_right hsq hS_pos

/-- The function `cex8Fun` fails `IsBSLSCAAt` at $0$. -/
theorem not_isBSLSCAAt_cex8Fun : ¬ IsBSLSCAAt cex8Fun 0 := by
  rw [isBSLSCAAt_def, iInf_cex8Fun_eq_zero]
  rintro ⟨a, ha, hmain⟩
  obtain ⟨r, hrpos, hra⟩ := exists_pos_real_lt_of_pos_ereal ha
  set M : ℝ := max 2 (1 / r + 1)
  have hM_ge2 : 2 ≤ M := le_max_left 2 (1 / r + 1)
  have hM_pos : 0 < M := by linarith
  have hM_inv_lt_one : 1 / M < 1 := by
    have hle : 1 / M ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hM_ge2
    linarith
  have hM_inv_lt_r : 1 / M < r := by
    have h1 : 1 / r < M := (lt_add_one (1 / r)).trans_le (le_max_right 2 (1 / r + 1))
    exact (one_div_lt hM_pos hrpos).mpr h1
  let u : ℕ → WeakL2Seq := fun n ↦
    toWeakSpace ℝ L2Seq (M • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1)
  have hu_val : ∀ n : ℕ, cex8Fun (u n) = ((1 / M : ℝ) : EReal) := fun n ↦ by
    rw [cex8Fun_toWeakSpace_smul hM_pos.ne' n, abs_of_pos hM_pos]
  have hu_weak : Tendsto u atTop (𝓝 0) := by
    rw [tendsto_weakL2Seq_iff]
    intro φ
    rw [map_zero, map_zero]
    have hsumm : Summable fun n : ℕ ↦ (φ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1)) ^ 2 :=
      summable_of_sum_le (fun n ↦ sq_nonneg _) (bessel_sum_le_norm_sq φ)
    have hsq_lim :
        Tendsto (fun n : ℕ ↦ (φ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1)) ^ 2) atTop (𝓝 0) :=
      hsumm.tendsto_atTop_zero
    have hcoord_lim :
        Tendsto (fun n : ℕ ↦ φ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1)) atTop (𝓝 0) := by
      have hsqrt :
          Tendsto (fun n : ℕ ↦ Real.sqrt ((φ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1)) ^ 2))
            atTop (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim
      simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at hsqrt
      simpa [Real.norm_eq_abs] using tendsto_zero_iff_norm_tendsto_zero.mpr hsqrt
    have hsmul_lim :
        Tendsto (fun n : ℕ ↦ M * φ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1)) atTop (𝓝 (M * 0)) :=
      tendsto_const_nhds.mul hcoord_lim
    simpa [u, map_smul, smul_eq_mul, mul_zero] using hsmul_lim
  have hanti : Antitone (cex8Fun ∘ u) := fun m n _ ↦ by
    simp only [Function.comp_apply, hu_val, le_rfl]
  have hle_a : ∀ n : ℕ, cex8Fun (u n) ≤ a := fun n ↦ by
    rw [hu_val n]
    exact (EReal.coe_le_coe_iff.mpr hM_inv_lt_r.le).trans hra.le
  have hconv : Tendsto (cex8Fun ∘ u) atTop (𝓝 ((1 / M : ℝ) : EReal)) := by
    simp only [Function.comp_def, hu_val]
    exact tendsto_const_nhds
  have hle := hmain u hu_weak hanti hle_a _ hconv
  rw [cex8Fun_zero] at hle
  have h1 : (1 : ℝ) ≤ 1 / M := by exact_mod_cast hle
  linarith

/-- The function `cex8Fun` fails `IsBSLSCA`. -/
theorem not_isBSLSCA_cex8Fun : ¬ IsBSLSCA cex8Fun := by
  rw [isBSLSCA_def]
  exact fun h ↦ not_isBSLSCAAt_cex8Fun (h 0)

end Counterexample8

/-! ### 3. `TLC` Does Not Imply `SQRGI` -/

section Counterexample9

/-- Piecewise-linear function on $[-1, 1]$ equal to $0$ on $[-1, 0]$, $1 - x$ on $(0, 1)$, and
$1$ at $1$. -/
noncomputable def cex9Fun (x : Set.Icc (-1 : ℝ) 1) : EReal :=
  if x.1 ≤ 0 then 0 else if x.1 < 1 then ((1 - x.1 : ℝ) : EReal) else 1

/-- Definitional unfolding of `cex9Fun`. -/
theorem cex9Fun_def (x : Set.Icc (-1 : ℝ) 1) :
    cex9Fun x = if x.1 ≤ 0 then 0 else if x.1 < 1 then ((1 - x.1 : ℝ) : EReal) else 1 :=
  rfl

/-- The values of `cex9Fun` lie in $[0, 1]$. -/
theorem cex9Fun_bounds (x : Set.Icc (-1 : ℝ) 1) : 0 ≤ cex9Fun x ∧ cex9Fun x ≤ 1 := by
  rw [cex9Fun_def]
  split_ifs with hx0 hx1
  · exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨EReal.coe_nonneg.mpr (by linarith), ?_⟩
    exact_mod_cast (by linarith [not_le.mp hx0] : 1 - x.1 ≤ 1)
  · exact ⟨zero_le_one, le_rfl⟩

/-- The global infimum of `cex9Fun` is $0$. -/
theorem iInf_cex9Fun_eq_zero : (⨅ x : Set.Icc (-1 : ℝ) 1, cex9Fun x) = 0 :=
  iInf_eq_zero_of_nonneg_of_mem (fun x ↦ (cex9Fun_bounds x).1)
    (by simp [cex9Fun_def] : cex9Fun ⟨0, by norm_num⟩ = 0)

/-- The function `cex9Fun` satisfies `IsTLC` everywhere on $[-1, 1]$. -/
theorem isTLC_cex9Fun : IsTLC cex9Fun := by
  rw [isTLC_def]
  intro x
  rw [isTLCAt_def, iInf_cex9Fun_eq_zero]
  by_cases hx : x.1 ≤ 0
  · exact Or.inl (by simp [cex9Fun_def, hx])
  · have hxpos : 0 < x.1 := lt_of_not_ge hx
    refine Or.inr ⟨⟨0, by norm_num⟩, {z : Set.Icc (-1 : ℝ) 1 | 0 < z.1},
      (isOpen_Ioi.preimage continuous_subtype_val).mem_nhds hxpos, fun z hz ↦ ?_⟩
    have h0 : cex9Fun ⟨0, by norm_num⟩ = 0 := by simp [cex9Fun_def]
    rw [h0, cex9Fun_def, ite_eq_right (not_le.mpr hz)]
    split_ifs with hz1
    · exact EReal.coe_pos.mpr (sub_pos.mpr hz1)
    · exact zero_lt_one

/-- The function `cex9Fun` fails `IsSQRGIAt` at $1$. -/
theorem not_isSQRGIAt_cex9Fun : ¬ IsSQRGIAt cex9Fun ⟨1, by norm_num⟩ := by
  let x₁ : Set.Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
  let u : ℕ → Set.Icc (-1 : ℝ) 1 := fun n ↦
    ⟨1 - 1 / ((n : ℝ) + 2), ⟨by
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith, by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith⟩⟩
  have hu_lim : Tendsto u atTop (𝓝 x₁) := by
    rw [tendsto_Icc_iff]
    simpa [u, x₁] using tendsto_const_nhds.sub (tendsto_inv_add_nat_zero 2)
  have hu_min : IsMinimizingSeq cex9Fun u := by
    rw [isMinimizingSeq_def, iInf_cex9Fun_eq_zero]
    have hval : ∀ n : ℕ, cex9Fun (u n) = ((1 / ((n : ℝ) + 2) : ℝ) : EReal) := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      have h0 : ¬ (u n).1 ≤ 0 := not_le.mpr (by dsimp [u]; linarith)
      have h1 : (u n).1 < 1 := by dsimp [u]; linarith
      rw [cex9Fun_def, ite_eq_right h0, ite_eq_left h1]
      congr 1
      dsimp [u]
      ring
    simp only [Function.comp_def, hval]
    exact EReal.tendsto_coe.mpr (tendsto_inv_add_nat_zero 2)
  refine not_isSQRGIAt_of_witness u hu_lim hu_min ?_
  rintro ⟨v, hv_min, hv_lim⟩
  have hv_nonpos : ∀ n : ℕ, (v n).1 ≤ 0 := by
    intro n
    by_contra hgt
    have hpos : 0 < (v n).1 := lt_of_not_ge hgt
    have hmin_eq : cex9Fun (v n) = 0 := by
      have h := hv_min n
      rwa [mem_argmin_iff, iInf_cex9Fun_eq_zero] at h
    rw [cex9Fun_def, ite_eq_right hgt] at hmin_eq
    split_ifs at hmin_eq with h1
    · have : 0 < 1 - (v n).1 := sub_pos.mpr h1
      have : (0 : EReal) < ((1 - (v n).1 : ℝ) : EReal) := EReal.coe_pos.mpr this
      exact this.ne' hmin_eq
    · exact one_ne_zero hmin_eq
  have hv_real : Tendsto (fun n ↦ (v n).1) atTop (𝓝 (1 : ℝ)) :=
    tendsto_Icc_iff.mp hv_lim
  obtain ⟨n, hn⟩ := (hv_real.eventually (Ioi_mem_nhds zero_lt_one)).exists
  exact (hv_nonpos n).not_gt hn

/-- The function `cex9Fun` fails `IsSQRGI`. -/
theorem not_isSQRGI_cex9Fun : ¬ IsSQRGI cex9Fun := by
  rw [isSQRGI_def]
  exact fun h ↦ not_isSQRGIAt_cex9Fun (h ⟨1, by norm_num⟩)

end Counterexample9

/-! ### 4. `PLC` Does Not Imply `SLQC` -/

section Counterexample10

/-- Three-valued step function on $[0, 1]$ equal to $2$ at $0$, $0$ on $(0, 1)$, and $1$ at $1$. -/
noncomputable def cex10Fun (x : Set.Icc (0 : ℝ) 1) : EReal :=
  if x.1 = 0 then 2 else if x.1 < 1 then 0 else 1

/-- Definitional unfolding of `cex10Fun`. -/
theorem cex10Fun_def (x : Set.Icc (0 : ℝ) 1) :
    cex10Fun x = if x.1 = 0 then 2 else if x.1 < 1 then 0 else 1 :=
  rfl

/-- The values of `cex10Fun` lie in $[0, 2]$. -/
theorem cex10Fun_bounds (x : Set.Icc (0 : ℝ) 1) : 0 ≤ cex10Fun x ∧ cex10Fun x ≤ 2 := by
  rw [cex10Fun_def]
  split_ifs
  · exact ⟨by norm_num, le_rfl⟩
  · exact ⟨le_rfl, by norm_num⟩
  · exact ⟨zero_le_one, by norm_num⟩

/-- The global infimum of `cex10Fun` is $0$. -/
theorem iInf_cex10Fun_eq_zero : (⨅ x : Set.Icc (0 : ℝ) 1, cex10Fun x) = 0 := by
  refine iInf_eq_zero_of_nonneg_of_mem (fun x ↦ (cex10Fun_bounds x).1)
    (x₀ := ⟨1 / 2, by norm_num⟩) ?_
  rw [cex10Fun_def, ite_eq_right (by norm_num), ite_eq_left (by norm_num)]

private theorem isJump_cex10Fun_one_two : IsJump cex10Fun 1 2 := by
  rw [isJump_def]
  refine ⟨by norm_num, ⟨⟨1, by norm_num⟩, by simp [cex10Fun_def]⟩,
    ⟨⟨0, by norm_num⟩, by simp [cex10Fun_def]⟩, ?_⟩
  rintro ⟨z, hz1, hz2⟩
  rw [cex10Fun_def] at hz1 hz2
  split_ifs at hz1 hz2
  · exact lt_irrefl (2 : EReal) hz2
  · exact (by norm_num : ¬ (1 : EReal) < 0) hz1
  · exact lt_irrefl (1 : EReal) hz1

/-- The function `cex10Fun` satisfies `IsPLC` everywhere on $[0, 1]$. -/
theorem isPLC_cex10Fun : IsPLC cex10Fun := by
  rw [isPLC_def]
  intro x
  rw [isPLCAt_def]
  intro y hyx hnjump
  have hy_cases : cex10Fun y = 2 ∨ cex10Fun y = 0 ∨ cex10Fun y = 1 := by
    rw [cex10Fun_def]
    split_ifs <;> simp
  rcases hy_cases with hy2 | hy0 | hy1
  · exfalso
    rw [hy2] at hyx
    exact hyx.not_ge (cex10Fun_bounds x).2
  · refine ⟨Set.univ, Filter.univ_mem, ?_⟩
    rw [hy0]
    exact le_iInf₂ fun z _ ↦ (cex10Fun_bounds z).1
  · exfalso
    have hx_cases : cex10Fun x = 2 ∨ cex10Fun x = 0 ∨ cex10Fun x = 1 := by
      rw [cex10Fun_def]
      split_ifs <;> simp
    have hx2 : cex10Fun x = 2 := by
      rcases hx_cases with h | h | h
      · exact h
      · rw [hy1, h] at hyx
        exact False.elim ((by norm_num : ¬ (1 : EReal) < 0) hyx)
      · rw [hy1, h] at hyx
        exact False.elim (lt_irrefl (1 : EReal) hyx)
    rw [isJumpPoint_def] at hnjump
    exact hnjump (Or.inr (hy1 ▸ hx2 ▸ isJump_cex10Fun_one_two))

/-- The function `cex10Fun` fails `IsSLQCAt` at $0$. -/
theorem not_isSLQCAt_cex10Fun : ¬ IsSLQCAt cex10Fun ⟨0, by norm_num⟩ := by
  rw [isSLQCAt_def]
  intro h
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let y : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hyx : cex10Fun y < cex10Fun x₀ := by
    have hy1 : cex10Fun y = 1 := by simp [cex10Fun_def, y]
    have hx2 : cex10Fun x₀ = 2 := by simp [cex10Fun_def, x₀]
    rw [hy1, hx2]
    norm_num
  let u : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨1 / ((n : ℝ) + 2), ⟨by positivity,
      div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩
  have hu_lim : Tendsto u atTop (𝓝 x₀) := by
    rw [tendsto_Icc_iff]
    simpa [u, x₀] using tendsto_inv_add_nat_zero 2
  have hu_val : ∀ n : ℕ, cex10Fun (u n) = 0 := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hlt : 1 / ((n : ℝ) + 2) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    rw [cex10Fun_def, ite_eq_right hpos.ne', ite_eq_left hlt]
  have hle := h y hyx u hu_lim
  have hcomp : cex10Fun ∘ u = fun _ ↦ (0 : EReal) := funext hu_val
  rw [hcomp, liminf_const] at hle
  have hy1 : cex10Fun y = 1 := by simp [cex10Fun_def, y]
  rw [hy1] at hle
  exact (by norm_num : ¬ (1 : EReal) ≤ 0) hle

/-- The function `cex10Fun` fails `IsSLQC`. -/
theorem not_isSLQC_cex10Fun : ¬ IsSLQC cex10Fun := by
  rw [isSLQC_def]
  exact fun h ↦ not_isSLQCAt_cex10Fun (h ⟨0, by norm_num⟩)

end Counterexample10

/-! ### 5. `SM` Does Not Imply `SPLC` -/

section Counterexample11

/-- Asymmetric tent function on $[0, 3]$ equal to $x$ on $[0, 2]$ and $3 - x$ on $(2, 3]$. -/
noncomputable def cex11Fun (x : Set.Icc (0 : ℝ) 3) : EReal :=
  if x.1 ≤ 2 then (x.1 : EReal) else ((3 - x.1 : ℝ) : EReal)

/-- Definitional unfolding of `cex11Fun`. -/
theorem cex11Fun_def (x : Set.Icc (0 : ℝ) 3) :
    cex11Fun x = if x.1 ≤ 2 then (x.1 : EReal) else ((3 - x.1 : ℝ) : EReal) :=
  rfl

/-- The values of `cex11Fun` lie in $[0, 2]$. -/
theorem cex11Fun_bounds (x : Set.Icc (0 : ℝ) 3) : 0 ≤ cex11Fun x ∧ cex11Fun x ≤ 2 := by
  rw [cex11Fun_def]
  split_ifs with hx
  · exact ⟨EReal.coe_nonneg.mpr x.2.1, EReal.coe_le_coe_iff.mpr hx⟩
  · have hlt : 2 < x.1 := lt_of_not_ge hx
    refine ⟨EReal.coe_nonneg.mpr (by linarith [x.2.2]), ?_⟩
    change ((3 - x.1 : ℝ) : EReal) ≤ ((2 : ℝ) : EReal)
    exact EReal.coe_le_coe_iff.mpr (by linarith)

private theorem continuousAt_cex11Fun_of_ne {x : Set.Icc (0 : ℝ) 3} (hx : x.1 ≠ 2) :
    ContinuousAt cex11Fun x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hcont : ContinuousAt (fun z : Set.Icc (0 : ℝ) 3 ↦ (z.1 : EReal)) x :=
      continuous_coe_real_ereal.continuousAt.comp continuous_subtype_val.continuousAt
    refine hcont.congr ?_
    filter_upwards [(isOpen_Iio.preimage continuous_subtype_val).mem_nhds hlt] with z hz
    rw [cex11Fun_def, ite_eq_left (le_of_lt hz)]
  · have hcont : ContinuousAt (fun z : Set.Icc (0 : ℝ) 3 ↦ ((3 - z.1 : ℝ) : EReal)) x :=
      continuous_coe_real_ereal.continuousAt.comp
        (continuous_const.sub continuous_subtype_val).continuousAt
    refine hcont.congr ?_
    filter_upwards [(isOpen_Ioi.preimage continuous_subtype_val).mem_nhds hgt] with z hz
    rw [cex11Fun_def, ite_eq_right (not_le.mpr hz)]

private theorem exists_ge_abs_sub_lt {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {u : I → Set.Icc (0 : ℝ) 3} {x : Set.Icc (0 : ℝ) 3} (hx : x.1 = 2)
    (hu : Tendsto u atTop (𝓝 x)) (γ : I) {δ : ℝ} (hδ : 0 < δ) :
    ∃ β : I, γ ≤ β ∧ |(u β).1 - 2| < δ := by
  have hu_real : Tendsto (fun β ↦ (u β).1) atTop (𝓝 2) :=
    hx ▸ continuous_subtype_val.continuousAt.tendsto.comp hu
  obtain ⟨β₀, hβ₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hu_real δ hδ)
  obtain ⟨β, hγβ, hβ₀β⟩ := exists_ge_ge γ β₀
  exact ⟨β, hγβ, by simpa [Real.dist_eq] using hβ₀ β hβ₀β⟩

private theorem not_cex11Fun_lt_one_of_tendsto {I : Type} [Preorder I] [IsDirectedOrder I]
    [Nonempty I] {u : I → Set.Icc (0 : ℝ) 3} {x : Set.Icc (0 : ℝ) 3} (hx : x.1 = 2)
    (hu : Tendsto u atTop (𝓝 x)) (hanti : Antitone (cex11Fun ∘ u)) (γ : I) :
    ¬ cex11Fun (u γ) < 1 := by
  intro hlt
  have hnonneg : 0 ≤ cex11Fun (u γ) := (cex11Fun_bounds (u γ)).1
  set s : ℝ := (cex11Fun (u γ)).toReal
  have hs_eq : (s : EReal) = cex11Fun (u γ) :=
    EReal.coe_toReal (hlt.trans (EReal.coe_lt_top 1)).ne_top
      (lt_of_lt_of_le EReal.bot_lt_zero hnonneg).ne'
  have hs_lt : s < 1 := by
    rw [← hs_eq] at hlt
    exact EReal.coe_lt_coe_iff.mp hlt
  obtain ⟨β, hγβ, habs⟩ := exists_ge_abs_sub_lt hx hu γ (by positivity : 0 < (1 - s) / 2)
  rw [abs_lt] at habs
  have hgt_s : (s : EReal) < cex11Fun (u β) := by
    rw [cex11Fun_def]
    split_ifs <;> exact EReal.coe_lt_coe_iff.mpr (by linarith)
  rw [hs_eq] at hgt_s
  exact hgt_s.not_ge (hanti hγβ)

private theorem isSMAt_cex11Fun_two {x : Set.Icc (0 : ℝ) 3} (hx : x.1 = 2) :
    IsSMAt cex11Fun x := by
  rw [isSMAt_def]
  intro I _ _ _ u hu hanti α
  have hx_val : cex11Fun x = ((2 : ℝ) : EReal) := by
    rw [cex11Fun_def, ite_eq_left (by linarith), hx]
  rw [hx_val]
  by_contra hlt
  have hlt2 : cex11Fun (u α) < ((2 : ℝ) : EReal) := lt_of_not_ge hlt
  have hge1 : 1 ≤ cex11Fun (u α) :=
    le_of_not_gt (not_cex11Fun_lt_one_of_tendsto hx hu hanti α)
  set s : ℝ := (cex11Fun (u α)).toReal
  have hs_eq : (s : EReal) = cex11Fun (u α) :=
    EReal.coe_toReal (hlt2.trans (EReal.coe_lt_top 2)).ne_top
      (lt_of_lt_of_le (EReal.bot_lt_zero.trans zero_lt_one) hge1).ne'
  have hs_lt : s < 2 := by
    rw [← hs_eq] at hlt2
    exact EReal.coe_lt_coe_iff.mp hlt2
  obtain ⟨β, hαβ, habs⟩ := exists_ge_abs_sub_lt hx hu α (sub_pos.mpr hs_lt)
  rw [abs_lt] at habs
  by_cases hle2 : (u β).1 ≤ 2
  · have hval : cex11Fun (u β) = ((u β).1 : EReal) := by
      rw [cex11Fun_def, ite_eq_left hle2]
    have hgt : (s : EReal) < cex11Fun (u β) := by
      rw [hval, EReal.coe_lt_coe_iff]
      linarith
    rw [hs_eq] at hgt
    exact hgt.not_ge (hanti hαβ)
  · have hlt1 : cex11Fun (u β) < 1 := by
      rw [cex11Fun_def, ite_eq_right hle2]
      exact EReal.coe_lt_coe_iff.mpr (by linarith [not_le.mp hle2])
    exact not_cex11Fun_lt_one_of_tendsto hx hu hanti β hlt1

/-- The function `cex11Fun` satisfies `IsSM` everywhere on $[0, 3]$. -/
theorem isSM_cex11Fun : IsSM cex11Fun := by
  rw [isSM_def]
  intro x
  by_cases hx : x.1 = 2
  · exact isSMAt_cex11Fun_two hx
  · exact isSMAt_of_continuousAt (continuousAt_cex11Fun_of_ne hx)

/-- The function `cex11Fun` fails `IsSPLCAt` at $2$. -/
theorem not_isSPLCAt_cex11Fun : ¬ IsSPLCAt cex11Fun ⟨2, by norm_num⟩ := by
  rw [isSPLCAt_def]
  intro h
  let x₀ : Set.Icc (0 : ℝ) 3 := ⟨2, by norm_num⟩
  let y : Set.Icc (0 : ℝ) 3 := ⟨3 / 2, by norm_num⟩
  have hy_val : cex11Fun y = ((3 / 2 : ℝ) : EReal) := by
    rw [cex11Fun_def, ite_eq_left (by norm_num : (3 / 2 : ℝ) ≤ 2)]
  have hx_val : cex11Fun x₀ = ((2 : ℝ) : EReal) := by
    rw [cex11Fun_def, ite_eq_left (by norm_num : (2 : ℝ) ≤ 2)]
  have hyx : cex11Fun y < cex11Fun x₀ := by
    rw [hy_val, hx_val]
    exact EReal.coe_lt_coe_iff.mpr (by norm_num)
  have hnjump : ¬ IsJumpPoint cex11Fun x₀ y := by
    rw [isJumpPoint_def]
    rintro (hxy | hyx_jump)
    · rw [isJump_def, hx_val, hy_val, EReal.coe_lt_coe_iff] at hxy
      linarith
    · rw [isJump_def, hx_val, hy_val] at hyx_jump
      refine hyx_jump.2.2.2 ⟨⟨7 / 4, by norm_num⟩, ?_⟩
      have hz_val : cex11Fun ⟨7 / 4, by norm_num⟩ = ((7 / 4 : ℝ) : EReal) := by
        rw [cex11Fun_def, ite_eq_left (by norm_num : (7 / 4 : ℝ) ≤ 2)]
      rw [hz_val, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
      constructor <;> norm_num
  let u : ℕ → Set.Icc (0 : ℝ) 3 := fun n ↦
    ⟨2 + 1 / ((n : ℝ) + 2), ⟨by positivity, by
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith⟩⟩
  have hu_lim : Tendsto u atTop (𝓝 x₀) := by
    rw [tendsto_Icc_iff]
    simpa [u, x₀] using tendsto_const_nhds.add (tendsto_inv_add_nat_zero 2)
  have hev := h y hyx hnjump u hu_lim
  obtain ⟨n, hn⟩ := hev.exists
  have hun_gt : ¬ (u n).1 ≤ 2 := by
    dsimp [u]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hun_val : cex11Fun (u n) = ((3 - (u n).1 : ℝ) : EReal) := by
    rw [cex11Fun_def, ite_eq_right hun_gt]
  rw [hy_val, hun_val, EReal.coe_le_coe_iff] at hn
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  dsimp [u] at hn
  linarith

/-- The function `cex11Fun` fails `IsSPLC`. -/
theorem not_isSPLC_cex11Fun : ¬ IsSPLC cex11Fun := by
  rw [isSPLC_def]
  exact fun h ↦ not_isSPLCAt_cex11Fun (h ⟨2, by norm_num⟩)

end Counterexample11

/-! ### 6. `QRGI` Does Not Imply `SQRGI` -/

section Counterexample12

/-- The real numbers equipped with the countable complement topology, in which `U` is open iff
`U = ∅` or `Uᶜ` is countable. -/
@[ext]
structure CocountableReal where
  /-- The underlying real number. -/
  val : ℝ

/-- Extensionality eta-reduction for `CocountableReal`. -/
@[simp, grind =]
theorem cocountableReal_eta (x : CocountableReal) : ⟨x.val⟩ = x :=
  rfl

instance : Inhabited CocountableReal := ⟨⟨0⟩⟩

instance : TopologicalSpace CocountableReal where
  IsOpen U := U = ∅ ∨ Uᶜ.Countable
  isOpen_univ := Or.inr (by simp)
  isOpen_inter s t := by
    rintro (rfl | hs) (rfl | ht)
    · exact Or.inl (Set.empty_inter _)
    · exact Or.inl (Set.empty_inter _)
    · exact Or.inl (Set.inter_empty _)
    · rw [Set.compl_inter]
      exact Or.inr (hs.union ht)
  isOpen_sUnion S hS := by
    by_cases hem : ⋃₀ S = ∅
    · exact Or.inl hem
    · obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hem
      obtain ⟨U, hUS, hyU⟩ := Set.mem_sUnion.mp hy
      rcases hS U hUS with rfl | hUc
      · cases hyU
      · exact Or.inr (hUc.mono (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hUS)))

/-- Characterization of open sets in `CocountableReal`. -/
@[simp, grind =]
theorem isOpen_cocountableReal_iff {U : Set CocountableReal} :
    IsOpen U ↔ U = ∅ ∨ Uᶜ.Countable :=
  Iff.rfl

private theorem not_countable_univ_cocountableReal :
    ¬ (Set.univ : Set CocountableReal).Countable := by
  intro huniv
  let e : ℝ ≃ CocountableReal :=
    ⟨CocountableReal.mk, CocountableReal.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩
  have hreal : (Set.univ : Set ℝ).Countable := by
    simpa [Set.preimage_univ] using huniv.preimage e.injective
  exact Cardinal.not_countable_real hreal

private theorem exists_ne_mem_of_isOpen_cocountableReal {U : Set CocountableReal}
    (hU : IsOpen U) {x : CocountableReal} (hx : x ∈ U) :
    ∃ y ∈ U, y ≠ x := by
  rcases isOpen_cocountableReal_iff.mp hU with rfl | hUc
  · cases hx
  · by_contra hno
    have hsub : U ⊆ {x} := fun y hy ↦ by
      by_contra hyx
      exact hno ⟨y, hy, hyx⟩
    have hcompl : ({x}ᶜ : Set CocountableReal).Countable :=
      hUc.mono (Set.compl_subset_compl.mpr hsub)
    have huniv : (Set.univ : Set CocountableReal).Countable := by
      have hunion : (Set.univ : Set CocountableReal) = insert x {x}ᶜ := by
        ext y
        simp [em]
      rw [hunion]
      exact hcompl.insert x
    exact not_countable_univ_cocountableReal huniv

private theorem tendsto_cocountableReal_eventually_const {u : ℕ → CocountableReal}
    {x : CocountableReal} (hu : Tendsto u atTop (𝓝 x)) :
    ∀ᶠ n in atTop, u n = x := by
  let S : Set CocountableReal := (Set.range u) \ {x}
  have hSc : S.Countable := (Set.countable_range u).mono Set.sdiff_subset
  have hUopen : IsOpen Sᶜ := isOpen_cocountableReal_iff.mpr (Or.inr (by simpa using hSc))
  have hxU : x ∈ Sᶜ := fun hxS ↦ hxS.2 rfl
  refine (hu.eventually (hUopen.mem_nhds hxU)).mono fun n hn ↦ ?_
  by_contra hne
  exact hn ⟨⟨n, rfl⟩, hne⟩

/-- Counterexample function on `CocountableReal × ℝ` equal to $1$ at $(0, 0)$ and $|y|$
elsewhere. -/
noncomputable def cex12Fun (p : CocountableReal × ℝ) : EReal :=
  if p.1.val = 0 ∧ p.2 = 0 then 1 else ((|p.2| : ℝ) : EReal)

/-- Definitional unfolding of `cex12Fun`. -/
theorem cex12Fun_def (p : CocountableReal × ℝ) :
    cex12Fun p = if p.1.val = 0 ∧ p.2 = 0 then 1 else ((|p.2| : ℝ) : EReal) :=
  rfl

/-- Every value of `cex12Fun` is non-negative. -/
theorem cex12Fun_nonneg (p : CocountableReal × ℝ) : 0 ≤ cex12Fun p := by
  rw [cex12Fun_def]
  split_ifs
  · exact zero_le_one
  · exact EReal.coe_nonneg.mpr (abs_nonneg _)

/-- The global infimum of `cex12Fun` is $0$. -/
theorem iInf_cex12Fun_eq_zero : (⨅ p : CocountableReal × ℝ, cex12Fun p) = 0 :=
  iInf_eq_zero_of_nonneg_of_mem cex12Fun_nonneg
    (by simp [cex12Fun_def] : cex12Fun (⟨1⟩, 0) = 0)

/-- The function `cex12Fun` satisfies `IsQRGI` everywhere on `CocountableReal × ℝ`. -/
theorem isQRGI_cex12Fun : IsQRGI cex12Fun := by
  rw [isQRGI_def]
  rintro ⟨x, y⟩
  rw [isQRGIAt_def, iInf_cex12Fun_eq_zero]
  by_cases hy : y = 0
  · subst hy
    refine Or.inl fun V hV ↦ ?_
    by_cases hx : x.val = 0
    · rw [nhds_prod_eq, Filter.mem_prod_iff] at hV
      obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := hV
      obtain ⟨W, hWU₁, hWopen, hxW⟩ := mem_nhds_iff.mp hU₁
      obtain ⟨z, hzW, hzx⟩ := exists_ne_mem_of_isOpen_cocountableReal hWopen hxW
      have hz0 : z.val ≠ 0 := fun hzv ↦ hzx (CocountableReal.ext (hzv.trans hx.symm))
      have hmem : (z, (0 : ℝ)) ∈ V := hsub ⟨hWU₁ hzW, mem_of_mem_nhds hU₂⟩
      refine ⟨(z, 0), hmem, ?_⟩
      simp [cex12Fun_def, hz0]
    · refine ⟨(x, 0), mem_of_mem_nhds hV, ?_⟩
      simp [cex12Fun_def, hx]
  · have hypos : 0 < |y| := abs_pos.mpr hy
    let U : Set (CocountableReal × ℝ) := {q | |y| / 2 < |q.2|}
    have hUopen : IsOpen U :=
      isOpen_Ioi.preimage (continuous_abs.comp continuous_snd)
    have hUmem : U ∈ 𝓝 (x, y) := hUopen.mem_nhds (by dsimp [U]; linarith)
    refine Or.inr ⟨U, hUmem, ?_⟩
    have hle : ((|y| / 2 : ℝ) : EReal) ≤ ⨅ q ∈ U, cex12Fun q := by
      refine le_iInf₂ fun q hq ↦ ?_
      have hq_pos : 0 < |q.2| := lt_trans (by positivity) hq
      have hq_ne : q.2 ≠ 0 := abs_pos.mp hq_pos
      rw [cex12Fun_def, ite_eq_right (fun h ↦ hq_ne h.2), EReal.coe_le_coe_iff]
      exact hq.le
    exact (EReal.coe_pos.mpr (by positivity)).trans_le hle

/-- The function `cex12Fun` fails `IsSQRGIAt` at $(0, 0)$. -/
theorem not_isSQRGIAt_cex12Fun : ¬ IsSQRGIAt cex12Fun (⟨0⟩, 0) := by
  let p₀ : CocountableReal × ℝ := (⟨0⟩, 0)
  let u : ℕ → CocountableReal × ℝ := fun n ↦ (⟨0⟩, 1 / ((n : ℝ) + 1))
  have hu_lim : Tendsto u atTop (𝓝 p₀) := by
    rw [nhds_prod_eq]
    exact tendsto_const_nhds.prodMk (tendsto_inv_add_nat_zero 1)
  have hu_min : IsMinimizingSeq cex12Fun u := by
    rw [isMinimizingSeq_def, iInf_cex12Fun_eq_zero]
    have hval : ∀ n : ℕ, cex12Fun (u n) = ((1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [cex12Fun_def, ite_eq_right (fun h ↦ hpos.ne' h.2), abs_of_pos hpos]
    simp only [Function.comp_def, hval]
    exact EReal.tendsto_coe.mpr (tendsto_inv_add_nat_zero 1)
  refine not_isSQRGIAt_of_witness u hu_lim hu_min ?_
  rintro ⟨v, hv_min, hv_lim⟩
  have hfst : Tendsto (fun n ↦ (v n).1) atTop (𝓝 (⟨0⟩ : CocountableReal)) :=
    continuous_fst.continuousAt.tendsto.comp hv_lim
  obtain ⟨n, hn⟩ := (tendsto_cocountableReal_eventually_const hfst).exists
  have hmin_eq : cex12Fun (v n) = 0 := by
    have h := hv_min n
    rwa [mem_argmin_iff, iInf_cex12Fun_eq_zero] at h
  have hvn1 : (v n).1.val = 0 := congrArg CocountableReal.val hn
  by_cases hvn2 : (v n).2 = 0
  · rw [cex12Fun_def, ite_eq_left ⟨hvn1, hvn2⟩] at hmin_eq
    exact one_ne_zero hmin_eq
  · rw [cex12Fun_def, ite_eq_right (fun h ↦ hvn2 h.2)] at hmin_eq
    have hpos : (0 : EReal) < ((|(v n).2| : ℝ) : EReal) := EReal.coe_pos.mpr (abs_pos.mpr hvn2)
    exact hpos.ne' hmin_eq

/-- The function `cex12Fun` fails `IsSQRGI`. -/
theorem not_isSQRGI_cex12Fun : ¬ IsSQRGI cex12Fun := by
  rw [isSQRGI_def]
  exact fun h ↦ not_isSQRGIAt_cex12Fun (h (⟨0⟩, 0))

end Counterexample12

end Papers.arxiv_2504_07451
