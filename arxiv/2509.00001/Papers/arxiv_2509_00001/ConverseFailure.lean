module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Continuous Donoho-Elad
   Spark Uncertainty Principle", arXiv:2509.00001, https://arxiv.org/abs/2509.00001. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2509_00001.ContinuousSpark
public import Papers.arxiv_2509_00001.Witnesses

import Mathlib.Algebra.Order.Floor.Extended

/-!
# Converse-Failure Witnesses for Continuous Donoho--Elad (i)

Concrete counterexamples addressing the open question at the end of Section 2 (`line 260` of
`CONTINUOUS_SPARK.tex`) regarding when the converse of the
Continuous Donoho--Elad Spark Sparsity Theorem (part i, Theorem 2.3(i)) holds:

* `Papers.arxiv_2509_00001.exists_count_converse_failure`: discrete counting measure on `Fin 1`
  at non-integral radius `r = 1 / 2`, where `continuousSpark Measure.count A = 1 = 2 * r`, yet
  uniqueness at support bound `r` still holds.
* `Papers.arxiv_2509_00001.exists_volume_converse_failure_subspace`: 2-dimensional piecewise
  constant subspace `span {1_{[-1, 0)}, 1_{[0, 2)}}` of `measurableFunctions ℝ ℝ` on `(ℝ, volume)`
  at `r = 1`, where `continuousSpark volume A = 2 = 2 * r`, yet uniqueness at support bound `r`
  holds because the kernel generator `1_{[0, 2)}` cannot be split into two elements of support
  measure `≤ 1` inside `W`.
* `Papers.arxiv_2509_00001.exists_volume_converse_failure_top`: full space
  `W = ⊤` (`measurableFunctions ℝ ℝ`) over `(ℝ, volume)` at `r = 1` via an unattained-infimum
  quotient map with `continuousSpark volume A = 2 = 2 * r` where every nonzero kernel element
  has support measure strictly greater than `2`.

## Main declarations

* `Papers.arxiv_2509_00001.exists_count_converse_failure`
* `Papers.arxiv_2509_00001.exists_volume_converse_failure_subspace`
* `Papers.arxiv_2509_00001.exists_volume_converse_failure_top`

## Source correspondence

Corresponds to the open converse question at the end of Section 2 (`CONTINUOUS_SPARK.tex`,
line 260).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2509_00001

/-! ### Converse-Failure Witnesses for Continuous Donoho--Elad (i) -/

section ConverseFailure

/-- On `(Fin 1, Measure.count)`, the converse of the Continuous Donoho--Elad Spark Sparsity Theorem
(part i) fails for non-integral `r = 1 / 2`: `continuousSpark Measure.count (0 : W →ₗ[ℝ] Unit) = 1`,
so `¬ (2 * r < Spark)`, yet uniqueness at support bound `r = 1 / 2` still holds. -/
theorem exists_count_converse_failure :
    let _ : MeasurableSpace (Fin 1) := ⊤
    let W : Submodule ℝ ↥(measurableFunctions (Fin 1) ℝ) := ⊤
    let A : W →ₗ[ℝ] Unit := 0
    let r : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    ¬ (2 * (r : ℝ≥0∞) < continuousSpark (Measure.count : Measure (Fin 1)) A) ∧
      ∀ v : Unit, ∀ g h : W,
        A g = v → Measure.count (Function.support ((g : ↥(measurableFunctions (Fin 1) ℝ)) :
          Fin 1 → ℝ)) ≤ r →
        A h = v → Measure.count (Function.support ((h : ↥(measurableFunctions (Fin 1) ℝ)) :
          Fin 1 → ℝ)) ≤ r →
        g = h := by
  let _ : MeasurableSpace (Fin 1) := ⊤
  let W : Submodule ℝ ↥(measurableFunctions (Fin 1) ℝ) := ⊤
  let A : W →ₗ[ℝ] Unit := 0
  let r : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hcnt (s : Set (Fin 1)) : (Measure.count : Measure (Fin 1)) s = (s.encard : ℝ≥0∞) :=
    Measure.count_apply MeasurableSpace.measurableSet_top
  have hspark_ge : (1 : ℝ≥0∞) ≤ continuousSpark (Measure.count : Measure (Fin 1)) A := by
    rw [le_continuousSpark_iff]
    intro f hf _
    have hne : ∃ i : Fin 1, ((f : ↥(measurableFunctions (Fin 1) ℝ)) : Fin 1 → ℝ) i ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hf (Subtype.ext (Subtype.ext (funext h0)))
    obtain ⟨i, hi⟩ := hne
    rw [hcnt]
    have h1 : (1 : ℕ∞) ≤ (Function.support ((f : ↥(measurableFunctions (Fin 1) ℝ)) :
        Fin 1 → ℝ)).encard := by
      rw [← Set.encard_singleton i]
      exact Set.encard_le_encard (fun x hx ↦ by
        rw [Set.mem_singleton_iff] at hx
        simpa [hx] using hi)
    exact_mod_cast h1
  have hspark_le : continuousSpark (Measure.count : Measure (Fin 1)) A ≤ 1 := by
    let f₁ : W := ⟨⟨fun _ ↦ 1, by rw [mem_measurableFunctions_iff]; exact fun _ _ ↦ trivial⟩,
      trivial⟩
    have hf₁ : f₁ ≠ 0 := fun h0 ↦ by
      have hv := congrArg (fun u : W ↦ ((u : ↥(measurableFunctions (Fin 1) ℝ)) : Fin 1 → ℝ) 0) h0
      exact one_ne_zero hv
    have hle := continuousSpark_le_of_apply_eq_zero (μ := Measure.count) (A := A) hf₁ rfl
    have hsupp : Function.support ((f₁ : ↥(measurableFunctions (Fin 1) ℝ)) : Fin 1 → ℝ) =
        Set.univ := by
      ext i; simp [f₁]
    rw [hcnt, hsupp, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hle
    exact_mod_cast hle
  have hspark : continuousSpark (Measure.count : Measure (Fin 1)) A = 1 :=
    le_antisymm hspark_le hspark_ge
  have hr2 : (2 : ℝ≥0∞) * (r : ℝ≥0∞) = 1 := by
    have hnn : ((2 : ℝ≥0) * r : ℝ≥0) = 1 :=
      NNReal.coe_inj.mp (by
        rw [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one, show (r : ℝ) = 1 / 2 from rfl]
        norm_num)
    exact_mod_cast congrArg (fun x : ℝ≥0 ↦ (x : ℝ≥0∞)) hnn
  refine ⟨?_, ?_⟩
  · rw [hspark, hr2]
    exact lt_irrefl 1
  · intro _ g h _ hg _ hh
    have hzero (u : W)
        (hu : Measure.count (Function.support ((u : ↥(measurableFunctions (Fin 1) ℝ)) :
          Fin 1 → ℝ)) ≤ r) : u = 0 := by
      by_contra hne
      have hge := (le_continuousSpark_iff.mp hspark_ge) u hne rfl
      have hle1 : (1 : ℝ≥0∞) ≤ (r : ℝ≥0∞) := hge.trans hu
      have hle_nn : (1 : ℝ) ≤ (1 / 2 : ℝ) := by
        exact_mod_cast hle1
      norm_num at hle_nn
    rw [hzero g hg, hzero h hh]

/-- On `(ℝ, volume)`, the converse of the Continuous Donoho--Elad Spark Sparsity Theorem (part i)
fails on the 2-dimensional piecewise-constant subspace `span {1_{[-1, 0)}, 1_{[0, 2)}}`:
`continuousSpark = 2 = 2 * 1`, yet uniqueness at support bound `r = 1` holds because the kernel
generator `1_{[0, 2)}` cannot be split into two elements of support measure `≤ 1` inside `W`. -/
theorem exists_volume_converse_failure_subspace :
    ∃ (W : Submodule ℝ ↥(measurableFunctions ℝ ℝ)) (A : W →ₗ[ℝ] ℝ) (r : ℝ≥0),
      ¬ (2 * (r : ℝ≥0∞) < continuousSpark (volume : Measure ℝ) A) ∧
      ∀ v : ℝ, ∀ g h : W,
        A g = v →
          volume (Function.support ((g : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ)) ≤ r →
        A h = v →
          volume (Function.support ((h : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ)) ≤ r →
        g = h := by
  let W : Submodule ℝ ↥(measurableFunctions ℝ ℝ) :=
    Submodule.span ℝ {intervalIndicatorMeas ℝ (-1) 0, intervalIndicatorMeas ℝ 0 2}
  let A : W →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ((f : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ) (-1 / 2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hexp (f : ↥(measurableFunctions ℝ ℝ)) (hf : f ∈ W) (x : ℝ) :
      (f : ℝ → ℝ) x =
        Set.indicator (Ico (-1 : ℝ) 0) (fun _ ↦ (f : ℝ → ℝ) (-1 / 2)) x +
        Set.indicator (Ico (0 : ℝ) 2) (fun _ ↦ (f : ℝ → ℝ) 1) x := by
    revert x
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro g (rfl | rfl) x <;>
        simp only [intervalIndicatorMeas_apply, Set.indicator_apply, Set.mem_Ico] <;>
        norm_num
    · intro x; simp
    · intro a b _ _ ha hb x
      simp only [Submodule.coe_add, Pi.add_apply, ha x, hb x, Set.indicator_apply]
      split_ifs <;> ring
    · intro c a _ ha x
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, ha x, Set.indicator_apply]
      split_ifs <;> ring
  have hvol (f : W) :
      volume (Function.support ((f : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ)) =
        (if ((f : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ) (-1 / 2) = 0 then (0 : ℝ≥0∞) else 1) +
        (if ((f : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ) 1 = 0 then (0 : ℝ≥0∞) else 2) := by
    have hdisj : Disjoint (Ico (-1 : ℝ) 0) (Ico (0 : ℝ) 2) := Set.Ico_disjoint_Ico_same
    have hsupp :
        Function.support ((f : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ) =
          (if ((f : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ) (-1 / 2) = 0 then ∅
            else Ico (-1 : ℝ) 0) ∪
          (if ((f : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ) 1 = 0 then ∅
            else Ico (0 : ℝ) 2) := by
      ext x
      rw [Function.mem_support, hexp f.1 f.2 x]
      by_cases hx0 : x ∈ Ico (-1 : ℝ) 0 <;> by_cases hx1 : x ∈ Ico (0 : ℝ) 2
      · exact absurd hx1 (Set.disjoint_left.mp hdisj hx0)
      · simp only [hx0, hx1, Set.indicator_of_mem, not_false_eq_true, Set.indicator_of_notMem,
          add_zero, Set.mem_union]
        split_ifs <;> simp_all
      · simp only [hx0, hx1, Set.indicator_of_mem, not_false_eq_true, Set.indicator_of_notMem,
          zero_add, Set.mem_union]
        split_ifs <;> simp_all
      · simp only [hx0, hx1, not_false_eq_true, Set.indicator_of_notMem, add_zero, ne_eq,
          not_true_eq_false, Set.mem_union, false_iff, not_or]
        refine ⟨?_, ?_⟩ <;> split_ifs <;> simp [hx0, hx1]
    have hdisj' :
        Disjoint
          (if ((f : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ) (-1 / 2) = 0 then ∅
            else Ico (-1 : ℝ) 0)
          (if ((f : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ) 1 = 0 then ∅
            else Ico (0 : ℝ) 2) := by
      split_ifs <;> simp [hdisj]
    rw [hsupp, measure_union hdisj' (by split_ifs <;> measurability)]
    simp only [apply_ite (volume : Set ℝ → ℝ≥0∞), measure_empty, Real.volume_Ico]
    norm_num
  have hspark_ge : (2 : ℝ≥0∞) ≤ continuousSpark (volume : Measure ℝ) A := by
    rw [le_continuousSpark_iff]
    intro f hf hAf
    have h1 : ((f : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ) 1 ≠ 0 := fun h0 ↦ hf (Subtype.ext (by
      ext x
      rw [hexp f.1 f.2 x, show ((f : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ) (-1 / 2) = 0 from hAf,
        h0]
      simp))
    have h0' : ((f : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ) (-1 / 2) = 0 := hAf
    simp [hvol f, h0', h1]
  refine ⟨W, A, (1 : ℝ≥0), ?_, ?_⟩
  · intro hlt
    have hle : continuousSpark (volume : Measure ℝ) A ≤ 2 := by
      let k : W := ⟨intervalIndicatorMeas ℝ 0 2, Submodule.subset_span (by simp)⟩
      have hk_ne : k ≠ 0 := fun h0 ↦ by
        have hpt := congrArg
          (fun u : W ↦ ((u : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ) 1) h0
        norm_num [k, intervalIndicatorMeas_apply] at hpt
      have hker : A k = 0 := by norm_num [A, k, intervalIndicatorMeas_apply]
      have hle_k := continuousSpark_le_of_apply_eq_zero (μ := volume) hk_ne hker
      rw [hvol k] at hle_k
      norm_num [k, intervalIndicatorMeas_apply] at hle_k
      exact hle_k
    exact not_lt_of_ge (hle.trans (by norm_num : (2 : ℝ≥0∞) ≤ 2 * ((1 : ℝ≥0) : ℝ≥0∞))) hlt
  · intro v g h hgv hg hhv hh
    have hc1 (u : W)
        (hu : volume (Function.support ((u : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ)) ≤
          ((1 : ℝ≥0) : ℝ≥0∞)) :
        ((u : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ) 1 = 0 := by
      by_contra h1
      rw [hvol u] at hu
      simp only [h1, ↓reduceIte] at hu
      have h2 : (2 : ℝ≥0∞) ≤
          (if ((u : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ) (-1 / 2) = 0 then (0 : ℝ≥0∞) else 1) +
            2 := le_add_self
      have hbad : (2 : ℝ≥0∞) ≤ 1 := h2.trans (hu.trans (by norm_num))
      exact absurd hbad (by norm_num)
    refine Subtype.ext (Subtype.ext (funext fun x ↦ ?_))
    rw [hexp g.1 g.2 x, hexp h.1 h.2 x, hc1 g hg, hc1 h hh]
    have hmid :
        ((g : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ) (-1 / 2) =
          ((h : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ) (-1 / 2) :=
      hgv.trans hhv.symm
    rw [hmid]

private def unattainedInterval (n : ℕ) : Set ℝ :=
  Ico (3 * (n : ℝ)) (3 * (n : ℝ) + 2 + 1 / ((n : ℝ) + 2))

private lemma unattainedInterval_disjoint {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (unattainedInterval m) (unattainedInterval n) := by
  wlog hlt : m < n with H
  · exact (H (Ne.symm hmn) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hmn))).symm
  refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
  have h1 : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ m by positivity]) (by positivity)
  have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
  linarith [hx1.2, hx2.1]

private lemma mem_unattainedInterval_self (n : ℕ) :
    3 * (n : ℝ) + 1 ∈ unattainedInterval n := by
  refine ⟨by linarith, ?_⟩
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  linarith

private lemma coe_intervalIndicatorMeas_unattained (n : ℕ) :
    (intervalIndicatorMeas ℝ (3 * (n : ℝ)) (3 * (n : ℝ) + 2 + 1 / ((n : ℝ) + 2)) : ℝ → ℝ) =
      Set.indicator (unattainedInterval n) (fun _ ↦ (1 : ℝ)) := rfl

/-- Even on the full space `W = ⊤` (`measurableFunctions ℝ ℝ`) over `(ℝ, volume)`, the converse
of the Continuous Donoho--Elad Spark Sparsity Theorem (part i) fails when `continuousSpark` is an
unattained infimum: here `continuousSpark volume A = 2 = 2 * 1`, yet every nonzero kernel vector
has support measure `> 2`, so uniqueness at support bound `r = 1` still holds. -/
theorem exists_volume_converse_failure_top :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V)
      (A : ↥(⊤ : Submodule ℝ ↥(measurableFunctions ℝ ℝ)) →ₗ[ℝ] V) (r : ℝ≥0),
      ¬ (2 * (r : ℝ≥0∞) < continuousSpark (volume : Measure ℝ) A) ∧
      ∀ v : V, ∀ g h : ↥(⊤ : Submodule ℝ ↥(measurableFunctions ℝ ℝ)),
        A g = v →
          volume (Function.support ((g : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ)) ≤ r →
        A h = v →
          volume (Function.support ((h : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ)) ≤ r →
        g = h := by
  let e : ℕ → ↥(measurableFunctions ℝ ℝ) := fun n ↦
    intervalIndicatorMeas ℝ (3 * (n : ℝ)) (3 * (n : ℝ) + 2 + 1 / ((n : ℝ) + 2))
  let K : Submodule ℝ ↥(measurableFunctions ℝ ℝ) := Submodule.span ℝ (Set.range e)
  let W : Submodule ℝ ↥(measurableFunctions ℝ ℝ) := ⊤
  let A : W →ₗ[ℝ] (↥(measurableFunctions ℝ ℝ) ⧸ K) := K.mkQ.comp W.subtype
  have hK_char (u : ↥(measurableFunctions ℝ ℝ)) (hu : u ∈ K) :
      (∀ n : ℕ, ∀ x ∈ unattainedInterval n, (u : ℝ → ℝ) x = (u : ℝ → ℝ) (3 * (n : ℝ) + 1)) ∧
      (∀ x : ℝ, (∀ n : ℕ, x ∉ unattainedInterval n) → (u : ℝ → ℝ) x = 0) := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro g ⟨n, rfl⟩
      refine ⟨fun m x hx ↦ ?_, fun x hx ↦ ?_⟩
      · by_cases hmn : m = n
        · subst hmn
          simp only [e, coe_intervalIndicatorMeas_unattained]
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem (mem_unattainedInterval_self m)]
        · have hx' : x ∉ unattainedInterval n :=
            Set.disjoint_left.mp (unattainedInterval_disjoint hmn) hx
          have hm' : 3 * (m : ℝ) + 1 ∉ unattainedInterval n :=
            Set.disjoint_left.mp (unattainedInterval_disjoint hmn) (mem_unattainedInterval_self m)
          simp only [e, coe_intervalIndicatorMeas_unattained]
          rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hm']
      · simp only [e, coe_intervalIndicatorMeas_unattained]
        exact Set.indicator_of_notMem (hx n) _
    · exact ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    · intro a b _ _ ha hb
      exact ⟨fun n x hx ↦ by simp [ha.1 n x hx, hb.1 n x hx],
        fun x hx ↦ by simp [ha.2 x hx, hb.2 x hx]⟩
    · intro c a _ ha
      exact ⟨fun n x hx ↦ by simp [ha.1 n x hx], fun x hx ↦ by simp [ha.2 x hx]⟩
  have hker_gt (f : W) (hf : f ≠ 0) (hAf : A f = 0) :
      (2 : ℝ≥0∞) < volume (Function.support ((f : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ)) := by
    have hfK : (f : ↥(measurableFunctions ℝ ℝ)) ∈ K :=
      (Submodule.Quotient.mk_eq_zero K).mp hAf
    have hfx : ∃ x : ℝ, ((f : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ) x ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hf (Subtype.ext (Subtype.ext (funext h0)))
    obtain ⟨x, hx⟩ := hfx
    have hex_n : ∃ n : ℕ, x ∈ unattainedInterval n := by
      by_contra hnot
      push Not at hnot
      exact hx ((hK_char (f : ↥(measurableFunctions ℝ ℝ)) hfK).2 x hnot)
    obtain ⟨n, hn⟩ := hex_n
    have hsub : unattainedInterval n ⊆
        Function.support ((f : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ) := fun y hy ↦ by
      rw [Function.mem_support,
        (hK_char (f : ↥(measurableFunctions ℝ ℝ)) hfK).1 n y hy,
        ← (hK_char (f : ↥(measurableFunctions ℝ ℝ)) hfK).1 n x hn]
      exact hx
    have hlen : (2 : ℝ≥0∞) < volume (unattainedInterval n) := by
      rw [unattainedInterval, Real.volume_Ico]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hlt_real : (2 : ℝ) < (3 * (n : ℝ) + 2 + 1 / ((n : ℝ) + 2)) - 3 * (n : ℝ) := by
        linarith
      rw [← ENNReal.ofReal_ofNat]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt_real
    exact hlen.trans_le (measure_mono hsub)
  have hspark_ge : (2 : ℝ≥0∞) ≤ continuousSpark (volume : Measure ℝ) A :=
    le_continuousSpark_iff.mpr fun f hf hAf ↦ (hker_gt f hf hAf).le
  have hspark_le : continuousSpark (volume : Measure ℝ) A ≤ 2 := by
    by_contra hlt
    have hbtwn := ENNReal.lt_iff_exists_real_btwn.mp (lt_of_not_ge hlt)
    rcases hbtwn with ⟨x, hx0, h2x, hxspark⟩
    have hxpos : 0 < x := lt_of_le_of_ne hx0 fun h0 ↦ by simp [← h0] at h2x
    have hx2 : (2 : ℝ) < x := by
      rw [← ENNReal.ofReal_ofNat] at h2x
      exact (ENNReal.ofReal_lt_ofReal_iff hxpos).mp h2x
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx2)
    let kn : W := ⟨e n, trivial⟩
    have hkn_ne : kn ≠ 0 := fun h0 ↦ by
      have hpt := congrArg (fun u : W ↦ ((u : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ)
        (3 * (n : ℝ) + 1)) h0
      change (e n : ℝ → ℝ) (3 * (n : ℝ) + 1) = (0 : ℝ) at hpt
      rw [coe_intervalIndicatorMeas_unattained,
        Set.indicator_of_mem (mem_unattainedInterval_self n)] at hpt
      exact one_ne_zero hpt
    have hkn_ker : A kn = 0 :=
      (Submodule.Quotient.mk_eq_zero K).mpr (Submodule.subset_span ⟨n, rfl⟩)
    have hle_kn := continuousSpark_le_of_apply_eq_zero (μ := volume) hkn_ne hkn_ker
    have hsupp_kn :
        Function.support ((kn : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ) = unattainedInterval n := by
      change Function.support (e n : ℝ → ℝ) = unattainedInterval n
      rw [coe_intervalIndicatorMeas_unattained]
      ext y
      simp [Function.mem_support]
    rw [hsupp_kn, unattainedInterval, Real.volume_Ico] at hle_kn
    have hlt_real : (3 * (n : ℝ) + 2 + 1 / ((n : ℝ) + 2)) - 3 * (n : ℝ) < x := by
      have hmono : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := by
        gcongr
        linarith
      linarith
    have hlt_enn :
        ENNReal.ofReal ((3 * (n : ℝ) + 2 + 1 / ((n : ℝ) + 2)) - 3 * (n : ℝ)) <
          ENNReal.ofReal x :=
      (ENNReal.ofReal_lt_ofReal_iff hxpos).mpr hlt_real
    exact not_lt_of_ge hle_kn (hlt_enn.trans hxspark)
  refine ⟨↥(measurableFunctions ℝ ℝ) ⧸ K, inferInstance, inferInstance, A, (1 : ℝ≥0), ?_, ?_⟩
  · have heq : continuousSpark (volume : Measure ℝ) A = 2 := le_antisymm hspark_le hspark_ge
    rw [heq]
    norm_num
  · intro v g h hgv hg hhv hh
    by_contra hne
    have hker : A (g - h) = 0 := by rw [map_sub, hgv, hhv, sub_self]
    have hgt := hker_gt (g - h) (sub_ne_zero.mpr hne) hker
    have hsub :
        Function.support (((g - h : W) : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ) ⊆
          Function.support ((g : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ) ∪
            Function.support ((h : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ) :=
      Function.support_sub ((g : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ)
        ((h : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ)
    have hle : volume (Function.support (((g - h : W) : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ)) ≤
        (2 : ℝ≥0∞) := by
      calc volume (Function.support (((g - h : W) : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ))
          ≤ volume (Function.support ((g : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ) ∪
              Function.support ((h : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ)) :=
            measure_mono hsub
        _ ≤ volume (Function.support ((g : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ)) +
              volume (Function.support ((h : ↥(measurableFunctions ℝ ℝ)) : ℝ → ℝ)) :=
            measure_union_le _ _
        _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) + ((1 : ℝ≥0) : ℝ≥0∞) := add_le_add hg hh
        _ = 2 := by norm_num
    exact not_lt_of_ge hle hgt

end ConverseFailure

end Papers.arxiv_2509_00001
