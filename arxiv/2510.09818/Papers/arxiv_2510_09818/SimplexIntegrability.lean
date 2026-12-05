module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Yin Lee, Samy Tindel, "On the Fourier
   dimension of fractional Brownian graphs", arXiv:2510.09818, https://arxiv.org/abs/2510.09818v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09818.Defs
public import Papers.arxiv_2510_09818.SimplexDerivs
public import Papers.arxiv_2510_09818.SimplexFaaDiBruno

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2510_09818.SimplexIndices
import Papers.arxiv_2510_09818.VarianceDerivatives

/-!
# Integrability and Order-Embedding Reduction on Simplices

This module establishes the simplex integrability bounds and order-embedding integration
inequality needed for Lee and Tindel's inductive integration-by-parts argument (`lem:I[eps,G]`)
and Faà di Bruno reduction (`pr:I[sigma,G]`) in `arXiv:2510.09818v1`:

- `prefixNonZeroDiffList_props`: separation and strict index bounds for prefix differentiation
  indices `prefixNonZeroDiffList m hm τ hε`.
- `integrableOn_simplexDelta_blockDeriv_prod`: integrability over `simplexDelta I T` of the
  Faà di Bruno partition-product terms for all `0 < H < 1` and `0 < T`.
- `setIntegral_comp_orderEmb_le`: integration bound for pulling back a nonnegative integrable
  function along an order embedding `Fin I ↪o Fin N`, yielding a `T ^ (N - I)` factor.
- `integrableOn_simplexDelta_prefixFun`: integrability over the partial simplex of every
  intermediate prefix integrand `prefixFun T m hm τ (fbmGaussianExp H ε) (extendVar α u)`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2510_09818

section IntegrabilityAndReduction

private def cumSum {I : ℕ} (v : Fin I → ℝ) (i : Fin I) : ℝ := ∑ j ∈ Finset.Iic i, v j

private def diffCoord {I : ℕ} (s : Fin I → ℝ) (i : Fin I) : ℝ := s i - prevCoord s i

private lemma diffCoord_cumSum {I : ℕ} (v : Fin I → ℝ) : diffCoord (cumSum v) = v := by
  funext i; dsimp only [diffCoord]; by_cases hi : i.1 = 0
  · rw [prevCoord_zero (cumSum v) hi, sub_zero]; dsimp only [cumSum]
    rw [show Finset.Iic i = {i} by
      ext j; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega,
      Finset.sum_singleton]
  · have hi0 : 0 < i.1 := Nat.pos_of_ne_zero hi
    rw [prevCoord_of_pos (cumSum v) hi0]; dsimp only [cumSum]
    let iPrev : Fin I := ⟨i.1 - 1, by omega⟩
    have hIic : Finset.Iic i = insert i (Finset.Iic iPrev) := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, iPrev]; omega
    rw [hIic, Finset.sum_insert (by simp only [Finset.mem_Iic, Fin.le_def, iPrev]; omega)]; ring

private lemma cumSum_diffCoord {I : ℕ} (s : Fin I → ℝ) : cumSum (diffCoord s) = s := by
  funext i; cases I with | zero => exact Fin.elim0 i | succ n =>
    induction i using Fin.induction with
    | zero =>
      dsimp [cumSum, diffCoord]
      rw [show Finset.Iic (0 : Fin (n + 1)) = {0} by
        ext j; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff,
          Fin.val_zero]; omega,
        Finset.sum_singleton, prevCoord_zero _ rfl, sub_zero]
    | succ j ih =>
      dsimp [cumSum] at ih ⊢
      have hIic : Finset.Iic j.succ = insert j.succ (Finset.Iic j.castSucc) := by
        ext r; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff,
          Fin.val_castSucc, Fin.val_succ]; omega
      rw [hIic, Finset.sum_insert (by simp [Finset.mem_Iic, Fin.le_def]), ih]
      dsimp [diffCoord]; rw [prevCoord_of_pos _ (by simp : 0 < j.succ.1)]
      exact sub_add_cancel _ _

private def cumSumEquiv (I : ℕ) : (Fin I → ℝ) ≃ᵐ (Fin I → ℝ) where
  toFun := cumSum
  invFun := diffCoord
  left_inv := diffCoord_cumSum
  right_inv := cumSum_diffCoord
  measurable_toFun := (continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
    continuous_apply j).measurable
  measurable_invFun := (continuous_pi fun i ↦ by
    change Continuous (fun s : Fin I → ℝ ↦ diffCoord s i)
    by_cases hi : 0 < i.1
    · have hfn : (fun s : Fin I → ℝ ↦ diffCoord s i) =
          fun s ↦ s i - s ⟨i.1 - 1, by omega⟩ :=
        funext fun s ↦ by rw [diffCoord, prevCoord_of_pos s hi]
      rw [hfn]; exact (continuous_apply i).sub (continuous_apply _)
    · have hfn : (fun s : Fin I → ℝ ↦ diffCoord s i) = fun s ↦ s i :=
        funext fun s ↦ by rw [diffCoord, prevCoord_zero s (Nat.eq_zero_of_not_pos hi), sub_zero]
      rw [hfn]; exact continuous_apply i).measurable

private lemma measurePreserving_cumSum (I : ℕ) :
    MeasurePreserving (cumSumEquiv I) volume volume := by
  induction I with
  | zero =>
    have hid : (cumSumEquiv 0 : (Fin 0 → ℝ) → Fin 0 → ℝ) = id :=
      funext fun v ↦ funext fun i ↦ Fin.elim0 i
    simpa [hid] using MeasurePreserving.id (volume : Measure (Fin 0 → ℝ))
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
    have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
    let g : (Fin n → ℝ) → ℝ → ℝ := fun w x ↦ (∑ j : Fin n, w j) + x
    have hskew : MeasurePreserving
        (fun p : (Fin n → ℝ) × ℝ ↦ (cumSum p.1, g p.1 p.2)) volume volume :=
      ih.skew_product ((continuous_finsetSum _ fun j _ ↦
        (continuous_apply j).comp continuous_fst).add continuous_snd).measurable
        (Filter.Eventually.of_forall fun a ↦ MeasureTheory.map_add_left_eq_self volume _)
    have hcomp := he.symm.comp (Measure.measurePreserving_swap.comp
      (hskew.comp (Measure.measurePreserving_swap.comp he)))
    refine hcomp.congr (cumSumEquiv (n + 1)).measurable (Filter.Eventually.of_forall fun v ↦ ?_)
    ext i
    change e.symm (g (e v).2 (e v).1, cumSum (e v).2) i = cumSum v i
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.insertNth_apply_same]; dsimp [g, cumSum, e]
      rw [MeasurableEquiv.piFinSuccAbove_apply]; simp only [Fin.insertNthEquiv_symm_apply]
      rw [show Finset.Iic (Fin.last n) = Finset.univ by
        ext j; simp [Fin.le_def, Fin.is_le], Fin.sum_univ_castSucc]
      simp [Fin.init]
    | cast j =>
      conv_lhs => rw [← congrFun Fin.succAbove_last j, Fin.insertNth_apply_succAbove]
      dsimp [cumSum, e]; rw [MeasurableEquiv.piFinSuccAbove_apply]
      simp only [Fin.insertNthEquiv_symm_apply]
      exact Finset.sum_bij (fun r _ ↦ r.castSucc)
        (fun r hr ↦ Finset.mem_Iic.mpr (Fin.le_def.mpr (by
          simpa only [Finset.mem_Iic, Fin.le_def, Fin.val_castSucc] using hr)))
        (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
        (fun r hr ↦ by
          simp only [Finset.mem_Iic, Fin.le_def, Fin.val_castSucc] at hr
          exact ⟨⟨r.1, by omega⟩, Finset.mem_Iic.mpr (Fin.le_def.mpr hr), rfl⟩)
        (fun _ _ ↦ congrArg v (congrFun Fin.succAbove_last _))

private lemma diffCoord_mem_Ioo {I : ℕ} {T : ℝ} {s : Fin I → ℝ} (hs : s ∈ simplexDelta I T)
    (i : Fin I) : 0 < diffCoord s i ∧ diffCoord s i < T := by
  rw [mem_simplexDelta_iff] at hs
  dsimp [diffCoord]; by_cases hi : 0 < i.1
  · rw [prevCoord_of_pos _ hi]
    exact ⟨sub_pos.mpr (hs.2.2 (Fin.mk_lt_mk.mpr (by omega))),
      sub_lt_iff_lt_add.mpr (lt_trans (hs.2.1 i) (lt_add_of_pos_right T (hs.1 _)))⟩
  · rw [prevCoord_zero _ (Nat.eq_zero_of_not_pos hi), sub_zero]
    exact ⟨hs.1 i, hs.2.1 i⟩

private lemma cumSum_sub_eq {I : ℕ} {s : Fin I → ℝ} {j r : Fin I} (hjr : j < r) :
    s r - s j = ∑ k ∈ Finset.Ioc j r, diffCoord s k := by
  have hs := cumSum_diffCoord s
  have heq : s r - s j = cumSum (diffCoord s) r - cumSum (diffCoord s) j := by rw [hs]
  rw [heq]; dsimp only [cumSum]
  have hdisj : Disjoint (Finset.Iic j) (Finset.Ioc j r) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦
      (Finset.mem_Ioc.mp h2).1.not_ge (Finset.mem_Iic.mp h1)
  have huni : Finset.Iic r = Finset.Iic j ∪ Finset.Ioc j r := by
    ext x; simp only [Finset.mem_Iic, Finset.mem_union, Finset.mem_Ioc]
    refine ⟨fun h ↦ ?_, fun h ↦ h.elim (·.trans hjr.le) And.right⟩
    rcases le_or_gt x j with hx | hx
    · exact Or.inl hx
    · exact Or.inr ⟨hx, h⟩
  rw [huni, Finset.sum_union hdisj, add_sub_cancel_left]

private lemma diffCoord_le_self {I : ℕ} {T : ℝ} {s : Fin I → ℝ} (hs : s ∈ simplexDelta I T)
    (i : Fin I) : diffCoord s i ≤ s i := by
  have hpos : ∀ k, 0 < diffCoord s k := fun k ↦ (diffCoord_mem_Ioo hs k).1
  conv_rhs => rw [← cumSum_diffCoord s]
  exact Finset.single_le_sum (fun k _ ↦ (hpos k).le) (Finset.mem_Iic.mpr le_rfl)

private lemma diffCoord_le_sub {I : ℕ} {T : ℝ} {s : Fin I → ℝ} (hs : s ∈ simplexDelta I T)
    {j r : Fin I} (hjr : j < r) : diffCoord s r ≤ s r - s j := by
  rw [cumSum_sub_eq hjr]
  exact Finset.single_le_sum (fun k _ ↦ (diffCoord_mem_Ioo hs k).1.le)
    (Finset.mem_Ioc.mpr ⟨hjr, le_rfl⟩)

private lemma diffCoord_next_le_sub {I : ℕ} {T : ℝ} {s : Fin I → ℝ} (hs : s ∈ simplexDelta I T)
    {p r : Fin I} (hpr : p < r) (hp : p.1 + 1 < I) :
    diffCoord s ⟨p.1 + 1, hp⟩ ≤ s r - s p := by
  rw [cumSum_sub_eq hpr]
  exact Finset.single_le_sum (fun k _ ↦ (diffCoord_mem_Ioo hs k).1.le)
    (Finset.mem_Ioc.mpr ⟨Fin.mk_lt_mk.mpr (by omega), Fin.mk_le_mk.mpr (by
      have := Fin.lt_def.mp hpr; omega)⟩)

private lemma diffCoord_add_le_sub {I : ℕ} {T : ℝ} {s : Fin I → ℝ} (hs : s ∈ simplexDelta I T)
    {p r : Fin I} (hpr : p.1 + 1 < r.1) :
    diffCoord s ⟨p.1 + 1, by omega⟩ + diffCoord s r ≤ s r - s p := by
  rw [cumSum_sub_eq (Fin.mk_lt_mk.mpr (by omega) : p < r)]
  exact Finset.add_le_sum (fun k _ ↦ (diffCoord_mem_Ioo hs k).1.le)
    (Finset.mem_Ioc.mpr ⟨Fin.mk_lt_mk.mpr (by omega), Fin.mk_le_mk.mpr (by omega)⟩)
    (Finset.mem_Ioc.mpr ⟨Fin.mk_lt_mk.mpr (by omega), le_rfl⟩)
    (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega)

private noncomputable def phiBound (H T x : ℝ) : ℝ :=
  1 + T ^ (2 * H - 1) + x ^ (2 * H - 1) + x ^ (H - 1)

private lemma one_le_phiBound {H T x : ℝ} (hT : 0 ≤ T) (hx : 0 ≤ x) :
    1 ≤ phiBound H T x := by
  dsimp [phiBound]
  have h1 : 0 ≤ T ^ (2 * H - 1) := Real.rpow_nonneg hT _
  have h2 : 0 ≤ x ^ (2 * H - 1) := Real.rpow_nonneg hx _
  have h3 : 0 ≤ x ^ (H - 1) := Real.rpow_nonneg hx _
  linarith

private lemma integrableOn_phiBound {H T : ℝ} (hH : 0 < H) (hT : 0 < T) :
    IntegrableOn (phiBound H T) (Set.Ioo 0 T) volume := by
  have hc : IntegrableOn (fun _ : ℝ ↦ 1 + T ^ (2 * H - 1)) (Set.Ioo 0 T) volume :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have hr1 : IntegrableOn (fun x : ℝ ↦ x ^ (2 * H - 1)) (Set.Ioo 0 T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hr2 : IntegrableOn (fun x : ℝ ↦ x ^ (H - 1)) (Set.Ioo 0 T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have heq : phiBound H T = fun x ↦ (1 + T ^ (2 * H - 1)) + x ^ (2 * H - 1) + x ^ (H - 1) := rfl
  rw [heq]; exact (hc.add hr1).add hr2

private lemma integrableOn_diffCoord_phiBound_prod {I : ℕ} {H T : ℝ} (hH : 0 < H) (hT : 0 < T) :
    IntegrableOn (fun s : Fin I → ℝ ↦ ∏ i : Fin I, phiBound H T (diffCoord s i))
      (simplexDelta I T) volume := by
  have hpi : Integrable (fun v : Fin I → ℝ ↦ ∏ i : Fin I, phiBound H T (v i))
      (Measure.pi fun _ : Fin I ↦ volume.restrict (Set.Ioo 0 T)) := by
    let : ∀ _ : Fin I, SigmaFinite (volume.restrict (Set.Ioo 0 T)) := fun _ ↦ inferInstance
    exact Integrable.fin_nat_prod fun _ ↦ integrableOn_phiBound hH hT
  have hpi' : IntegrableOn (fun v : Fin I → ℝ ↦ ∏ i : Fin I, phiBound H T (v i))
      (Set.univ.pi fun _ ↦ Set.Ioo 0 T) volume := by
    rw [IntegrableOn, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
    exact hpi
  have hpre : cumSumEquiv I ⁻¹' simplexDelta I T ⊆ Set.univ.pi fun _ ↦ Set.Ioo 0 T := by
    intro v hv i _; have := diffCoord_mem_Ioo hv i
    rwa [show diffCoord (cumSumEquiv I v) = v from diffCoord_cumSum v] at this
  have hmono : IntegrableOn (fun v : Fin I → ℝ ↦ ∏ i : Fin I, phiBound H T (v i))
      (cumSumEquiv I ⁻¹' simplexDelta I T) volume := hpi'.mono_set hpre
  have heq : (fun v : Fin I → ℝ ↦ ∏ i : Fin I, phiBound H T (v i)) =
      (fun s : Fin I → ℝ ↦ ∏ i : Fin I, phiBound H T (diffCoord s i)) ∘ cumSumEquiv I :=
    funext fun v ↦ congrArg (Finset.univ.prod) (funext fun i ↦ by
      change phiBound H T (v i) = phiBound H T (diffCoord (cumSum v) i)
      rw [diffCoord_cumSum])
  rw [heq] at hmono
  exact ((measurePreserving_cumSum I).integrableOn_comp_preimage
    (cumSumEquiv I).measurableEmbedding).mp hmono

private lemma rpow_2H_sub_1_le {H m x T : ℝ} (_hH1 : H < 1) (hm : 0 < m) (hmx : m ≤ x)
    (hxT : x ≤ T) : x ^ (2 * H - 1) ≤ T ^ (2 * H - 1) + m ^ (2 * H - 1) := by
  have hm0 : 0 ≤ m ^ (2 * H - 1) := Real.rpow_nonneg hm.le _
  have hT0 : 0 ≤ T ^ (2 * H - 1) := Real.rpow_nonneg (hm.le.trans (hmx.trans hxT)) _
  by_cases h : 0 ≤ 2 * H - 1
  · linarith [Real.rpow_le_rpow (hm.le.trans hmx) hxT h]
  · linarith [Real.rpow_le_rpow_of_nonpos hm hmx (le_of_not_ge h)]

private lemma rpow_2H_sub_2_le {H x y : ℝ} (hH1 : H < 1) (hx : 0 < x) (hy : 0 < y) :
    (x + y) ^ (2 * H - 2) ≤ x ^ (H - 1) * y ^ (H - 1) := by
  have hmul : x * y ≤ (x + y) ^ (2 : ℝ) := by
    rw [Real.rpow_two]; nlinarith
  have h1 : ((x + y) ^ (2 : ℝ)) ^ (H - 1) ≤ (x * y) ^ (H - 1) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hx hy) hmul (by linarith)
  rw [← Real.rpow_mul (by positivity), Real.mul_rpow hx.le hy.le] at h1
  simpa [show (2 : ℝ) * (H - 1) = 2 * H - 2 by ring] using h1

/-- Separation and strict-upper-index properties for prefix differentiation indices
`prefixNonZeroDiffList m hm τ hε`. -/
theorem prefixNonZeroDiffList_props {q m : ℕ} (hm : m ≤ q) (τ : SigmaChoice m)
    {ε : Fin (2 * q) → ℤ} (hε : ε ∈ rademacherSet (2 * q)) :
    let α := prefixSigns m hm τ ε
    let S := (prefixNonZeroDiffList m hm τ hε).toFinset
    (∀ p ∈ S, p.1 + 1 < (nonZeroPositions α).card) ∧
    (∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ < p₂ → p₁.1 + 1 < p₂.1) ∧
    (m < q → ∀ q₀ : Fin (nonZeroPositions α).card,
      (nonZeroEmb α q₀).1 = 2 * m → ∀ p ∈ S, p.1 + 1 < q₀.1) := by
  intro α S
  have hα : α = applySigmaSigns (extendSigmaChoice m hm τ) ε :=
    prefixSigns_eq_applySigmaSigns m hm τ ε
  have hcard : (nonZeroPositions α).card =
      (nonZeroPositions (applySigmaSigns (extendSigmaChoice m hm τ) ε)).card := by rw [hα]
  have hsub : ∀ p ∈ S, ∃ j : Fin m,
      (⟨j.1, by omega⟩ : Fin q) ∈ J3 (extendSigmaChoice m hm τ) ∧
      (nonZeroEmb α p).1 = 2 * j.1 := by
    intro p hp
    rw [List.mem_toFinset, mem_prefixNonZeroDiffList_iff hm τ hε] at hp
    obtain ⟨j, hτ, hpj⟩ := hp
    refine ⟨j, ?_, hpj⟩
    rw [mem_J3_iff, extendSigmaChoice_def]
    simp [j.2, hτ]
  have hcast : ∀ p ∈ S, ∃ p' ∈ sigmaDiffSet (extendSigmaChoice m hm τ) ε,
      p'.1 = p.1 := fun p hp ↦ by
    obtain ⟨j, hj, hpj⟩ := hsub p hp
    refine ⟨Fin.cast hcard p, mem_sigmaDiffSet_iff.mpr ⟨⟨j.1, by omega⟩, hj, ?_⟩, rfl⟩
    rw [← hpj]
    exact congrArg Fin.val (by
      have hfun : ∀ (β : Fin (2 * q) → Option ℤ) (h : α = β)
          (hc : (nonZeroPositions α).card = (nonZeroPositions β).card),
          nonZeroEmb β (Fin.cast hc p) = nonZeroEmb α p := by
        rintro β rfl hc; rfl
      exact hfun (applySigmaSigns (extendSigmaChoice m hm τ) ε) hα hcard)
  refine ⟨fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ h12 ↦ ?_, fun hmq q₀ hq₀ p hp ↦ ?_⟩
  · obtain ⟨j, hj, _⟩ := hsub p hp; obtain ⟨p', hp', hpp'⟩ := hcast p hp
    have hlt := (nonZeroPos_last_not_diff hε (by omega : 0 < q) ⟨⟨j.1, by omega⟩, hj⟩).2 p' hp'
    omega
  · obtain ⟨p₁', hp₁', h1⟩ := hcast p₁ hp₁; obtain ⟨p₂', hp₂', h2⟩ := hcast p₂ hp₂
    have hlt := nonZeroPos_diff_sep hε hp₁' hp₂' (Fin.lt_def.mpr (by omega))
    omega
  · let q₀' : Fin (nonZeroPositions (applySigmaSigns (extendSigmaChoice m hm τ) ε)).card :=
      Fin.cast hcard q₀
    have hq₀' : q₀' ∈ sigmaDiffSet (extendSigmaChoice m hm τ) ε :=
      mem_sigmaDiffSet_iff.mpr ⟨⟨m, hmq⟩,
        mem_J3_iff.mpr (by simp [extendSigmaChoice_def]), by
          rw [← hq₀]
          exact congrArg Fin.val (by
            have hfun : ∀ (β : Fin (2 * q) → Option ℤ) (h : α = β)
                (hc : (nonZeroPositions α).card = (nonZeroPositions β).card),
                nonZeroEmb β (Fin.cast hc q₀) = nonZeroEmb α q₀ := by
              rintro β rfl hc; rfl
            exact hfun (applySigmaSigns (extendSigmaChoice m hm τ) ε) hα hcard)⟩
    obtain ⟨p', hp', hp'_eq⟩ := hcast p hp
    obtain ⟨j, _, hpj⟩ := hsub p hp
    have hlt_emb : (nonZeroEmb α p).1 < (nonZeroEmb α q₀).1 := by
      rw [hpj, hq₀]; omega
    have hpq : p < q₀ := by
      rw [← (nonZeroEmb α).lt_iff_lt]; exact Fin.lt_def.mpr hlt_emb
    have hq₀_val : q₀'.1 = q₀.1 := rfl
    have hlt := nonZeroPos_diff_sep hε hp' hq₀' (Fin.lt_def.mpr (by omega))
    omega

private lemma blockDeriv_singleton_le_phiBound {I : ℕ} {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hT : 0 < T) (a : Fin I → ℝ) {s : Fin I → ℝ} (hs : s ∈ simplexDelta I T)
    {p : Fin I} (hp : p.1 + 1 < I) :
    |blockDeriv (fbmVarKernel H a) {p} s| ≤
      2 * H * (maxAbsCoeff a) ^ 2 * (3 * I) *
        (phiBound H T (diffCoord s p) * phiBound H T (diffCoord s ⟨p.1 + 1, hp⟩)) := by
  let M := maxAbsCoeff a; let v := diffCoord s; let p1 : Fin I := ⟨p.1 + 1, hp⟩
  have hM : 0 ≤ M := maxAbsCoeff_nonneg a
  have hvp : 0 < v p := (diffCoord_mem_Ioo hs p).1
  have hvp1 : 0 < v p1 := (diffCoord_mem_Ioo hs p1).1
  have hphi_p : 1 ≤ phiBound H T (v p) := one_le_phiBound hT.le hvp.le
  have hphi_p1 : 1 ≤ phiBound H T (v p1) := one_le_phiBound hT.le hvp1.le
  have hbp : T ^ (2 * H - 1) + (v p) ^ (2 * H - 1) ≤
      phiBound H T (v p) * phiBound H T (v p1) :=
    le_trans (by dsimp [phiBound]; linarith [Real.rpow_nonneg hvp.le (H - 1)])
      (le_mul_of_one_le_right (by positivity) hphi_p1)
  have hbp1 : T ^ (2 * H - 1) + (v p1) ^ (2 * H - 1) ≤
      phiBound H T (v p) * phiBound H T (v p1) :=
    le_trans (by dsimp [phiBound]; linarith [Real.rpow_nonneg hvp1.le (H - 1)])
      (le_mul_of_one_le_left (by positivity) hphi_p)
  rw [blockDeriv_singleton, partialDeriv_fbmVarKernel_general H a
    (simplexDelta_subset_positiveSimplex hs) p]
  have hs_iff := mem_simplexDelta_iff.mp hs
  have hsp : s p ^ (2 * H - 1) ≤ phiBound H T (v p) * phiBound H T (v p1) :=
    (rpow_2H_sub_1_le hH1 hvp (diffCoord_le_self hs p) (hs_iff.2.1 p).le).trans hbp
  have hterm1 : |(-2 * H * a p * ∑ r, a r) * s p ^ (2 * H - 1)| ≤
      2 * H * M ^ 2 * I * (phiBound H T (v p) * phiBound H T (v p1)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_of_pos hH0,
      abs_of_nonneg (Real.rpow_nonneg (hs_iff.1 p).le _)]
    have hsum : |∑ r : Fin I, a r| ≤ I * M := (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun r _ ↦ abs_le_maxAbsCoeff a r).trans (by simp [M]))
    have hcoef : 2 * H * |a p| * |∑ r : Fin I, a r| ≤ 2 * H * M ^ 2 * I := by
      calc 2 * H * |a p| * |∑ r : Fin I, a r|
          = 2 * H * (|a p| * |∑ r : Fin I, a r|) := by ring
        _ ≤ 2 * H * (M * (I * M)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (abs_le_maxAbsCoeff a p) hsum
              (abs_nonneg _) hM) (by linarith)
        _ = 2 * H * M ^ 2 * I := by ring
    exact mul_le_mul hcoef hsp (Real.rpow_nonneg (hs_iff.1 p).le _) (by positivity)
  have hterm2 : |2 * H * ∑ j < p, a p * a j * (s p - s j) ^ (2 * H - 1)| ≤
      2 * H * M ^ 2 * I * (phiBound H T (v p) * phiBound H T (v p1)) := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * H)]
    have hsj : ∑ j < p, |a p * a j * (s p - s j) ^ (2 * H - 1)| ≤
        M ^ 2 * I * (phiBound H T (v p) * phiBound H T (v p1)) := by
      calc ∑ j < p, |a p * a j * (s p - s j) ^ (2 * H - 1)|
          ≤ ∑ _j < p, (M ^ 2 * (phiBound H T (v p) * phiBound H T (v p1))) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjp : j < p := Finset.mem_Iio.mp hj
            have hpos : 0 < s p - s j := sub_pos.mpr (hs_iff.2.2 hjp)
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
            have hpow : (s p - s j) ^ (2 * H - 1) ≤ phiBound H T (v p) * phiBound H T (v p1) :=
              (rpow_2H_sub_1_le hH1 hvp (diffCoord_le_sub hs hjp)
                (sub_le_self T (hs_iff.1 j).le |>.trans'
                  (sub_le_sub_right (hs_iff.2.1 p).le _))).trans hbp
            have hm2 : |a p| * |a j| ≤ M ^ 2 := by
              nlinarith [abs_le_maxAbsCoeff a p, abs_le_maxAbsCoeff a j, abs_nonneg (a p),
                abs_nonneg (a j)]
            exact mul_le_mul hm2 hpow (Real.rpow_nonneg hpos.le _) (by positivity)
        _ ≤ M ^ 2 * I * (phiBound H T (v p) * phiBound H T (v p1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            calc ↑(Finset.Iio p).card *
                    (M ^ 2 * (phiBound H T (v p) * phiBound H T (v p1)))
                ≤ ↑I * (M ^ 2 * (phiBound H T (v p) * phiBound H T (v p1))) :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
                    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin I))) (by positivity)
              _ = M ^ 2 * I * (phiBound H T (v p) * phiBound H T (v p1)) := by ring
    calc 2 * H * |∑ j < p, a p * a j * (s p - s j) ^ (2 * H - 1)|
        ≤ 2 * H * ∑ j < p, |a p * a j * (s p - s j) ^ (2 * H - 1)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by linarith)
      _ ≤ 2 * H * (M ^ 2 * I * (phiBound H T (v p) * phiBound H T (v p1))) :=
          mul_le_mul_of_nonneg_left hsj (by linarith)
      _ = 2 * H * M ^ 2 * I * (phiBound H T (v p) * phiBound H T (v p1)) := by ring
  have hterm3 : |2 * H * ∑ j > p, a p * a j * (s j - s p) ^ (2 * H - 1)| ≤
      2 * H * M ^ 2 * I * (phiBound H T (v p) * phiBound H T (v p1)) := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * H)]
    have hsj : ∑ j > p, |a p * a j * (s j - s p) ^ (2 * H - 1)| ≤
        M ^ 2 * I * (phiBound H T (v p) * phiBound H T (v p1)) := by
      calc ∑ j > p, |a p * a j * (s j - s p) ^ (2 * H - 1)|
          ≤ ∑ _j > p, (M ^ 2 * (phiBound H T (v p) * phiBound H T (v p1))) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hpj : p < j := Finset.mem_Ioi.mp hj
            have hpos : 0 < s j - s p := sub_pos.mpr (hs_iff.2.2 hpj)
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
            have hpow : (s j - s p) ^ (2 * H - 1) ≤ phiBound H T (v p) * phiBound H T (v p1) :=
              (rpow_2H_sub_1_le hH1 hvp1 (diffCoord_next_le_sub hs hpj hp)
                ((sub_le_sub_right (hs_iff.2.1 j).le _).trans
                  (sub_le_self T (hs_iff.1 p).le))).trans hbp1
            have hm2 : |a p| * |a j| ≤ M ^ 2 := by
              nlinarith [abs_le_maxAbsCoeff a p, abs_le_maxAbsCoeff a j, abs_nonneg (a p),
                abs_nonneg (a j)]
            exact mul_le_mul hm2 hpow (Real.rpow_nonneg hpos.le _) (by positivity)
        _ ≤ M ^ 2 * I * (phiBound H T (v p) * phiBound H T (v p1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            calc ↑(Finset.Ioi p).card *
                    (M ^ 2 * (phiBound H T (v p) * phiBound H T (v p1)))
                ≤ ↑I * (M ^ 2 * (phiBound H T (v p) * phiBound H T (v p1))) :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
                    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin I))) (by positivity)
              _ = M ^ 2 * I * (phiBound H T (v p) * phiBound H T (v p1)) := by ring
    calc 2 * H * |∑ j > p, a p * a j * (s j - s p) ^ (2 * H - 1)|
        ≤ 2 * H * ∑ j > p, |a p * a j * (s j - s p) ^ (2 * H - 1)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by linarith)
      _ ≤ 2 * H * (M ^ 2 * I * (phiBound H T (v p) * phiBound H T (v p1))) :=
          mul_le_mul_of_nonneg_left hsj (by linarith)
      _ = 2 * H * M ^ 2 * I * (phiBound H T (v p) * phiBound H T (v p1)) := by ring
  calc |(-2 * H * a p * ∑ r, a r) * s p ^ (2 * H - 1) +
        2 * H * ∑ j < p, a p * a j * (s p - s j) ^ (2 * H - 1) -
        2 * H * ∑ j > p, a p * a j * (s j - s p) ^ (2 * H - 1)|
      ≤ |(-2 * H * a p * ∑ r, a r) * s p ^ (2 * H - 1)| +
        |2 * H * ∑ j < p, a p * a j * (s p - s j) ^ (2 * H - 1)| +
        |2 * H * ∑ j > p, a p * a j * (s j - s p) ^ (2 * H - 1)| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by linarith

private lemma blockDeriv_pair_le_phiBound {I : ℕ} {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hT : 0 < T) (a : Fin I → ℝ) {s : Fin I → ℝ} (hs : s ∈ simplexDelta I T)
    {p r : Fin I} (hpr : p.1 + 1 < r.1) (hr : r.1 + 1 < I) :
    |blockDeriv (fbmVarKernel H a) {p, r} s| ≤
      2 * H * |1 - 2 * H| * (maxAbsCoeff a) ^ 2 *
        ((phiBound H T (diffCoord s p) * phiBound H T (diffCoord s ⟨p.1 + 1, by omega⟩)) *
         (phiBound H T (diffCoord s r) * phiBound H T (diffCoord s ⟨r.1 + 1, hr⟩))) := by
  let M := maxAbsCoeff a; let v := diffCoord s
  let p1 : Fin I := ⟨p.1 + 1, by omega⟩; let r1 : Fin I := ⟨r.1 + 1, hr⟩
  have hvp : 0 < v p := (diffCoord_mem_Ioo hs p).1
  have hvp1 : 0 < v p1 := (diffCoord_mem_Ioo hs p1).1
  have hvr : 0 < v r := (diffCoord_mem_Ioo hs r).1
  have hvr1 : 0 < v r1 := (diffCoord_mem_Ioo hs r1).1
  have hlt_pr : p < r := Fin.mk_lt_mk.mpr (by omega)
  rw [blockDeriv_pair_lt _ hlt_pr s,
    partialDeriv2_fbmVarKernel_eq H a (simplexDelta_subset_positiveSimplex hs) hlt_pr]
  have hsrp : (s r - s p) ^ (2 * H - 2) ≤ v p1 ^ (H - 1) * v r ^ (H - 1) :=
    (Real.rpow_le_rpow_of_nonpos (add_pos hvp1 hvr) (diffCoord_add_le_sub hs hpr)
      (by linarith)).trans (rpow_2H_sub_2_le hH1 hvp1 hvr)
  have h1 : v p1 ^ (H - 1) ≤ phiBound H T (v p1) := by
    dsimp [phiBound]; linarith [Real.rpow_nonneg hT.le (2 * H - 1),
      Real.rpow_nonneg hvp1.le (2 * H - 1)]
  have h2 : v r ^ (H - 1) ≤ phiBound H T (v r) := by
    dsimp [phiBound]; linarith [Real.rpow_nonneg hT.le (2 * H - 1),
      Real.rpow_nonneg hvr.le (2 * H - 1)]
  have hphi_prod : (s r - s p) ^ (2 * H - 2) ≤
      (phiBound H T (v p) * phiBound H T (v p1)) *
        (phiBound H T (v r) * phiBound H T (v r1)) := by
    have h1' := one_le_phiBound (H := H) hT.le hvp.le
    have h2' := one_le_phiBound (H := H) hT.le hvr1.le
    have hp1 : 0 ≤ phiBound H T (v p1) := zero_le_one.trans (one_le_phiBound hT.le hvp1.le)
    have hr' : 0 ≤ phiBound H T (v r) := zero_le_one.trans (one_le_phiBound hT.le hvr.le)
    have hle : phiBound H T (v p1) * phiBound H T (v r) ≤
        (phiBound H T (v p) * phiBound H T (v p1)) *
          (phiBound H T (v r) * phiBound H T (v r1)) := by
      calc phiBound H T (v p1) * phiBound H T (v r)
          = (1 * phiBound H T (v p1)) * (phiBound H T (v r) * 1) := by ring
        _ ≤ (phiBound H T (v p) * phiBound H T (v p1)) *
              (phiBound H T (v r) * phiBound H T (v r1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1' hp1)
              (mul_le_mul_of_nonneg_left h2' hr') (by positivity) (by positivity)
    exact hsrp.trans ((mul_le_mul h1 h2 (Real.rpow_nonneg hvr.le _) hp1).trans hle)
  have hcoef : |2 * H * (1 - 2 * H) * a p * a r| ≤ 2 * H * |1 - 2 * H| * M ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hH0]
    have hm2 : |a p| * |a r| ≤ M ^ 2 := by
      nlinarith [abs_le_maxAbsCoeff a p, abs_le_maxAbsCoeff a r, abs_nonneg (a p), abs_nonneg (a r)]
    calc 2 * H * |1 - 2 * H| * |a p| * |a r| = 2 * H * |1 - 2 * H| * (|a p| * |a r|) := by ring
      _ ≤ 2 * H * |1 - 2 * H| * M ^ 2 := mul_le_mul_of_nonneg_left hm2 (by positivity)
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg
    (sub_pos.mpr ((mem_simplexDelta_iff.mp hs).2.2 hlt_pr)).le _)]
  exact mul_le_mul hcoef hphi_prod (Real.rpow_nonneg
    (sub_pos.mpr ((mem_simplexDelta_iff.mp hs).2.2 hlt_pr)).le _) (by positivity)

/-- Integrability of each Faà di Bruno partition-product term
`exp (2π² g_a(s)) * ∏ B ∈ P, |g_a^(B)(s)|` over `simplexDelta I T` for `0 < H < 1`, `0 < T`. -/
theorem integrableOn_simplexDelta_blockDeriv_prod {I : ℕ} {H T : ℝ} (hH0 : 0 < H)
    (hH1 : H < 1) (hT : 0 < T) (a : Fin I → ℝ) {S : Finset (Fin I)}
    (hS_last : ∀ p ∈ S, p.1 + 1 < I) (hS_sep : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ < p₂ → p₁.1 + 1 < p₂.1)
    {P : Finset (Finset (Fin I))} (hP : P ∈ twoPartitions S) :
    IntegrableOn (fun s : Fin I → ℝ ↦
        Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s) *
          ∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s|)
      (simplexDelta I T) volume := by
  let C : ℝ := max (2 * H * (maxAbsCoeff a) ^ 2 * (3 * I))
    (2 * H * |1 - 2 * H| * (maxAbsCoeff a) ^ 2)
  have hC : 0 ≤ C := le_max_of_le_left (by positivity)
  let phiPair (v : Fin I → ℝ) (p : Fin I) : ℝ :=
    if hp : p.1 + 1 < I then phiBound H T (v p) * phiBound H T (v ⟨p.1 + 1, hp⟩) else 1
  have hcont : ContinuousOn (fun s : Fin I → ℝ ↦ Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s) *
      ∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s|) (simplexDelta I T) := by
    refine ((contDiffOn_fbmGaussianExp H a).continuousOn.mono
      simplexDelta_subset_positiveSimplex).mul (continuousOn_finsetProd _ fun B _ ↦
        ((contDiffOn_blockDeriv_of_isOpen (isOpen_positiveSimplex I)
          (contDiffOn_fbmVarKernel H a) B).continuousOn.mono
          simplexDelta_subset_positiveSimplex).abs)
  have hbound : ∀ s ∈ simplexDelta I T,
      ‖Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s) *
          ∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s|‖ ≤
        C ^ P.card * ∏ i : Fin I, phiBound H T (diffCoord s i) := fun s hs ↦ by
    have hphi_nn : ∀ i : Fin I, 0 ≤ phiBound H T (diffCoord s i) := fun i ↦
      zero_le_one.trans (one_le_phiBound hT.le (diffCoord_mem_Ioo hs i).1.le)
    have hexp1 : Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (fbmVarKernel_nonpos hH0 hH1.le a s))
    have hprod_le : ∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s| ≤
        ∏ B ∈ P, (C * ∏ p ∈ B, phiPair (diffCoord s) p) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun B hB ↦ ?_
      have hBS : B ⊆ S := (mem_twoPartitions_iff.mp hP).2.2 ▸ Finset.subset_biUnion_of_mem id hB
      rcases (mem_twoPartitions_iff.mp hP).1 B hB with h1 | h2
      · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
        have hp := hS_last p (hBS (by simp))
        simp only [Finset.prod_singleton, phiPair, hp, ↓reduceDIte]
        exact (blockDeriv_singleton_le_phiBound hH0 hH1 hT a hs hp).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (hphi_nn _) (hphi_nn _)))
      · obtain ⟨p, r, hne, rfl⟩ := Finset.card_eq_two.mp h2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hpS := hBS (Finset.mem_insert_self p {r})
          have hrS := hBS (Finset.mem_insert_of_mem (Finset.mem_singleton_self r))
          have hpr := hS_sep p hpS r hrS hlt; have hp := hS_last p hpS
          have hr := hS_last r hrS
          rw [Finset.prod_pair hlt.ne]
          simp only [phiPair, hp, hr, ↓reduceDIte]
          exact (blockDeriv_pair_le_phiBound hH0 hH1 hT a hs hpr hr).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (mul_nonneg (mul_nonneg (hphi_nn _) (hphi_nn _))
                (mul_nonneg (hphi_nn _) (hphi_nn _))))
        · have hpS := hBS (Finset.mem_insert_self p {r})
          have hrS := hBS (Finset.mem_insert_of_mem (Finset.mem_singleton_self r))
          have hrp := hS_sep r hrS p hpS hgt; have hp := hS_last p hpS
          have hr := hS_last r hrS
          rw [Finset.pair_comm, Finset.prod_pair hgt.ne]
          simp only [phiPair, hr, hp, ↓reduceDIte]
          exact (blockDeriv_pair_le_phiBound hH0 hH1 hT a hs hrp hp).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (mul_nonneg (mul_nonneg (hphi_nn _) (hphi_nn _))
                (mul_nonneg (hphi_nn _) (hphi_nn _))))
    have hprod_eq : ∏ B ∈ P, (C * ∏ p ∈ B, phiPair (diffCoord s) p) =
        C ^ P.card * ∏ p ∈ S, phiPair (diffCoord s) p := by
      have huni : P.biUnion (fun B ↦ B) = S := (mem_twoPartitions_iff.mp hP).2.2
      rw [Finset.prod_mul_distrib, Finset.prod_const,
        ← Finset.prod_biUnion (fun X hX Y hY hne ↦
          (mem_twoPartitions_iff.mp hP).2.1 X hX Y hY hne), huni]
    let pair (p : Fin I) : Finset (Fin I) :=
      if hp : p.1 + 1 < I then {p, ⟨p.1 + 1, hp⟩} else ∅
    have hpair_disj : (S : Set (Fin I)).PairwiseDisjoint pair := fun p₁ hp₁ p₂ hp₂ hne ↦ by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx₁ hx₂
      rcases lt_or_gt_of_ne hne with h12 | h21
      · have hsep := hS_sep p₁ hp₁ p₂ hp₂ h12
        simp only [pair, hS_last p₁ hp₁, hS_last p₂ hp₂, ↓reduceDIte, Finset.mem_insert,
          Finset.mem_singleton] at hx₁ hx₂
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;>
          have hv := congrArg Fin.val h <;> first | omega | (dsimp at hv; omega)
      · have hsep := hS_sep p₂ hp₂ p₁ hp₁ h21
        simp only [pair, hS_last p₁ hp₁, hS_last p₂ hp₂, ↓reduceDIte, Finset.mem_insert,
          Finset.mem_singleton] at hx₁ hx₂
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;>
          have hv := congrArg Fin.val h <;> first | omega | (dsimp at hv; omega)
    have hS_prod :
        ∏ p ∈ S, phiPair (diffCoord s) p ≤ ∏ i : Fin I, phiBound H T (diffCoord s i) := by
      have heq :
          ∏ p ∈ S, phiPair (diffCoord s) p =
            ∏ i ∈ S.biUnion pair, phiBound H T (diffCoord s i) := by
        rw [Finset.prod_biUnion hpair_disj]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp' := hS_last p hp
        simp only [phiPair, pair, hp', ↓reduceDIte]
        rw [Finset.prod_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      rw [heq]
      exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
        (fun i _ ↦ hphi_nn i) fun i _ _ ↦
        one_le_phiBound hT.le (diffCoord_mem_Ioo hs i).1.le
    rw [Real.norm_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _))]
    calc Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s) *
          ∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s|
        ≤ 1 * ∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s| :=
          mul_le_mul_of_nonneg_right hexp1 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      _ ≤ C ^ P.card * ∏ p ∈ S, phiPair (diffCoord s) p := by
          rw [one_mul, ← hprod_eq]; exact hprod_le
      _ ≤ C ^ P.card * ∏ i : Fin I, phiBound H T (diffCoord s i) :=
          mul_le_mul_of_nonneg_left hS_prod (pow_nonneg hC _)
  exact ((integrableOn_diffCoord_phiBound_prod hH0 hT).const_mul (C ^ P.card)).mono'
    (hcont.aestronglyMeasurable (measurableSet_simplexDelta I T))
    (ae_restrict_of_forall_mem (measurableSet_simplexDelta I T) hbound)

/-- Pullback of a nonnegative integrable function on `simplexDelta I T` along an order embedding
`e : Fin I ↪o Fin N` is integrable on `simplexDelta N T` and bounded by `T ^ (N - I)` times the
`I`-dimensional integral. -/
theorem setIntegral_comp_orderEmb_le {I N : ℕ} (e : Fin I ↪o Fin N) {T : ℝ} (hT : 0 ≤ T)
    {g : (Fin I → ℝ) → ℝ} (hg_nn : ∀ s ∈ simplexDelta I T, 0 ≤ g s)
    (hg_int : IntegrableOn g (simplexDelta I T) volume) :
    IntegrableOn (fun u : Fin N → ℝ ↦ g (fun i ↦ u (e i))) (simplexDelta N T) volume ∧
      ∫ u in simplexDelta N T, g (fun i ↦ u (e i)) ≤
        T ^ (N - I) * ∫ s in simplexDelta I T, g s := by
  induction N generalizing I with
  | zero =>
    have hI0 : I = 0 := by have := Fintype.card_le_of_injective e e.injective; simpa using this
    subst hI0
    have heq : (fun u : Fin 0 → ℝ ↦ g (fun i ↦ u (e i))) = g := funext fun u ↦ congrArg g
      (funext fun i ↦ Fin.elim0 i)
    simp [heq, hg_int]
  | succ n ih =>
    have hIN : I ≤ n + 1 := by simpa using Fintype.card_le_of_injective e e.injective
    by_cases hIeq : I = n + 1
    · subst hIeq
      have he_id : ∀ i : Fin (n + 1), e i = i := fun i ↦ by
        by_contra hne
        have hlt : i < e i := lt_of_le_of_ne (e.strictMono.id_le i) (Ne.symm hne)
        have hcard : (Finset.univ.filter fun j : Fin (n + 1) ↦ i ≤ j).card ≤
            (Finset.univ.filter fun k : Fin (n + 1) ↦ i < k).card := by
          rw [← Finset.card_image_of_injective _ e.injective]
          refine Finset.card_le_card fun k hk ↦ ?_
          rw [Finset.mem_image] at hk; obtain ⟨j, hj, rfl⟩ := hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hlt.trans_le (e.monotone hj)
        have h1 : (Finset.univ.filter fun j : Fin (n + 1) ↦ i ≤ j).card = n + 1 - i.1 := by
          rw [show Finset.univ.filter (fun j : Fin (n + 1) ↦ i ≤ j) = Finset.Ici i by ext; simp,
            Fin.card_Ici]
        have h2 : (Finset.univ.filter fun k : Fin (n + 1) ↦ i < k).card = n - i.1 := by
          rw [show Finset.univ.filter (fun k : Fin (n + 1) ↦ i < k) = Finset.Ioi i by ext; simp,
            Fin.card_Ioi]; omega
        omega
      have heq : (fun u : Fin (n + 1) → ℝ ↦ g (fun i ↦ u (e i))) = g :=
        funext fun u ↦ congrArg g (funext fun i ↦ congrArg u (he_id i))
      simp [heq, hg_int]
    · have hIn : I ≤ n := by omega
      have hnot_surj : ∃ r : Fin (n + 1), r ∉ Set.range e := by
        by_contra hsurj; push Not at hsurj
        have : Finset.univ.image e = Finset.univ := by ext r; simpa using hsurj r
        have hcard := congrArg Finset.card this
        rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin, Finset.card_fin] at hcard
        omega
      obtain ⟨r, hr⟩ := hnot_surj
      let f' : Fin I → Fin n := fun i ↦ Classical.choose (Fin.exists_succAbove_eq
        (show e i ≠ r from fun h ↦ hr ⟨i, h⟩))
      have hf' : ∀ i, r.succAbove (f' i) = e i := fun i ↦
        Classical.choose_spec (Fin.exists_succAbove_eq (show e i ≠ r from fun h ↦ hr ⟨i, h⟩))
      let e' : Fin I ↪o Fin n := OrderEmbedding.ofStrictMono f' fun i₁ i₂ hi ↦ by
        rw [← Fin.succAbove_lt_succAbove_iff (p := r), hf', hf']
        exact e.strictMono hi
      obtain ⟨hg'_int, hg'_le⟩ := ih e' hg_nn hg_int
      let pi := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) r
      have hpi := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) r
      have hsub : pi.symm ⁻¹' simplexDelta (n + 1) T ⊆ Set.Ioo 0 T ×ˢ simplexDelta n T := by
        rintro ⟨t, w⟩ htw
        rw [Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv_apply, mem_simplexDelta_iff] at htw
        refine ⟨⟨?_, ?_⟩, mem_simplexDelta_iff.mpr ⟨fun j ↦ ?_, fun j ↦ ?_, fun j₁ j₂ hj ↦ ?_⟩⟩
        · simpa [Fin.insertNth_apply_same] using htw.1 r
        · simpa [Fin.insertNth_apply_same] using htw.2.1 r
        · simpa [Fin.insertNth_apply_succAbove] using htw.1 (r.succAbove j)
        · simpa [Fin.insertNth_apply_succAbove] using htw.2.1 (r.succAbove j)
        · simpa [Fin.insertNth_apply_succAbove] using htw.2.2 (r.succAbove_lt_succAbove_iff.mpr hj)
      have heq_comp : (fun p : ℝ × (Fin n → ℝ) ↦ g (fun i ↦ (pi.symm p) (e i))) =
          fun p ↦ g (fun i ↦ p.2 (e' i)) := funext fun ⟨t, w⟩ ↦ congrArg g (funext fun i ↦ by
        rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, ← hf' i,
          Fin.insertNth_apply_succAbove]; rfl)
      have hprod_int : IntegrableOn (fun p : ℝ × (Fin n → ℝ) ↦ g (fun i ↦ p.2 (e' i)))
          (Set.Ioo 0 T ×ˢ simplexDelta n T) volume := by
        let : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
        have hcomp := hg'_int.comp_snd (volume.restrict (Set.Ioo 0 T))
        rwa [Measure.prod_restrict] at hcomp
      have hint1 : IntegrableOn (fun u ↦ g (fun i ↦ u (e i))) (simplexDelta (n + 1) T) volume := by
        refine (hpi.symm.integrableOn_comp_preimage pi.symm.measurableEmbedding).mp ?_
        change IntegrableOn (fun p ↦ g (fun i ↦ (pi.symm p) (e i)))
          (pi.symm ⁻¹' simplexDelta (n + 1) T) volume
        rw [heq_comp]; exact hprod_int.mono_set hsub
      refine ⟨hint1, ?_⟩
      have h_int_eq : ∫ u in simplexDelta (n + 1) T, g (fun i ↦ u (e i)) =
          ∫ p in pi.symm ⁻¹' simplexDelta (n + 1) T, g (fun i ↦ p.2 (e' i)) := by
        rw [← hpi.symm.setIntegral_preimage_emb pi.symm.measurableEmbedding
          (fun u ↦ g (fun i ↦ u (e i))) (simplexDelta (n + 1) T)]
        exact setIntegral_congr_fun ((measurableSet_simplexDelta _ _).preimage pi.symm.measurable)
          fun p _ ↦ congrFun heq_comp p
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 T ×ˢ simplexDelta n T)]
          fun p : ℝ × (Fin n → ℝ) ↦ g (fun i ↦ p.2 (e' i)) := by
        refine ae_restrict_of_forall_mem
          (measurableSet_Ioo.prod (measurableSet_simplexDelta _ _)) ?_
        rintro ⟨t, w⟩ ⟨_, hw⟩
        exact hg_nn _ (mem_simplexDelta_iff.mpr ⟨fun i ↦ (mem_simplexDelta_iff.mp hw).1 _,
          fun i ↦ (mem_simplexDelta_iff.mp hw).2.1 _,
          fun i₁ i₂ h ↦ (mem_simplexDelta_iff.mp hw).2.2 (e'.strictMono h)⟩)
      calc ∫ u in simplexDelta (n + 1) T, g (fun i ↦ u (e i))
          = ∫ p in pi.symm ⁻¹' simplexDelta (n + 1) T, g (fun i ↦ p.2 (e' i)) := h_int_eq
        _ ≤ ∫ p in Set.Ioo 0 T ×ˢ simplexDelta n T, g (fun i ↦ p.2 (e' i)) :=
            setIntegral_mono_set hprod_int hnn (Eventually.of_forall hsub)
        _ = (∫ _ in Set.Ioo 0 T, (1 : ℝ)) * ∫ w in simplexDelta n T, g (fun i ↦ w (e' i)) := by
            rw [Measure.volume_eq_prod (α := ℝ) (β := Fin n → ℝ),
              ← setIntegral_prod_mul (fun _ : ℝ ↦ (1 : ℝ))
                (fun w : Fin n → ℝ ↦ g (fun i ↦ w (e' i))) (Set.Ioo 0 T) (simplexDelta n T)]
            simp only [one_mul]
        _ ≤ T * (T ^ (n - I) * ∫ s in simplexDelta I T, g s) := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo,
              sub_zero, ENNReal.toReal_ofReal hT]
            exact mul_le_mul_of_nonneg_left hg'_le hT
        _ = T ^ (n + 1 - I) * ∫ s in simplexDelta I T, g s := by
            rw [← mul_assoc, show n + 1 - I = (n - I) + 1 by omega, pow_succ']

/-- Integrability over the partial simplex `simplexDelta (activePositions α).card T` of the
intermediate prefix integrand `prefixFun T m hm τ (fbmGaussianExp H ε) (extendVar α ·)`. -/
theorem integrableOn_simplexDelta_prefixFun {q m : ℕ} {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hT : 0 < T) (hm : m ≤ q) (τ : SigmaChoice m) {ε : Fin (2 * q) → ℤ}
    (hε : ε ∈ rademacherSet (2 * q)) :
    IntegrableOn (fun u : Fin (activePositions (prefixSigns m hm τ ε)).card → ℝ ↦
        prefixFun T m hm τ (fbmGaussianExp H (fun i ↦ some (ε i)))
          (extendVar (prefixSigns m hm τ ε) u))
      (simplexDelta (activePositions (prefixSigns m hm τ ε)).card T) volume := by
  let α := prefixSigns m hm τ ε
  let a : Fin (nonZeroPositions α).card → ℝ := fun i ↦ (nonZeroCoeffs α i : ℝ)
  let L := prefixNonZeroDiffList m hm τ hε
  let F : (Fin (nonZeroPositions α).card → ℝ) → ℝ := fun s ↦
    iteratedPartialDeriv L (fun y ↦ Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a y)) s
  have hS := prefixNonZeroDiffList_props hm τ hε
  have hL_nd : L.Nodup := prefixNonZeroDiffList_nodup m hm τ hε
  have hsum_int : IntegrableOn (fun s ↦ ∑ P ∈ twoPartitions L.toFinset,
      (2 * Real.pi ^ 2) ^ P.card * Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s) *
        ∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s|)
      (simplexDelta (nonZeroPositions α).card T) volume :=
    MeasureTheory.integrable_finsetSum _ fun P hP ↦ by
      simpa [mul_assoc] using (integrableOn_simplexDelta_blockDeriv_prod hH0 hH1 hT a
        hS.1 hS.2.1 hP).const_mul ((2 * Real.pi ^ 2) ^ P.card)
  have hF_int : IntegrableOn (fun s ↦ |F s|) (simplexDelta (nonZeroPositions α).card T) volume := by
    have hcont : ContinuousOn (fun s ↦ |F s|) (simplexDelta (nonZeroPositions α).card T) :=
      ((contDiffOn_iteratedPartialDeriv_of_isOpen (isOpen_positiveSimplex _)
        (contDiffOn_fbmGaussianExp H a) L).continuousOn.mono
        simplexDelta_subset_positiveSimplex).abs
    refine hsum_int.mono' (hcont.aestronglyMeasurable (measurableSet_simplexDelta _ _))
      (ae_restrict_of_forall_mem (measurableSet_simplexDelta _ _) fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    dsimp only [F]
    rw [iteratedPartialDeriv_fbmGaussianExp_eq_sum_twoPartitions H a hL_nd
      (simplexDelta_subset_positiveSimplex hs)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun P _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (by positivity) _),
      abs_of_pos (Real.exp_pos _), Finset.abs_prod]
  have hcomp_int := (setIntegral_comp_orderEmb_le (nonZeroInActiveEmb α) hT.le
    (fun _ _ ↦ abs_nonneg _) hF_int).1
  have heq : Set.EqOn
      (fun u ↦ prefixFun T m hm τ (fbmGaussianExp H (fun i ↦ some (ε i))) (extendVar α u))
      (fun u ↦ F (fun i ↦ u (nonZeroInActiveEmb α i)))
      (simplexDelta (activePositions α).card T) := fun u _ ↦ by
    dsimp only [F]
    rw [prefixFun_fbmGaussianExp_eq_iteratedPartialDeriv T hH0 m hm τ hε]
    congr 1; funext i; exact restrictNonZero_extendVar_apply α u i
  have hcont_u : ContinuousOn
      (fun u ↦ prefixFun T m hm τ (fbmGaussianExp H (fun i ↦ some (ε i))) (extendVar α u))
      (simplexDelta (activePositions α).card T) := by
    have hcont_F : ContinuousOn (fun u ↦ F (fun i ↦ u (nonZeroInActiveEmb α i)))
        (simplexDelta (activePositions α).card T) :=
      (contDiffOn_iteratedPartialDeriv_of_isOpen (isOpen_positiveSimplex _)
        (contDiffOn_fbmGaussianExp H a) L).continuousOn.comp
        (continuous_pi fun i ↦ continuous_apply (nonZeroInActiveEmb α i)).continuousOn
        fun u hu ↦ simplexDelta_subset_positiveSimplex (by
          have hmem := restrictNonZero_extendVar_mem_simplexDelta α hu
          convert hmem using 1; ext i; exact (restrictNonZero_extendVar_apply α u i).symm)
    exact hcont_F.congr heq
  refine hcomp_int.mono' (hcont_u.aestronglyMeasurable (measurableSet_simplexDelta _ _))
    (ae_restrict_of_forall_mem (measurableSet_simplexDelta _ _) fun u hu ↦ ?_)
  have hu_eq : prefixFun T m hm τ (fbmGaussianExp H (fun i ↦ some (ε i)))
      (extendVar (prefixSigns m hm τ ε) u) = F (fun i ↦ u (nonZeroInActiveEmb α i)) := heq hu
  rw [hu_eq, Real.norm_eq_abs]

end IntegrabilityAndReduction

end Papers.arxiv_2510_09818
