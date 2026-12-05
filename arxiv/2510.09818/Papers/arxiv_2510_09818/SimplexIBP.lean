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

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2510_09818.SimplexDerivs
import Papers.arxiv_2510_09818.SimplexFaaDiBruno
import Papers.arxiv_2510_09818.SimplexFubini
import Papers.arxiv_2510_09818.SimplexIndices
import Papers.arxiv_2510_09818.SimplexIntegrability
import Papers.arxiv_2510_09818.SingularityIntegral
import Papers.arxiv_2510_09818.SingularityPeeling
import Papers.arxiv_2510_09818.VarianceDerivatives

/-!
# Combinatorial Integration by Parts (`lem:I[eps,G]`)

This module establishes the inductive combinatorial integration-by-parts formula
(`lem:I[eps,G]`, `\eqref{I[eps,G]}`) from `arXiv:2510.09818v1`:

- `simplexOscIntegral_eq_sum_sigmaOscIntegral` (`lem:I[eps,G]`): full `q`-fold integration-by-parts
  expansion over `σ : SigmaChoice q` (via inductive one-step integration by parts at `2 * m`).
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2510_09818

open scoped Papers.arxiv_2510_09818

/-! ### 1. One-Step and Inductive Simplex Integration by Parts (`lem:I[eps,G]`) -/

section SimplexIBPInduction

private lemma activePositions_phiMinusSign {n : ℕ} (k₀ : Fin n) (α : Fin n → Option ℤ)
    (hk₀ : (α k₀).isSome)
    (hprev : ∀ hk : 0 < k₀.1, (α ⟨k₀.1 - 1, by omega⟩).isSome) :
    activePositions (phiMinusSign k₀ α) = (activePositions α).erase k₀ := by
  ext i
  simp only [mem_activePositions_iff, Finset.mem_erase]
  by_cases hik : i = k₀
  · subst hik; simp
  · by_cases hiprev : ∃ hk : 0 < k₀.1, i = ⟨k₀.1 - 1, by omega⟩
    · obtain ⟨hk, rfl⟩ := hiprev
      rw [phiMinusSign_prev hk]
      obtain ⟨z₁, hz₁⟩ := Option.isSome_iff_exists.mp (hprev hk)
      obtain ⟨z₂, hz₂⟩ := Option.isSome_iff_exists.mp hk₀
      simp [hz₁, hz₂, Option.map₂, hik]
    · push Not at hiprev
      rw [phiMinusSign_of_ne α hik hiprev]
      exact ⟨fun h ↦ ⟨hik, h⟩, fun h ↦ h.2⟩

private lemma activePositions_phiPlusSign {n : ℕ} (k₀ : Fin n) (α : Fin n → Option ℤ)
    (hk₀ : (α k₀).isSome)
    (hnext : ∀ hk : k₀.1 + 1 < n, (α ⟨k₀.1 + 1, hk⟩).isSome) :
    activePositions (phiPlusSign k₀ α) = (activePositions α).erase k₀ := by
  ext i
  simp only [mem_activePositions_iff, Finset.mem_erase]
  by_cases hik : i = k₀
  · subst hik; simp
  · by_cases hinext : ∃ hk : k₀.1 + 1 < n, i = ⟨k₀.1 + 1, hk⟩
    · obtain ⟨hk, rfl⟩ := hinext
      rw [phiPlusSign_next hk]
      obtain ⟨z₁, hz₁⟩ := Option.isSome_iff_exists.mp (hnext hk)
      obtain ⟨z₂, hz₂⟩ := Option.isSome_iff_exists.mp hk₀
      simp [hz₁, hz₂, Option.map₂, hik]
    · push Not at hinext
      rw [phiPlusSign_of_ne α hik hinext]
      exact ⟨fun h ↦ ⟨hik, h⟩, fun h ↦ h.2⟩

private lemma activeEmb_erase_eq {n N : ℕ} {α β : Fin n → Option ℤ} (r : Fin (N + 1))
    (hcardα : (activePositions α).card = N + 1)
    (hcardβ : (activePositions β).card = N)
    (hpos : activePositions β = (activePositions α).erase (activeEmb α (r.cast hcardα.symm))) :
    ∀ j : Fin N,
      activeEmb β (j.cast hcardβ.symm) = activeEmb α ((r.succAbove j).cast hcardα.symm) := by
  let f : Fin N → Fin n := fun j ↦ activeEmb α ((r.succAbove j).cast hcardα.symm)
  let g : Fin N → Fin n := fun j ↦ activeEmb β (j.cast hcardβ.symm)
  have hf_mono : StrictMono f := fun j₁ j₂ hj ↦
    (activeEmb α).strictMono (Fin.lt_def.mpr (Fin.succAbove_lt_succAbove_iff.mpr hj))
  have hg_mono : StrictMono g := fun j₁ j₂ hj ↦
    (activeEmb β).strictMono (Fin.lt_def.mpr hj)
  have hrange : Set.range f = Set.range g := by
    ext i
    simp only [Set.mem_range, f, g]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
    · have hi_mem : i ∈ activePositions β := by
        rw [hpos, Finset.mem_erase]
        refine ⟨?_, hj ▸ activeEmb_mem α _⟩
        intro heq
        have hinj := (activeEmb α).injective (hj.trans heq)
        have hval := congrArg Fin.val hinj
        dsimp at hval
        exact Fin.succAbove_ne r j (Fin.ext hval)
      have hi_range : i ∈ Set.range (activeEmb β) := by
        rw [activeEmb_def, Finset.range_orderEmbOfFin]; exact hi_mem
      obtain ⟨k, rfl⟩ := hi_range
      exact ⟨k.cast hcardβ, by simp⟩
    · have hi_mem : i ∈ (activePositions α).erase (activeEmb α (r.cast hcardα.symm)) :=
        hpos ▸ (hj ▸ activeEmb_mem β _)
      rw [Finset.mem_erase] at hi_mem
      have hi_range : i ∈ Set.range (activeEmb α) := by
        rw [activeEmb_def, Finset.range_orderEmbOfFin]; exact hi_mem.2
      obtain ⟨k, rfl⟩ := hi_range
      have hkr : k.cast hcardα ≠ r := fun h ↦
        hi_mem.1 (congrArg (activeEmb α) (by ext; simpa using congrArg Fin.val h))
      obtain ⟨j, hj'⟩ := Fin.exists_succAbove_eq hkr
      exact ⟨j, congrArg (activeEmb α) (by ext; simpa using congrArg Fin.val hj')⟩
  have hfg : ∀ j : Fin N, f j = g j := fun j ↦ by
    have hcard_lt : ∀ (h : Fin N → Fin n), StrictMono h → ∀ j : Fin N,
        (Finset.univ.filter (fun i : Fin n ↦ i ∈ Set.range h ∧ i < h j)).card = j.1 := by
      intro h hh j
      have heq : Finset.univ.filter (fun i : Fin n ↦ i ∈ Set.range h ∧ i < h j) =
          (Finset.Iio j).image h := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_Iio, Set.mem_range]
        exact ⟨fun ⟨⟨k, hk⟩, hlt⟩ ↦ ⟨k, hh.lt_iff_lt.mp (hk.symm ▸ hlt), hk⟩,
          fun ⟨k, hk, heq⟩ ↦ ⟨⟨k, heq⟩, heq ▸ hh hk⟩⟩
      rw [heq, Finset.card_image_of_injective _ hh.injective, Fin.card_Iio]
    have h1 : (Finset.univ.filter (fun i : Fin n ↦ i ∈ Set.range g ∧ i < f j)).card = j.1 := by
      convert hcard_lt f hf_mono j using 2
      ext i; simp [hrange]
    have h2 := hcard_lt g hg_mono j
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : Finset.univ.filter (fun i : Fin n ↦ i ∈ Set.range g ∧ i < f j) ⊂
          Finset.univ.filter (fun i : Fin n ↦ i ∈ Set.range g ∧ i < g j) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨hi.1, hi.2.trans hlt⟩
        · have hmem : f j ∈ Finset.univ.filter (fun i : Fin n ↦ i ∈ Set.range g ∧ i < f j) := by
            rw [heq]; simp [hlt, ← hrange]
          simp at hmem
      have := Finset.card_lt_card hsub; omega
    · have hsub : Finset.univ.filter (fun i : Fin n ↦ i ∈ Set.range g ∧ i < g j) ⊂
          Finset.univ.filter (fun i : Fin n ↦ i ∈ Set.range g ∧ i < f j) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨hi.1, hi.2.trans hgt⟩
        · have hmem : g j ∈ Finset.univ.filter (fun i : Fin n ↦ i ∈ Set.range g ∧ i < g j) := by
            rw [heq]; simp [hgt]
          simp at hmem
      have := Finset.card_lt_card hsub; omega
  exact fun j ↦ (hfg j).symm

private lemma sum_collapse_pair {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : Fin n → M) {k kKeep : Fin n} (hne : k ≠ kKeep) (g : Fin n → M)
    (hg_keep : g kKeep = f kKeep + f k) (hg_k : g k = 0)
    (hg_other : ∀ i, i ≠ k → i ≠ kKeep → g i = f i) : ∑ i : Fin n, f i = ∑ i : Fin n, g i := by
  have hk2 : k ∈ Finset.univ.erase kKeep := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ kKeep), ← Finset.add_sum_erase _ f hk2,
    ← Finset.add_sum_erase _ g (Finset.mem_univ kKeep), ← Finset.add_sum_erase _ g hk2,
    hg_keep, hg_k, zero_add, ← add_assoc]
  exact congrArg _ (Finset.sum_congr rfl fun i hi ↦ (hg_other i (Finset.mem_erase.mp hi).1
    (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1).symm)

private lemma one_step_simplex_ibp {q m : ℕ} {H T lam : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hT : 0 < T) (hlam : lam ≠ 0) (hm : m < q) (τ : SigmaChoice m)
    {ε : Fin (2 * q) → ℤ} (hε : ε ∈ rademacherSet (2 * q)) :
    let hm_le : m ≤ q := Nat.le_of_lt hm
    let α := prefixSigns m hm_le τ ε
    let F := prefixFun T m hm_le τ (fbmGaussianExp H (fun i ↦ some (ε i)))
    let k₀ : Fin (2 * q) := ⟨2 * m, by omega⟩
    simplexOscIntegral T lam α F =
      (1 / (2 * Real.pi * Complex.I * lam * (ε k₀ : ℂ))) *
        (simplexOscIntegral T lam (phiMinusSign k₀ α) (phiMinusFun k₀ F) -
          simplexOscIntegral T lam (phiPlusSign k₀ α) (phiPlusFun T k₀ F) +
          simplexOscIntegral T lam α (partialDeriv k₀ F)) := by
  intro hm_le α F k₀
  have hm1 : m + 1 ≤ q := Nat.succ_le_of_lt hm
  obtain ⟨h_odd, h_even, _⟩ := prefixSigns_isSome m hm_le τ ε
  have hk₀_eq : α k₀ = some (ε k₀) := h_even ⟨m, hm⟩ le_rfl
  have hk₀_some : (α k₀).isSome := by simp [hk₀_eq]
  have hk₀_mem : k₀ ∈ activePositions α := mem_activePositions_iff.mpr hk₀_some
  have hprev_some : ∀ hk : 0 < k₀.1, (α ⟨k₀.1 - 1, by omega⟩).isSome := fun hk ↦
    h_odd ⟨k₀.1 - 1, by omega⟩ (by dsimp [k₀] at hk ⊢; omega)
  have hnext_some : ∀ hk : k₀.1 + 1 < 2 * q, (α ⟨k₀.1 + 1, hk⟩).isSome := fun hk ↦
    h_odd ⟨k₀.1 + 1, hk⟩ (by dsimp [k₀]; omega)
  have hcard_pos : 0 < (activePositions α).card := Finset.card_pos.mpr ⟨k₀, hk₀_mem⟩
  obtain ⟨N, hcardN⟩ : ∃ N, (activePositions α).card = N + 1 :=
    ⟨(activePositions α).card - 1, by omega⟩
  have hcard_minus : (activePositions (phiMinusSign k₀ α)).card = N := by
    rw [activePositions_phiMinusSign k₀ α hk₀_some hprev_some,
      Finset.card_erase_of_mem hk₀_mem, hcardN]
    omega
  have hcard_plus : (activePositions (phiPlusSign k₀ α)).card = N := by
    rw [activePositions_phiPlusSign k₀ α hk₀_some hnext_some,
      Finset.card_erase_of_mem hk₀_mem, hcardN]
    omega
  obtain ⟨r₀, hr₀⟩ : k₀ ∈ Set.range (activeEmb α) := by
    rw [activeEmb_def, Finset.range_orderEmbOfFin]; exact hk₀_mem
  let r : Fin (N + 1) := r₀.cast hcardN
  have hr_emb : activeEmb α (r.cast hcardN.symm) = k₀ := by simpa [r] using hr₀
  have hr_lt_N : r.1 < N := by
    have hk1_mem : (⟨k₀.1 + 1, by dsimp [k₀]; omega⟩ : Fin (2 * q)) ∈ activePositions α :=
      mem_activePositions_iff.mpr (hnext_some _)
    obtain ⟨r₁, hr₁⟩ : (⟨k₀.1 +
      1, by dsimp [k₀]; omega⟩ : Fin (2 * q)) ∈ Set.range (activeEmb α) := by
      rw [activeEmb_def, Finset.range_orderEmbOfFin]; exact hk1_mem
    have hlt : r₀ < r₁ := by
      rw [← (activeEmb α).lt_iff_lt, hr₀, hr₁, Fin.lt_def]; dsimp [k₀]; omega
    have hr1_lt := r₁.isLt; dsimp [r]; omega
  have hr_next_emb : activeEmb α ((⟨r.1 + 1, by omega⟩ : Fin (N + 1)).cast hcardN.symm) =
      ⟨k₀.1 + 1, by dsimp [k₀]; omega⟩ := by
    have hk1_mem : (⟨k₀.1 + 1, by dsimp [k₀]; omega⟩ : Fin (2 * q)) ∈ activePositions α :=
      mem_activePositions_iff.mpr (hnext_some _)
    obtain ⟨r₁, hr₁⟩ : (⟨k₀.1 +
      1, by dsimp [k₀]; omega⟩ : Fin (2 * q)) ∈ Set.range (activeEmb α) := by
      rw [activeEmb_def, Finset.range_orderEmbOfFin]; exact hk1_mem
    have h1 : r₀ < r₁ := by
      rw [← (activeEmb α).lt_iff_lt, hr₀, hr₁, Fin.lt_def]; dsimp [k₀]; omega
    have hle : r₁.1 ≤ r₀.1 + 1 := by
      by_contra hgt; push Not at hgt
      have hmid_lt : r₀ < ⟨r₀.1 + 1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
      have hmid_lt2 : (⟨r₀.1 + 1, by omega⟩ : Fin (activePositions α).card) < r₁ :=
        Fin.mk_lt_mk.mpr (by omega)
      have hval1 := (activeEmb α).strictMono hmid_lt
      have hval2 := (activeEmb α).strictMono hmid_lt2
      rw [hr₀, Fin.lt_def] at hval1; rw [hr₁, Fin.lt_def] at hval2; dsimp at hval1 hval2; omega
    have heq : (⟨r.1 + 1, by omega⟩ : Fin (N + 1)).cast hcardN.symm = r₁ := by
      ext; dsimp [r]; omega
    rw [heq, hr₁]
  have hr_pos_iff : 0 < r.1 ↔ 0 < m := by
    refine ⟨fun hr0 ↦ ?_, fun hm0 ↦ ?_⟩
    · by_contra hm_not
      have hm_eq : m = 0 := by omega
      have hlt : (⟨0, by omega⟩ : Fin (activePositions α).card) < r₀ :=
        Fin.mk_lt_mk.mpr (by dsimp [r] at hr0; omega)
      have hval := (activeEmb α).strictMono hlt
      rw [hr₀, Fin.lt_def] at hval; dsimp [k₀] at hval; omega
    · have hk_prev_mem : (⟨k₀.1 - 1, by omega⟩ : Fin (2 * q)) ∈ activePositions α :=
        mem_activePositions_iff.mpr (hprev_some (by dsimp [k₀]; omega))
      obtain ⟨r_prev, hr_prev⟩ :
          (⟨k₀.1 - 1, by omega⟩ : Fin (2 * q)) ∈ Set.range (activeEmb α) := by
        rw [activeEmb_def, Finset.range_orderEmbOfFin]; exact hk_prev_mem
      have hlt : r_prev < r₀ := by
        rw [← (activeEmb α).lt_iff_lt, hr_prev, hr₀, Fin.lt_def]; dsimp [k₀]; omega
      dsimp [r]; omega
  have hr_prev_emb : ∀ (hr0 : 0 < r.1) (hk0 : 0 < k₀.1),
      activeEmb α ((⟨r.1 - 1, by omega⟩ : Fin (N + 1)).cast hcardN.symm) =
        ⟨k₀.1 - 1, by omega⟩ := fun hr0 hk0 ↦ by
    have hk_prev_mem : (⟨k₀.1 - 1, by omega⟩ : Fin (2 * q)) ∈ activePositions α :=
      mem_activePositions_iff.mpr (hprev_some hk0)
    obtain ⟨r_prev, hr_prev⟩ :
        (⟨k₀.1 - 1, by omega⟩ : Fin (2 * q)) ∈ Set.range (activeEmb α) := by
      rw [activeEmb_def, Finset.range_orderEmbOfFin]; exact hk_prev_mem
    have hlt : r_prev < r₀ := by
      rw [← (activeEmb α).lt_iff_lt, hr_prev, hr₀, Fin.lt_def]; dsimp [k₀]; omega
    have hle : r₀.1 ≤ r_prev.1 + 1 := by
      by_contra hgt; push Not at hgt
      have h1 := (activeEmb α).strictMono (Fin.mk_lt_mk.mpr (by omega) : r_prev < ⟨r_prev.1 +
        1, by omega⟩)
      have h2 := (activeEmb α).strictMono (Fin.mk_lt_mk.mpr (by omega) : (⟨r_prev.1 +
        1, by omega⟩ : Fin _) < r₀)
      rw [hr_prev, Fin.lt_def] at h1; rw [hr₀, Fin.lt_def] at h2; dsimp at h1 h2; omega
    have heq : (⟨r.1 - 1, by omega⟩ : Fin (N + 1)).cast hcardN.symm = r_prev := by
      ext; dsimp [r]; omega
    rw [heq, hr_prev]
  let τ' : SigmaChoice (m + 1) := Fin.snoc τ .deriv
  have hF_snoc : prefixFun T (m + 1) hm1 τ' (fbmGaussianExp H (fun i ↦ some (ε i))) =
      partialDeriv k₀ F := by
    rw [prefixFun_succ T m hm1 τ' (fbmGaussianExp H (fun i ↦ some (ε i)))]
    have hcast : (fun j : Fin m ↦ τ' j.castSucc) = τ := funext fun j ↦ Fin.snoc_castSucc _ _ _
    have hlast : τ' (Fin.last m) = .deriv := Fin.snoc_last _ _
    simp only [hcast, hlast]; rfl
  have hα_snoc : prefixSigns (m + 1) hm1 τ' ε = α := by
    rw [prefixSigns_succ m hm1 τ' ε]
    have hcast : (fun j : Fin m ↦ τ' j.castSucc) = τ := funext fun j ↦ Fin.snoc_castSucc _ _ _
    have hlast : τ' (Fin.last m) = .deriv := Fin.snoc_last _ _
    simp only [hcast, hlast]; rfl
  have hF_int_raw : IntegrableOn (fun u : Fin (activePositions α).card → ℝ ↦ F (extendVar α u))
      (simplexDelta (activePositions α).card T) volume :=
    integrableOn_simplexDelta_prefixFun hH0 hH1 hT hm_le τ hε
  have hdF_int_raw : IntegrableOn
      (fun u : Fin (activePositions α).card → ℝ ↦ partialDeriv k₀ F (extendVar α u))
      (simplexDelta (activePositions α).card T) volume := by
    have h := integrableOn_simplexDelta_prefixFun hH0 hH1 hT hm1 τ' hε
    rw [← hα_snoc, ← hF_snoc]
    exact h
  let phase (u : Fin (activePositions α).card → ℝ) : ℂ :=
    Complex.exp (-((2 * Real.pi * lam * (∑ k, (activeCoeffs α k : ℝ) * u k) : ℝ) : ℂ) *
      Complex.I)
  have hphase_cont : Continuous phase := by dsimp only [phase]; fun_prop
  have hphase_norm : ∀ u, ‖phase u‖ = 1 := fun u ↦ by
    dsimp only [phase]; rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  let pi_cast := MeasurableEquiv.piCongrLeft (fun _ : Fin (N + 1) ↦ ℝ) (finCongr hcardN)
  have hmp_cast :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin (N + 1) ↦ ℝ) (finCongr hcardN)
  have hpi_apply : ∀ (u : Fin (activePositions α).card → ℝ) (i : Fin (N + 1)),
      pi_cast u i = u (i.cast hcardN.symm) := fun u i ↦ by
    simp [pi_cast, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hpre_cast : pi_cast ⁻¹' simplexDelta (N + 1) T =
      simplexDelta (activePositions α).card T := by
    ext u; simp only [Set.mem_preimage, mem_simplexDelta_iff, hpi_apply]
    refine ⟨fun ⟨h0, hT, hm⟩ ↦ ⟨fun k ↦ ?_, fun k ↦ ?_, fun k₁ k₂ hk ↦ ?_⟩,
      fun ⟨h0, hT, hm⟩ ↦ ⟨fun i ↦ h0 _, fun i ↦ hT _, fun i j hij ↦ hm hij⟩⟩
    · simpa using h0 (k.cast hcardN)
    · simpa using hT (k.cast hcardN)
    · have hlt := hm (show k₁.cast hcardN < k₂.cast hcardN from hk)
      simp only [hpi_apply, Fin.cast_cast, Fin.cast_eq_self] at hlt
      exact hlt
  let h_orig : (Fin (N + 1) → ℝ) → ℂ := fun u ↦
    phase (fun k ↦ u (k.cast hcardN)) * (F (extendVar α (fun k ↦ u (k.cast hcardN))) : ℂ)
  let h_deriv : (Fin (N + 1) → ℝ) → ℂ := fun u ↦
    phase (fun k ↦ u (k.cast hcardN)) *
      (partialDeriv k₀ F (extendVar α (fun k ↦ u (k.cast hcardN))) : ℂ)
  have hh_orig_int : IntegrableOn h_orig (simplexDelta (N + 1) T) volume := by
    have hcomp : (fun u : Fin (activePositions α).card → ℝ ↦ h_orig (pi_cast u)) =
        fun u ↦ phase u * (F (extendVar α u) : ℂ) := by
      ext u; dsimp only [h_orig]; simp [hpi_apply]
    have hraw : IntegrableOn (fun u ↦ h_orig (pi_cast u)) (pi_cast ⁻¹' simplexDelta (N + 1) T)
        volume := by
      rw [hcomp, hpre_cast]
      exact hF_int_raw.ofReal.bdd_mul hphase_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun u ↦ by rw [hphase_norm])
    exact (hmp_cast.integrableOn_comp_preimage pi_cast.measurableEmbedding).mp hraw
  have hh_deriv_int : IntegrableOn h_deriv (simplexDelta (N + 1) T) volume := by
    have hcomp : (fun u : Fin (activePositions α).card → ℝ ↦ h_deriv (pi_cast u)) =
        fun u ↦ phase u * (partialDeriv k₀ F (extendVar α u) : ℂ) := by
      ext u; dsimp only [h_deriv]; simp [hpi_apply]
    have hraw : IntegrableOn (fun u ↦ h_deriv (pi_cast u)) (pi_cast ⁻¹' simplexDelta (N + 1) T)
        volume := by
      rw [hcomp, hpre_cast]
      exact hdF_int_raw.ofReal.bdd_mul hphase_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun u ↦ by rw [hphase_norm])
    exact (hmp_cast.integrableOn_comp_preimage pi_cast.measurableEmbedding).mp hraw
  have hcast_int : ∀ (g : (Fin (activePositions α).card → ℝ) → ℂ),
      (∫ u in simplexDelta (activePositions α).card T, g u) =
        ∫ u in simplexDelta (N + 1) T, g (fun k ↦ u (k.cast hcardN)) := fun g ↦ by
    have hcomp : (fun u : Fin (activePositions α).card → ℝ ↦
        g (fun k ↦ (pi_cast u) (k.cast hcardN))) = g := by
      ext u; simp [hpi_apply]
    rw [← hpre_cast, ← hmp_cast.setIntegral_preimage_emb pi_cast.measurableEmbedding
      (fun u : Fin (N + 1) → ℝ ↦ g (fun k ↦ u (k.cast hcardN))) (simplexDelta (N + 1) T),
      hcomp]
  rw [simplexOscIntegral_def, hcast_int,
    (setIntegral_simplexDelta_succAbove r T h_orig hh_orig_int).2]
  have hd_fub := setIntegral_simplexDelta_succAbove r T h_deriv hh_deriv_int
  let a_vec : Fin (nonZeroPositions α).card → ℝ := fun i ↦ (nonZeroCoeffs α i : ℝ)
  let L := prefixNonZeroDiffList m hm_le τ hε
  let pStar : ℕ := if 0 < m then
    ((nonZeroPositions α).filter (fun i ↦ i.1 < 2 * m - 1)).card else 0
  have hpStar_iff : ∀ (hm0 : 0 < m) (p : Fin (nonZeroPositions α).card),
      p.1 < pStar ↔ (nonZeroEmb α p).1 < 2 * m - 1 := fun hm0 p ↦ by
    simp only [pStar, hm0, ↓reduceIte]
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
    · by_contra hge; push Not at hge
      have hsub : (nonZeroPositions α).filter (fun i ↦ i.1 < 2 * m - 1) ⊆
          (Finset.Iio p).image (nonZeroEmb α) := fun i hi ↦ by
        obtain ⟨hi_mem, hi_lt⟩ := Finset.mem_filter.mp hi
        obtain ⟨q, rfl⟩ : i ∈ Set.range (nonZeroEmb α) := by
          rw [nonZeroEmb_def, Finset.range_orderEmbOfFin]; exact hi_mem
        refine Finset.mem_image.mpr ⟨q, Finset.mem_Iio.mpr ?_, rfl⟩
        rw [← (nonZeroEmb α).lt_iff_lt, Fin.lt_def]; omega
      have hle := (Finset.card_le_card hsub).trans_eq
        ((Finset.card_image_of_injective _ (nonZeroEmb α).injective).trans (Fin.card_Iio p))
      omega
    · have hsub : (Finset.Iic p).image (nonZeroEmb α) ⊆
          (nonZeroPositions α).filter (fun i ↦ i.1 < 2 * m - 1) := fun i hi ↦ by
        obtain ⟨q, hqp, rfl⟩ := Finset.mem_image.mp hi
        refine Finset.mem_filter.mpr ⟨nonZeroEmb_mem α q, ?_⟩
        have hle : (nonZeroEmb α q).1 ≤ (nonZeroEmb α p).1 :=
          Fin.le_def.mp ((nonZeroEmb α).monotone (Finset.mem_Iic.mp hqp))
        omega
      have hle := ((Finset.card_image_of_injective _ (nonZeroEmb α).injective).symm.trans_le
        (Finset.card_le_card hsub))
      rw [Fin.card_Iic] at hle; omega
  have hL_pStar : ∀ p ∈ L, p.1 < pStar := fun p hp ↦ by
    obtain ⟨j, _, hj⟩ := nonZeroEmb_mem_prefixNonZeroDiffList hm_le τ hε hp
    have hm0 : 0 < m := Fin.pos j
    rw [hpStar_iff hm0 p, hj]; dsimp; have := j.2; omega
  have hk₀_nz : k₀ ∈ nonZeroPositions α :=
    mem_nonZeroPositions_iff.mpr ⟨ε k₀, hk₀_eq, rademacherSet_ne_zero hε k₀⟩
  obtain ⟨p₀, hp₀⟩ : k₀ ∈ Set.range (nonZeroEmb α) := by
    rw [nonZeroEmb_def, Finset.range_orderEmbOfFin]; exact hk₀_nz
  have hae_ibp : ∀ᵐ w ∂(volume.restrict (simplexDelta N T)),
      (∫ t in Set.Ioo (simplexSliceLower r w) (simplexSliceUpper r T w),
        h_orig (Fin.insertNth r t w)) =
      (1 / (2 * Real.pi * Complex.I * lam * (ε k₀ : ℂ))) *
        (phase (fun k ↦ (Fin.insertNth (α := fun _ ↦ ℝ) r (simplexSliceLower r w) w)
            (k.cast hcardN)) *
            (F (extendVar α (fun k ↦ (Fin.insertNth (α := fun _ ↦ ℝ) r (simplexSliceLower r w) w)
              (k.cast hcardN))) : ℂ) -
          phase (fun k ↦ (Fin.insertNth (α := fun _ ↦ ℝ) r (simplexSliceUpper r T w) w)
            (k.cast hcardN)) *
            (F (extendVar α (fun k ↦ (Fin.insertNth (α := fun _ ↦ ℝ) r
              (simplexSliceUpper r T w) w) (k.cast hcardN))) : ℂ) +
          ∫ t in Set.Ioo (simplexSliceLower r w) (simplexSliceUpper r T w),
            h_deriv (Fin.insertNth r t w)) := by
    filter_upwards [ae_restrict_mem (measurableSet_simplexDelta N T), hd_fub.1] with w hw hd_int
    let a_pt := simplexSliceLower r w
    let b_pt := simplexSliceUpper r T w
    have hab : a_pt < b_pt := by
      have hw0 := (mem_simplexDelta_iff.mp hw).1
      have hwm := (mem_simplexDelta_iff.mp hw).2.2
      dsimp only [a_pt, b_pt]
      rw [simplexSliceLower_def, simplexSliceUpper_def, dite_eq_left hr_lt_N]
      split_ifs with hr0
      · exact hwm (Fin.mk_lt_mk.mpr (by omega))
      · exact hw0 ⟨r.1, hr_lt_N⟩
    have huIcc : Set.uIcc a_pt b_pt = Set.Icc a_pt b_pt := Set.uIcc_of_le hab.le
    let u₀ : Fin (2 * q) → ℝ :=
      extendVar α (fun k ↦ (Fin.insertNth (α := fun _ ↦ ℝ) r 0 w) (k.cast hcardN))
    have hext_upd : ∀ t : ℝ,
        extendVar α (fun k ↦ (Fin.insertNth (α := fun _ ↦ ℝ) r t w) (k.cast hcardN)) =
          Function.update u₀ k₀ t := fun t ↦ by
      ext i
      by_cases hi : i ∈ activePositions α
      · obtain ⟨k, rfl⟩ : i ∈ Set.range (activeEmb α) := by
          rw [activeEmb_def, Finset.range_orderEmbOfFin]; exact hi
        rw [extendVar_activeEmb]
        by_cases hkr : k = r.cast hcardN.symm
        · subst hkr; rw [hr_emb, Function.update_self]; simp
        · have hne_emb : activeEmb α k ≠ k₀ := fun h ↦
            hkr ((activeEmb α).injective (h.trans hr_emb.symm))
          rw [Function.update_of_ne hne_emb]
          dsimp only [u₀]; rw [extendVar_activeEmb]
          have hne_r : k.cast hcardN ≠ r := fun h ↦
            hkr (by ext; simpa using congrArg Fin.val h)
          obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne_r
          simp [← hj]
      · have hne : i ≠ k₀ := fun h ↦ hi (h ▸ hk₀_mem)
        rw [extendVar_of_notMem _ _ hi, Function.update_of_ne hne]
        dsimp only [u₀]; rw [extendVar_of_notMem _ _ hi]
    let c_osc : ℂ := ((2 * Real.pi * lam * (ε k₀ : ℝ) : ℝ) : ℂ) * Complex.I
    let ph₀ : ℂ := ((2 * Real.pi * lam *
      (∑ j : Fin N, (activeCoeffs α ((r.succAbove j).cast hcardN.symm) : ℝ) * w j) : ℝ) : ℂ) *
      Complex.I
    have hphase_eq : ∀ t : ℝ,
        phase (fun k ↦ (Fin.insertNth (α := fun _ ↦ ℝ) r t w) (k.cast hcardN)) =
          Complex.exp (-(c_osc * (t : ℂ) + ph₀)) := fun t ↦ by
      dsimp only [phase, c_osc, ph₀]; congr 1
      have hsum_split : (∑ k : Fin (activePositions α).card,
          (activeCoeffs α k : ℝ) * (Fin.insertNth (α := fun _ ↦ ℝ) r t w) (k.cast hcardN)) =
          (activeCoeffs α (r.cast hcardN.symm) : ℝ) * t +
            ∑ j : Fin N, (activeCoeffs α ((r.succAbove j).cast hcardN.symm) : ℝ) * w j := by
        have hreindex : (∑ k : Fin (activePositions α).card,
            (activeCoeffs α k : ℝ) * (Fin.insertNth (α := fun _ ↦ ℝ) r t w) (k.cast hcardN)) =
            ∑ k : Fin (N + 1), (activeCoeffs α (k.cast hcardN.symm) : ℝ) *
              (Fin.insertNth (α := fun _ ↦ ℝ) r t w) k := by
          rw [← Equiv.sum_comp (finCongr hcardN).symm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp
        rw [hreindex, Fin.sum_univ_succAbove _ r, Fin.insertNth_apply_same]
        simp_rw [Fin.insertNth_apply_succAbove]
      have hcoeff_r : activeCoeffs α (r.cast hcardN.symm) = ε k₀ := by
        rw [activeCoeffs_apply, hr_emb, hk₀_eq, Option.getD_some]
      rw [hsum_split, hcoeff_r]; push_cast; ring
    let u_fn : ℝ → ℂ := fun t ↦ Complex.exp (-(c_osc * (t : ℂ) + ph₀))
    let u'_fn : ℝ → ℂ := fun t ↦ -c_osc * u_fn t
    let v_fn : ℝ → ℂ := fun t ↦ (F (Function.update u₀ k₀ t) : ℂ)
    let v'_fn : ℝ → ℂ := fun t ↦ (partialDeriv k₀ F (Function.update u₀ k₀ t) : ℂ)
    have hu_deriv : ∀ t : ℝ, HasDerivAt u_fn (u'_fn t) t := fun t ↦ by
      have h0 : HasDerivAt (fun x : ℝ ↦ c_osc * (x : ℂ) + ph₀) c_osc t := by
        have h2 := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c_osc).add_const ph₀
        simpa using h2
      have h3 := h0.neg.cexp
      rw [mul_comm] at h3
      exact h3
    let G_red : (Fin (nonZeroPositions α).card → ℝ) → ℝ := fun s ↦
      iteratedPartialDeriv L (fun y ↦ Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a_vec y)) s
    have hF_eq_G : ∀ t : ℝ, F (Function.update u₀ k₀ t) =
        G_red (Function.update (restrictNonZero α u₀) p₀ t) := fun t ↦ by
      rw [← hext_upd t]; dsimp only [F, G_red, L, a_vec]
      rw [prefixFun_fbmGaussianExp_eq_iteratedPartialDeriv T hH0 m hm_le τ hε]
      congr 1; ext p; rw [restrictNonZero_apply, hext_upd t]
      by_cases hp : p = p₀
      · subst hp; rw [hp₀, Function.update_self, Function.update_self]
      · have hne : nonZeroEmb α p ≠ k₀ := fun h ↦ hp ((nonZeroEmb α).injective (h.trans hp₀.symm))
        rw [Function.update_of_ne hne, Function.update_of_ne hp, restrictNonZero_apply]
    have hv_cont : ContinuousOn v_fn (Set.uIcc a_pt b_pt) := by
      rw [huIcc]
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      have hcongr : Set.EqOn (fun t ↦ F (Function.update u₀ k₀ t))
          (fun t ↦ G_red (Function.update (restrictNonZero α u₀) p₀ t)) (Set.Icc a_pt b_pt) :=
        fun t _ ↦ hF_eq_G t
      refine ContinuousOn.congr (f := fun t ↦ G_red (Function.update (restrictNonZero α u₀) p₀ t))
        ?_ fun t ht ↦ hcongr ht
      by_cases hm0 : 0 < m
      · refine (continuousOn_iteratedPartialDeriv_fbmGaussianExp_slice hH0 a_vec pStar L
          hL_pStar).comp (Continuous.continuousOn (by fun_prop : Continuous fun t ↦
            Function.update (restrictNonZero α u₀) p₀ t)) fun t ht ↦ ?_
        have hs_eq : Function.update (restrictNonZero α u₀) p₀ t =
            restrictNonZero α (extendVar α
              (fun k ↦ (Fin.insertNth (α := fun _ ↦ ℝ) r t w) (k.cast hcardN))) := by
          ext p; rw [restrictNonZero_apply, hext_upd t]
          by_cases hp : p = p₀
          · subst hp; rw [hp₀, Function.update_self, Function.update_self]
          · have hne : nonZeroEmb α p ≠ k₀ := fun h ↦
              hp ((nonZeroEmb α).injective (h.trans hp₀.symm))
            rw [Function.update_of_ne hne, Function.update_of_ne hp, restrictNonZero_apply]
        rw [hs_eq]
        have hr0 : 0 < r.1 := hr_pos_iff.mpr hm0
        have hw_mem := mem_simplexDelta_iff.mp hw
        rw [Set.mem_inter_iff, mem_partialPositiveSimplex_iff]
        refine ⟨⟨fun p hp ↦ ?_, fun p q hp hpq ↦ ?_⟩,
          ⟨fun p ↦ ?_, fun p q hpq ↦ ?_⟩⟩
        · have hp_lt : (nonZeroEmb α p).1 < 2 * m - 1 := (hpStar_iff hm0 p).mp hp
          obtain ⟨kp, hkp⟩ : nonZeroEmb α p ∈ Set.range (activeEmb α) := by
            rw [activeEmb_def, Finset.range_orderEmbOfFin]
            exact nonZeroPositions_subset_activePositions α (nonZeroEmb_mem α p)
          have hkp_lt : (kp.cast hcardN : Fin (N + 1)) < ⟨r.1 - 1, by omega⟩ := by
            change kp.1 < r.1 - 1
            have hkp_lt' : kp < (⟨r.1 - 1, by omega⟩ : Fin (N + 1)).cast hcardN.symm := by
              rw [← (activeEmb α).lt_iff_lt, hkp, hr_prev_emb hr0 (by dsimp [k₀]; omega),
                Fin.lt_def]
              exact hp_lt
            exact Fin.lt_def.mp hkp_lt'
          have hkp_ne : kp.cast hcardN ≠ r := fun h ↦ by
            have := congrArg Fin.val h; have := Fin.lt_def.mp hkp_lt; dsimp at *; omega
          obtain ⟨jp, hjp⟩ := Fin.exists_succAbove_eq hkp_ne
          have hkp_eq : kp = (r.succAbove jp).cast hcardN.symm := by
            ext; simpa using congrArg Fin.val hjp.symm
          rw [restrictNonZero_apply, ← hkp, hkp_eq, extendVar_activeEmb]
          simpa using hw_mem.1 jp
        · have hp_lt : (nonZeroEmb α p).1 < 2 * m - 1 := (hpStar_iff hm0 p).mp hp
          obtain ⟨kp, hkp⟩ : nonZeroEmb α p ∈ Set.range (activeEmb α) := by
            rw [activeEmb_def, Finset.range_orderEmbOfFin]
            exact nonZeroPositions_subset_activePositions α (nonZeroEmb_mem α p)
          obtain ⟨kq, hkq⟩ : nonZeroEmb α q ∈ Set.range (activeEmb α) := by
            rw [activeEmb_def, Finset.range_orderEmbOfFin]
            exact nonZeroPositions_subset_activePositions α (nonZeroEmb_mem α q)
          have hkp_lt : (kp.cast hcardN : Fin (N + 1)) < ⟨r.1 - 1, by omega⟩ := by
            change kp.1 < r.1 - 1
            have hkp_lt' : kp < (⟨r.1 - 1, by omega⟩ : Fin (N + 1)).cast hcardN.symm := by
              rw [← (activeEmb α).lt_iff_lt, hkp, hr_prev_emb hr0 (by dsimp [k₀]; omega),
                Fin.lt_def]
              exact hp_lt
            exact Fin.lt_def.mp hkp_lt'
          have hkpq : kp < kq := by
            rw [← (activeEmb α).lt_iff_lt, hkp, hkq]; exact (nonZeroEmb α).strictMono hpq
          have hkp_ne : kp.cast hcardN ≠ r := fun h ↦ by
            have := congrArg Fin.val h; have := Fin.lt_def.mp hkp_lt; dsimp at *; omega
          obtain ⟨jp, hjp⟩ := Fin.exists_succAbove_eq hkp_ne
          have hjp_lt : jp.1 < r.1 - 1 := by
            have hsucc_lt : (r.succAbove jp).1 < r.1 - 1 := by
              simpa [hjp] using Fin.lt_def.mp hkp_lt
            by_contra hge; push Not at hge
            rcases lt_or_ge jp.1 r.1 with hjr | hrj
            · have hsucc := Fin.succAbove_of_castSucc_lt r jp (Fin.mk_lt_mk.mpr hjr)
              rw [hsucc, Fin.val_castSucc] at hsucc_lt; omega
            · have hsucc := Fin.succAbove_of_le_castSucc r jp (Fin.mk_le_mk.mpr hrj)
              rw [hsucc, Fin.val_succ] at hsucc_lt; omega
          have hkp_eq : kp = (r.succAbove jp).cast hcardN.symm := by
            ext; simpa using congrArg Fin.val hjp.symm
          rw [restrictNonZero_apply, restrictNonZero_apply, ← hkp, ← hkq, hkp_eq,
            extendVar_activeEmb]
          simp only [Fin.cast_cast, Fin.cast_eq_self, Fin.insertNth_apply_succAbove]
          by_cases hkqr : kq.cast hcardN = r
          · rw [show kq = (kq.cast hcardN).cast hcardN.symm by ext; rfl, hkqr, extendVar_activeEmb]
            simp only [Fin.cast_cast, Fin.cast_eq_self, Fin.insertNth_apply_same]
            have hlo_eq : a_pt = w ⟨r.1 - 1, by omega⟩ := by
              dsimp only [a_pt]; rw [simplexSliceLower_def]; simp only [hr0, ↓reduceDIte]
            exact (hw_mem.2.2 (Fin.mk_lt_mk.mpr hjp_lt)).trans_le (hlo_eq ▸ ht.1)
          · obtain ⟨jq, hjq⟩ := Fin.exists_succAbove_eq hkqr
            have hkq_eq : kq = (r.succAbove jq).cast hcardN.symm := by
              ext; simpa using congrArg Fin.val hjq.symm
            rw [hkq_eq, extendVar_activeEmb]
            simp only [Fin.cast_cast, Fin.cast_eq_self, Fin.insertNth_apply_succAbove]
            refine hw_mem.2.2 ?_
            have h1 : r.succAbove jp < r.succAbove jq := by
              rw [hjp, hjq, Fin.lt_def]; exact Fin.lt_def.mp hkpq
            exact Fin.succAbove_lt_succAbove_iff.mp h1
        · obtain ⟨kp, hkp⟩ : nonZeroEmb α p ∈ Set.range (activeEmb α) := by
            rw [activeEmb_def, Finset.range_orderEmbOfFin]
            exact nonZeroPositions_subset_activePositions α (nonZeroEmb_mem α p)
          rw [restrictNonZero_apply, ← hkp,
            show kp = (kp.cast hcardN).cast hcardN.symm by ext; rfl, extendVar_activeEmb]
          simp only [Fin.cast_cast, Fin.cast_eq_self]
          by_cases hkr : kp.cast hcardN = r
          · rw [hkr, Fin.insertNth_apply_same]
            have hlo0 : 0 ≤ a_pt := by
              dsimp only [a_pt]; rw [simplexSliceLower_def]
              split_ifs; exact (hw_mem.1 _).le
            exact hlo0.trans ht.1
          · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hkr
            rw [← hj, Fin.insertNth_apply_succAbove]; exact (hw_mem.1 j).le
        · obtain ⟨kp, hkp⟩ : nonZeroEmb α p ∈ Set.range (activeEmb α) := by
            rw [activeEmb_def, Finset.range_orderEmbOfFin]
            exact nonZeroPositions_subset_activePositions α (nonZeroEmb_mem α p)
          obtain ⟨kq, hkq⟩ : nonZeroEmb α q ∈ Set.range (activeEmb α) := by
            rw [activeEmb_def, Finset.range_orderEmbOfFin]
            exact nonZeroPositions_subset_activePositions α (nonZeroEmb_mem α q)
          rw [restrictNonZero_apply, restrictNonZero_apply, ← hkp, ← hkq,
            show kp = (kp.cast hcardN).cast hcardN.symm by ext; rfl,
            show kq = (kq.cast hcardN).cast hcardN.symm by ext; rfl,
            extendVar_activeEmb, extendVar_activeEmb]
          simp only [Fin.cast_cast, Fin.cast_eq_self]
          rcases eq_or_lt_of_le hpq with rfl | hlt
          · have hkeq : kp = kq := (activeEmb α).injective (hkp.trans hkq.symm)
            subst hkeq; exact le_rfl
          · have hkpq : kp.cast hcardN < kq.cast hcardN := by
              change kp.1 < kq.1
              rw [← Fin.lt_def, ← (activeEmb α).lt_iff_lt, hkp, hkq]
              exact (nonZeroEmb α).strictMono hlt
            by_cases hkp_r : kp.cast hcardN = r
            · have hkq_r : kq.cast hcardN ≠ r := fun h ↦ absurd (hkp_r.trans h.symm) hkpq.ne
              obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hkq_r
              rw [hkp_r, ← hj', Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
              have hrj : r.1 ≤ j'.1 := by
                by_contra hlt'; push Not at hlt'
                have heq := Fin.succAbove_of_castSucc_lt r j'
                  (Fin.mk_lt_mk.mpr hlt' : j'.castSucc < r)
                have hv_lt : r.1 < (kq.cast hcardN).1 := Fin.lt_def.mp (hkp_r ▸ hkpq)
                rw [heq] at hj'
                have hv := congrArg Fin.val hj'
                simp only [Fin.val_castSucc, Fin.val_cast] at hv hv_lt
                omega
              have hup_eq : b_pt = w ⟨r.1, hr_lt_N⟩ := by
                dsimp only [b_pt]; rw [simplexSliceUpper_def]; simp only [hr_lt_N, ↓reduceDIte]
              exact (ht.2.trans_eq hup_eq).trans (hw_mem.2.2.monotone (Fin.mk_le_mk.mpr hrj))
            · obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hkp_r
              by_cases hkq_r : kq.cast hcardN = r
              · rw [← hi', hkq_r, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
                have hir : i'.1 < r.1 := by
                  by_contra hge; push Not at hge
                  have heq := Fin.succAbove_of_le_castSucc r i'
                    (Fin.mk_le_mk.mpr hge : r ≤ i'.castSucc)
                  have hv_lt : (kp.cast hcardN).1 < r.1 := Fin.lt_def.mp (hkq_r ▸ hkpq)
                  rw [heq] at hi'
                  have hv := congrArg Fin.val hi'
                  simp only [Fin.val_succ, Fin.val_cast] at hv hv_lt
                  omega
                have hr0' : 0 < r.1 := by omega
                have hlo_eq : a_pt = w ⟨r.1 - 1, by omega⟩ := by
                  dsimp only [a_pt]; rw [simplexSliceLower_def]; simp only [hr0', ↓reduceDIte]
                exact (hw_mem.2.2.monotone (Fin.mk_le_mk.mpr (by omega))).trans
                  (hlo_eq ▸ ht.1)
              · obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hkq_r
                rw [← hi', ← hj', Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
                exact hw_mem.2.2.monotone
                  (Fin.succAbove_lt_succAbove_iff.mp (by rw [hi', hj']; exact hkpq)).le
      · have hm_eq : m = 0 := by omega
        subst hm_eq
        have hL_nil : L = [] := by
          dsimp only [L]; rw [prefixNonZeroDiffList_def]; simp
        have hG_eq : G_red = fun s ↦ Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a_vec s) := by
          ext s; simp [G_red, hL_nil]
        have hG_cont : Continuous G_red := by
          have hfbm_cont : Continuous (fbmVarKernel H a_vec) := by
            simp_rw [fbmVarKernel_def, ProbabilityTheory.fbmCov_def]
            refine Continuous.neg (continuous_finsetSum _ fun i _ ↦
              continuous_finsetSum _ fun j _ ↦ continuous_const.mul ?_)
            have hc : ∀ k : Fin (nonZeroPositions α).card,
                Continuous fun u : Fin (nonZeroPositions α).card → ℝ ↦
                  ((u k).toNNReal : ℝ) := fun k ↦
              NNReal.continuous_coe.comp (continuous_real_toNNReal.comp (continuous_apply k))
            have h2H : 0 ≤ 2 * H := by linarith
            exact continuous_const.mul ((Real.continuous_rpow_const h2H).comp (hc i) |>.add
              ((Real.continuous_rpow_const h2H).comp (hc j)) |>.sub
              ((Real.continuous_rpow_const h2H).comp ((hc j).sub (hc i)).abs))
          rw [hG_eq]
          exact Real.continuous_exp.comp (continuous_const.mul hfbm_cont)
        exact (hG_cont.comp (by fun_prop : Continuous fun t ↦
          Function.update (restrictNonZero α u₀) p₀ t)).continuousOn
    have hv_deriv : ∀ t ∈ Set.Ioo (min a_pt b_pt) (max a_pt b_pt),
        HasDerivAt v_fn (v'_fn t) t := fun t ht ↦ by
      rw [min_eq_left hab.le, max_eq_right hab.le] at ht
      have hu_mem : (fun k : Fin (activePositions α).card ↦
          (Fin.insertNth (α := fun _ ↦ ℝ) r t w) (k.cast hcardN)) ∈
          simplexDelta (activePositions α).card T := by
        have h1 := mem_simplexDelta_iff.mp ((insertNth_mem_simplexDelta_iff r w t).mpr ⟨hw, ht⟩)
        exact mem_simplexDelta_iff.mpr ⟨fun k ↦ h1.1 _, fun k ↦ h1.2.1 _, fun i j hij ↦ h1.2.2 hij⟩
      have hs_pos : Function.update (restrictNonZero α u₀) p₀ t ∈
          positiveSimplex (nonZeroPositions α).card := by
        have heq : Function.update (restrictNonZero α u₀) p₀ t =
            restrictNonZero α (extendVar α
              (fun k ↦ (Fin.insertNth (α := fun _ ↦ ℝ) r t w) (k.cast hcardN))) := by
          ext p; rw [restrictNonZero_apply, hext_upd t]
          by_cases hp : p = p₀
          · subst hp; rw [hp₀, Function.update_self, Function.update_self]
          · have hne : nonZeroEmb α p ≠ k₀ := fun h ↦
              hp ((nonZeroEmb α).injective (h.trans hp₀.symm))
            rw [Function.update_of_ne hne, Function.update_of_ne hp, restrictNonZero_apply]
        rw [heq]
        exact simplexDelta_subset_positiveSimplex
          (restrictNonZero_extendVar_mem_simplexDelta α hu_mem)
      have hG_cd : ContDiffOn ℝ ⊤ G_red (positiveSimplex (nonZeroPositions α).card) :=
        contDiffOn_iteratedPartialDeriv_of_isOpen (isOpen_positiveSimplex _)
          (contDiffOn_fbmGaussianExp H a_vec) L
      have hd1 := hasDerivAt_update_partialDeriv (isOpen_positiveSimplex _) hG_cd hs_pos p₀
      have hupd2 : ∀ x : ℝ, Function.update (Function.update (restrictNonZero α u₀) p₀ t) p₀ x =
          Function.update (restrictNonZero α u₀) p₀ x := fun x ↦ Function.update_idem _ _ _
      simp_rw [hupd2, Function.update_self] at hd1
      have hd_eq : partialDeriv p₀ G_red (Function.update (restrictNonZero α u₀) p₀ t) =
          partialDeriv k₀ F (Function.update u₀ k₀ t) := by
        rw [← hext_upd t, ← hF_snoc]
        have hL_snoc : prefixNonZeroDiffList (m + 1) hm1 τ' hε =
            (p₀.cast (by rw [hα_snoc])) :: L.map (Fin.cast (by rw [hα_snoc])) := by
          dsimp only [L]
          rw [prefixNonZeroDiffList_def, prefixNonZeroDiffList_def]
          have hrev : (List.finRange (m + 1)).reverse =
              Fin.last m :: (List.finRange m).reverse.map Fin.castSucc := by
            refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
            rcases i with _ | i
            · ext; simp
            · simp only [List.length_reverse, List.length_finRange] at hi
              simp [List.getElem_reverse, List.getElem_finRange]; omega
          rw [hrev, List.filterMap_cons]
          have hlast' : τ' (Fin.last m) = .deriv := Fin.snoc_last _ _
          simp only [hlast', ↓reduceDIte, List.filterMap_map]
          congr 1
          · apply (nonZeroEmb (prefixSigns (m + 1) hm1 τ' ε)).injective
            have h1 := nonZeroEmb_prefixNonZeroDiffIdx (m + 1) hm1 τ' hε (Fin.last m) hlast'
            rw [h1]
            have h2 : nonZeroEmb (prefixSigns (m + 1) hm1 τ' ε)
                (p₀.cast (by rw [hα_snoc])) = nonZeroEmb α p₀ := by
              generalize_proofs hp; revert hp; rw [hα_snoc]; intro _; rfl
            rw [h2, hp₀]; rfl
          · have hcast' : ∀ j : Fin m, τ' j.castSucc = τ j := fun j ↦ Fin.snoc_castSucc _ _ _
            rw [List.map_filterMap]
            refine List.filterMap_congr fun j _ ↦ ?_
            by_cases hτj : τ j = .deriv
            · have hτj' : τ' j.castSucc = .deriv := by rw [hcast' j, hτj]
              simp only [hτj', hτj, ↓reduceDIte, Function.comp_apply, Option.map_some,
                Option.some.injEq]
              apply (nonZeroEmb (prefixSigns (m + 1) hm1 τ' ε)).injective
              have h1 := nonZeroEmb_prefixNonZeroDiffIdx (m + 1) hm1 τ' hε j.castSucc hτj'
              have h2 : nonZeroEmb (prefixSigns (m + 1) hm1 τ' ε)
                  ((prefixNonZeroDiffIdx m hm_le τ hε j hτj).cast (by rw [hα_snoc])) =
                  nonZeroEmb α (prefixNonZeroDiffIdx m hm_le τ hε j hτj) := by
                generalize_proofs hp; revert hp; rw [hα_snoc]; intro _; rfl
              rw [h1, h2, nonZeroEmb_prefixNonZeroDiffIdx]; rfl
            · have hτj' : τ' j.castSucc ≠ .deriv := by rw [hcast' j]; exact hτj
              simp [hτj', hτj]
        rw [prefixFun_fbmGaussianExp_eq_iteratedPartialDeriv T hH0 (m + 1) hm1 τ' hε]
        have heq_s : restrictNonZero (prefixSigns (m + 1) hm1 τ' ε)
            (extendVar α (fun k ↦ (Fin.insertNth (α := fun _ ↦ ℝ) r t w) (k.cast hcardN))) =
            (Function.update (restrictNonZero α u₀) p₀ t) ∘
              (Fin.cast (by rw [hα_snoc])) := by
          ext q; rw [restrictNonZero_apply, hext_upd t]
          have hq_emb : nonZeroEmb (prefixSigns (m + 1) hm1 τ' ε) q =
              nonZeroEmb α (q.cast (by rw [hα_snoc])) := by
            generalize_proofs hp; revert q hp; rw [hα_snoc]; intro q _; rfl
          rw [hq_emb]
          by_cases hqp : q.cast (by rw [hα_snoc]) = p₀
          · rw [hqp, hp₀, Function.update_self]; simp [hqp]
          · have hne : nonZeroEmb α (q.cast (by rw [hα_snoc])) ≠ k₀ := fun h ↦
              hqp ((nonZeroEmb α).injective (h.trans hp₀.symm))
            rw [Function.update_of_ne hne]; simp [hqp]
        have ha_eq : (fun i ↦ (nonZeroCoeffs (prefixSigns (m + 1) hm1 τ' ε) i : ℝ)) =
            a_vec ∘ (Fin.cast (by rw [hα_snoc])) := by
          generalize_proofs hp; revert hp; rw [hα_snoc]; intro _; rfl
        rw [hL_snoc, heq_s, ha_eq]
        generalize_proofs h1 h2 h3 h4
        revert h1 h2 h3 h4; rw [hα_snoc]; intro _ _ _ _
        simp [G_red, iteratedPartialDeriv_cons]; rfl
      have hcd_real : HasDerivAt (fun x : ℝ ↦ (F (Function.update u₀ k₀ x) : ℂ))
          (v'_fn t) t := by
        have hd_c := hd1.ofReal_comp
        rw [hd_eq] at hd_c
        exact hd_c.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
          simp [hF_eq_G x])
      exact hcd_real
    have hu'_int : IntervalIntegrable u'_fn volume a_pt b_pt := by
      have hcont : Continuous u'_fn := by dsimp only [u'_fn, u_fn]; fun_prop
      exact hcont.intervalIntegrable a_pt b_pt
    have hv'_int : IntervalIntegrable v'_fn volume a_pt b_pt := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
      have hnorm_eq : ∀ t ∈ Set.Ioo a_pt b_pt,
          ‖h_deriv (Fin.insertNth r t w)‖ = ‖v'_fn t‖ := fun t _ ↦ by
        dsimp only [h_deriv, v'_fn]; rw [norm_mul, hphase_norm, one_mul, hext_upd t]
      have hv_norm : IntegrableOn (fun t ↦ ‖v'_fn t‖) (Set.Ioo a_pt b_pt) volume :=
        IntegrableOn.congr_fun hd_int.norm hnorm_eq measurableSet_Ioo
      have hv_meas : AEStronglyMeasurable v'_fn (volume.restrict (Set.Ioo a_pt b_pt)) := by
        have hcont_d : ContinuousOn
            (fun t ↦ (partialDeriv p₀ G_red (Function.update (restrictNonZero α u₀) p₀ t) : ℂ))
            (Set.Ioo a_pt b_pt) := by
          refine Complex.continuous_ofReal.comp_continuousOn ?_
          refine (contDiffOn_partialDeriv_of_isOpen (isOpen_positiveSimplex _)
            (contDiffOn_iteratedPartialDeriv_of_isOpen (isOpen_positiveSimplex _)
              (contDiffOn_fbmGaussianExp H a_vec) L) p₀).continuousOn.comp
            (Continuous.continuousOn (by fun_prop : Continuous fun t ↦
              Function.update (restrictNonZero α u₀) p₀ t)) fun t ht ↦ ?_
          have hu_mem : (fun k : Fin (activePositions α).card ↦
              (Fin.insertNth (α := fun _ ↦ ℝ) r t w) (k.cast hcardN)) ∈
              simplexDelta (activePositions α).card T := by
            have h1 := mem_simplexDelta_iff.mp ((insertNth_mem_simplexDelta_iff r w t).mpr ⟨hw, ht⟩)
            exact mem_simplexDelta_iff.mpr
              ⟨fun k ↦ h1.1 _, fun k ↦ h1.2.1 _, fun i j hij ↦ h1.2.2 hij⟩
          have heq : Function.update (restrictNonZero α u₀) p₀ t =
              restrictNonZero α (extendVar α
                (fun k ↦ (Fin.insertNth (α := fun _ ↦ ℝ) r t w) (k.cast hcardN))) := by
            ext p; rw [restrictNonZero_apply, hext_upd t]
            by_cases hp : p = p₀
            · subst hp; rw [hp₀, Function.update_self, Function.update_self]
            · have hne : nonZeroEmb α p ≠ k₀ := fun h ↦
                hp ((nonZeroEmb α).injective (h.trans hp₀.symm))
              rw [Function.update_of_ne hne, Function.update_of_ne hp, restrictNonZero_apply]
          rw [heq]
          exact simplexDelta_subset_positiveSimplex
            (restrictNonZero_extendVar_mem_simplexDelta α hu_mem)
        have heq_on : Set.EqOn v'_fn
            (fun t ↦ (partialDeriv p₀ G_red (Function.update (restrictNonZero α u₀) p₀ t) : ℂ))
            (Set.Ioo a_pt b_pt) := fun t ht ↦ by
          have h1 := hv_deriv t (by rwa [min_eq_left hab.le, max_eq_right hab.le])
          have hG_cd : ContDiffOn ℝ ⊤ G_red (positiveSimplex (nonZeroPositions α).card) :=
            contDiffOn_iteratedPartialDeriv_of_isOpen (isOpen_positiveSimplex _)
              (contDiffOn_fbmGaussianExp H a_vec) L
          have hu_mem : (fun k : Fin (activePositions α).card ↦
              (Fin.insertNth (α := fun _ ↦ ℝ) r t w) (k.cast hcardN)) ∈
              simplexDelta (activePositions α).card T := by
            have hmem := mem_simplexDelta_iff.mp
              ((insertNth_mem_simplexDelta_iff r w t).mpr ⟨hw, ht⟩)
            exact mem_simplexDelta_iff.mpr
              ⟨fun k ↦ hmem.1 _, fun k ↦ hmem.2.1 _, fun i j hij ↦ hmem.2.2 hij⟩
          have hs_pos : Function.update (restrictNonZero α u₀) p₀ t ∈
              positiveSimplex (nonZeroPositions α).card := by
            have heq : Function.update (restrictNonZero α u₀) p₀ t =
                restrictNonZero α (extendVar α
                  (fun k ↦ (Fin.insertNth (α := fun _ ↦ ℝ) r t w) (k.cast hcardN))) := by
              ext p; rw [restrictNonZero_apply, hext_upd t]
              by_cases hp : p = p₀
              · subst hp; rw [hp₀, Function.update_self, Function.update_self]
              · have hne : nonZeroEmb α p ≠ k₀ := fun h ↦
                  hp ((nonZeroEmb α).injective (h.trans hp₀.symm))
                rw [Function.update_of_ne hne, Function.update_of_ne hp, restrictNonZero_apply]
            rw [heq]
            exact simplexDelta_subset_positiveSimplex
              (restrictNonZero_extendVar_mem_simplexDelta α hu_mem)
          have hd1 := hasDerivAt_update_partialDeriv (isOpen_positiveSimplex _) hG_cd hs_pos p₀
          have hupd2 : ∀ x : ℝ,
              Function.update (Function.update (restrictNonZero α u₀) p₀ t) p₀ x =
                Function.update (restrictNonZero α u₀) p₀ x := fun x ↦ Function.update_idem _ _ _
          simp_rw [hupd2, Function.update_self] at hd1
          have hd2 : HasDerivAt v_fn
              (partialDeriv p₀ G_red (Function.update (restrictNonZero α u₀) p₀ t) : ℂ) t :=
            hd1.ofReal_comp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
              dsimp only [v_fn]; rw [hF_eq_G x])
          exact h1.unique hd2
        exact (hcont_d.aestronglyMeasurable measurableSet_Ioo).congr
          ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun t ht ↦
            (heq_on ht).symm))
      exact hv_norm.mono' hv_meas (Filter.Eventually.of_forall fun t ↦ by simp)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (by dsimp only [u_fn]; fun_prop : ContinuousOn u_fn (Set.uIcc a_pt b_pt))
      hv_cont (fun t _ ↦ hu_deriv t) hv_deriv hu'_int hv'_int
    have h_orig_eq : (∫ t in Set.Ioo a_pt b_pt, h_orig (Fin.insertNth r t w)) =
        ∫ t in a_pt..b_pt, u_fn t * v_fn t := by
      rw [intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      dsimp only [h_orig, u_fn, v_fn]; rw [hphase_eq t, hext_upd t]
    have h_deriv_eq : (∫ t in Set.Ioo a_pt b_pt, h_deriv (Fin.insertNth r t w)) =
        ∫ t in a_pt..b_pt, u_fn t * v'_fn t := by
      rw [intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      dsimp only [h_deriv, u_fn, v'_fn]; rw [hphase_eq t, hext_upd t]
    have h_pull : (∫ t in a_pt..b_pt, u'_fn t * v_fn t) =
        -c_osc * ∫ t in a_pt..b_pt, u_fn t * v_fn t := by
      have hmul : (fun t ↦ u'_fn t * v_fn t) = fun t ↦ -c_osc * (u_fn t * v_fn t) :=
        funext fun t ↦ by dsimp only [u'_fn]; ring
      rw [hmul, intervalIntegral.integral_const_mul]
    have hc_ne : c_osc ≠ 0 := by
      dsimp only [c_osc]
      have hε_ne : (ε k₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (rademacherSet_ne_zero hε k₀)
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero
        (mul_ne_zero two_ne_zero Real.pi_ne_zero) hlam) hε_ne)) Complex.I_ne_zero
    have hc_eq : (1 / (2 * Real.pi * Complex.I * lam * (ε k₀ : ℂ))) = c_osc⁻¹ := by
      dsimp only [c_osc]; push_cast; field_simp
    have hsolve : ∫ t in a_pt..b_pt, u_fn t * v_fn t =
        c_osc⁻¹ * (u_fn a_pt * v_fn a_pt - u_fn b_pt * v_fn b_pt +
          ∫ t in a_pt..b_pt, u_fn t * v'_fn t) := by
      rw [h_pull] at hibp
      have h1 : c_osc * ∫ t in a_pt..b_pt, u_fn t * v_fn t =
          u_fn a_pt * v_fn a_pt - u_fn b_pt * v_fn b_pt +
            ∫ t in a_pt..b_pt, u_fn t * v'_fn t := by
        linear_combination -hibp
      calc ∫ t in a_pt..b_pt, u_fn t * v_fn t
          = c_osc⁻¹ * (c_osc * ∫ t in a_pt..b_pt, u_fn t * v_fn t) := by
            rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
        _ = _ := by rw [h1]
    rw [h_orig_eq, h_deriv_eq, hc_eq, hsolve]
    congr 1; congr 1
    · congr 1
      · dsimp only [u_fn, v_fn]; rw [← hphase_eq a_pt, ← hext_upd a_pt]
      · dsimp only [u_fn, v_fn]; rw [← hphase_eq b_pt, ← hext_upd b_pt]
  let τMinus : SigmaChoice (m + 1) := Fin.snoc τ .phiMinus
  let τPlus : SigmaChoice (m + 1) := Fin.snoc τ .phiPlus
  have hα_minus : prefixSigns (m + 1) hm1 τMinus ε = phiMinusSign k₀ α := by
    rw [prefixSigns_succ m hm1 τMinus ε]
    have hcast : (fun j : Fin m ↦ τMinus j.castSucc) = τ := funext fun j ↦ Fin.snoc_castSucc _ _ _
    have hlast : τMinus (Fin.last m) = .phiMinus := Fin.snoc_last _ _
    simp only [hcast, hlast]; rfl
  have hF_minus : prefixFun T (m + 1) hm1 τMinus (fbmGaussianExp H (fun i ↦ some (ε i))) =
      phiMinusFun k₀ F := by
    rw [prefixFun_succ T m hm1 τMinus (fbmGaussianExp H (fun i ↦ some (ε i)))]
    have hcast : (fun j : Fin m ↦ τMinus j.castSucc) = τ := funext fun j ↦ Fin.snoc_castSucc _ _ _
    have hlast : τMinus (Fin.last m) = .phiMinus := Fin.snoc_last _ _
    simp only [hcast, hlast]; rfl
  have hα_plus : prefixSigns (m + 1) hm1 τPlus ε = phiPlusSign k₀ α := by
    rw [prefixSigns_succ m hm1 τPlus ε]
    have hcast : (fun j : Fin m ↦ τPlus j.castSucc) = τ := funext fun j ↦ Fin.snoc_castSucc _ _ _
    have hlast : τPlus (Fin.last m) = .phiPlus := Fin.snoc_last _ _
    simp only [hcast, hlast]; rfl
  have hF_plus : prefixFun T (m + 1) hm1 τPlus (fbmGaussianExp H (fun i ↦ some (ε i))) =
      phiPlusFun T k₀ F := by
    rw [prefixFun_succ T m hm1 τPlus (fbmGaussianExp H (fun i ↦ some (ε i)))]
    have hcast : (fun j : Fin m ↦ τPlus j.castSucc) = τ := funext fun j ↦ Fin.snoc_castSucc _ _ _
    have hlast : τPlus (Fin.last m) = .phiPlus := Fin.snoc_last _ _
    simp only [hcast, hlast]; rfl
  have hminus_emb : ∀ j : Fin N,
      activeEmb (phiMinusSign k₀ α) (j.cast hcard_minus.symm) =
        activeEmb α ((r.succAbove j).cast hcardN.symm) :=
    activeEmb_erase_eq r hcardN hcard_minus
      (by rw [hr_emb]; exact activePositions_phiMinusSign k₀ α hk₀_some hprev_some)
  have hplus_emb : ∀ j : Fin N,
      activeEmb (phiPlusSign k₀ α) (j.cast hcard_plus.symm) =
        activeEmb α ((r.succAbove j).cast hcardN.symm) :=
    activeEmb_erase_eq r hcardN hcard_plus
      (by rw [hr_emb]; exact activePositions_phiPlusSign k₀ α hk₀_some hnext_some)
  have hminus_ext : ∀ (w : Fin N → ℝ) (i : Fin (2 * q)), i ≠ k₀ →
      extendVar (phiMinusSign k₀ α) (fun j ↦ w (j.cast hcard_minus)) i =
        extendVar α (fun k ↦ (Fin.insertNth (α := fun _ ↦ ℝ) r
          (simplexSliceLower r w) w) (k.cast hcardN)) i := by
    intro w i hik
    by_cases hi_mem : i ∈ activePositions (phiMinusSign k₀ α)
    · obtain ⟨j₀, rfl⟩ : i ∈ Set.range (activeEmb (phiMinusSign k₀ α)) := by
        rw [activeEmb_def, Finset.range_orderEmbOfFin]; exact hi_mem
      have hj₀ := hminus_emb (j₀.cast hcard_minus)
      have hj₀' : activeEmb (phiMinusSign k₀ α) j₀ =
          activeEmb α ((r.succAbove (j₀.cast hcard_minus)).cast hcardN.symm) := by
        simpa using hj₀
      rw [extendVar_activeEmb, hj₀', extendVar_activeEmb]; simp
    · rw [extendVar_of_notMem _ _ hi_mem]
      have hi_not : i ∉ activePositions α := fun hi ↦
        hi_mem ((activePositions_phiMinusSign k₀ α hk₀_some hprev_some).symm ▸
          Finset.mem_erase.mpr ⟨hik, hi⟩)
      rw [extendVar_of_notMem _ _ hi_not]
  have hminus_ext_fn : ∀ w : Fin N → ℝ,
      extendVar α (fun k ↦ (Fin.insertNth (α := fun _ ↦ ℝ) r
        (simplexSliceLower r w) w) (k.cast hcardN)) =
        Function.update (extendVar (phiMinusSign k₀ α) (fun j ↦ w (j.cast hcard_minus))) k₀
          (simplexSliceLower r w) := fun w ↦ by
    ext i; by_cases hik : i = k₀
    · rw [hik, Function.update_self, ← hr_emb, extendVar_activeEmb]
      simp [Fin.insertNth_apply_same]
    · rw [Function.update_of_ne hik, hminus_ext w i hik]
  have hminus_val : ∀ w : Fin N → ℝ,
      F (extendVar α (fun k ↦ (Fin.insertNth (α := fun _ ↦ ℝ) r
        (simplexSliceLower r w) w) (k.cast hcardN))) =
        phiMinusFun k₀ F (extendVar (phiMinusSign k₀ α) (fun j ↦ w (j.cast hcard_minus))) :=
    fun w ↦ by
      rw [hminus_ext_fn w]
      by_cases hk0 : 0 < k₀.1
      · have hr0 : 0 < r.1 := hr_pos_iff.mpr (by dsimp [k₀] at hk0; omega)
        have hprev_val :
            extendVar (phiMinusSign k₀ α) (fun j ↦ w (j.cast hcard_minus)) ⟨k₀.1 - 1, by omega⟩ =
              simplexSliceLower r w := by
          have hr_prev := hr_prev_emb hr0 hk0
          have hne_prev : (⟨r.1 - 1, by omega⟩ : Fin (N + 1)) ≠ r := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          obtain ⟨j_prev, hj_prev⟩ := Fin.exists_succAbove_eq hne_prev
          have hj_emb : activeEmb (phiMinusSign k₀ α) (j_prev.cast hcard_minus.symm) =
              ⟨k₀.1 - 1, by omega⟩ := by
            rw [hminus_emb j_prev, hj_prev, hr_prev]
          rw [← hj_emb, extendVar_activeEmb]
          have hsucc := Fin.succAbove_of_castSucc_lt r j_prev
            (by
              by_contra hle; push Not at hle
              have := Fin.succAbove_of_le_castSucc r j_prev hle
              rw [this] at hj_prev
              have hv := congrArg Fin.val hj_prev
              have hle' := Fin.le_def.mp hle
              simp only [Fin.val_succ, Fin.val_castSucc] at hv hle'; omega : j_prev.castSucc < r)
          rw [hsucc] at hj_prev
          have hj_eq : j_prev = ⟨r.1 - 1, by omega⟩ := Fin.ext (by
            have hv := congrArg Fin.val hj_prev; simp only [Fin.val_castSucc] at hv; exact hv)
          simp [simplexSliceLower_def, hr0, hj_eq]
        rw [phiMinusFun_apply_pos hk0, hprev_val]
      · have hk_eq0 : k₀.1 = 0 := Nat.eq_zero_of_not_pos hk0
        have hr0 : ¬ 0 < r.1 := by rw [hr_pos_iff]; dsimp [k₀] at hk_eq0; omega
        rw [phiMinusFun_apply_zero hk_eq0]; simp [simplexSliceLower_def, hr0]
  have hminus_phase : ∀ w : Fin N → ℝ,
      phase (fun k ↦ (Fin.insertNth (α := fun _ ↦ ℝ) r
        (simplexSliceLower r w) w) (k.cast hcardN)) =
        Complex.exp (-((2 * Real.pi * lam * (∑ j : Fin (activePositions (phiMinusSign k₀ α)).card,
          (activeCoeffs (phiMinusSign k₀ α) j : ℝ) * w (j.cast hcard_minus)) : ℝ) : ℂ) *
            Complex.I) := fun w ↦ by
    dsimp only [phase]; congr 5
    rw [sum_activeCoeffs_mul_eq, sum_activeCoeffs_mul_eq]
    by_cases hk0 : 0 < k₀.1
    · have hr0 : 0 < r.1 := hr_pos_iff.mpr (by dsimp [k₀] at hk0; omega)
      let kPrev : Fin (2 * q) := ⟨k₀.1 - 1, by omega⟩
      have hne : k₀ ≠ kPrev := fun h ↦ by simp [kPrev, Fin.ext_iff] at h; omega
      have hkeep : ((phiMinusSign k₀ α kPrev).getD 0 : ℝ) =
          ((α kPrev).getD 0 : ℝ) + ((α k₀).getD 0 : ℝ) := by
        rw [phiMinusSign_prev hk0]
        obtain ⟨z₁, hz₁⟩ := Option.isSome_iff_exists.mp (hprev_some hk0)
        rw [hz₁, hk₀_eq]; simp [Option.map₂]
      have hzero : ((phiMinusSign k₀ α k₀).getD 0 : ℝ) = 0 := by simp [phiMinusSign_self]
      have hev_prev : extendVar (phiMinusSign k₀ α) (fun j ↦ w (j.cast hcard_minus)) kPrev =
          simplexSliceLower r w := by
        have hr_prev := hr_prev_emb hr0 hk0
        have hne_prev : (⟨r.1 - 1, by omega⟩ : Fin (N + 1)) ≠ r := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        obtain ⟨j_prev, hj_prev⟩ := Fin.exists_succAbove_eq hne_prev
        have hj_emb : activeEmb (phiMinusSign k₀ α) (j_prev.cast hcard_minus.symm) = kPrev := by
          rw [hminus_emb j_prev, hj_prev, hr_prev]
        rw [← hj_emb, extendVar_activeEmb]
        have hsucc := Fin.succAbove_of_castSucc_lt r j_prev
          (by
            by_contra hle; push Not at hle
            have := Fin.succAbove_of_le_castSucc r j_prev hle
            rw [this] at hj_prev
            have hv := congrArg Fin.val hj_prev
            have hle' := Fin.le_def.mp hle
            simp only [Fin.val_succ, Fin.val_castSucc] at hv hle'; omega : j_prev.castSucc < r)
        rw [hsucc] at hj_prev
        have hj_eq : j_prev = ⟨r.1 - 1, by omega⟩ := Fin.ext (by
          have hv := congrArg Fin.val hj_prev; simp only [Fin.val_castSucc] at hv; exact hv)
        simp [simplexSliceLower_def, hr0, hj_eq]
      have h_orig_prev : extendVar α
          (fun k ↦ (Fin.insertNth (α := fun _ ↦ ℝ) r
            (simplexSliceLower r w) w) (k.cast hcardN)) kPrev =
          simplexSliceLower r w := by
        rw [hminus_ext_fn w, Function.update_of_ne hne.symm, hev_prev]
      have h_orig_k0 : extendVar α
          (fun k ↦ (Fin.insertNth (α := fun _ ↦ ℝ) r
            (simplexSliceLower r w) w) (k.cast hcardN)) k₀ =
          simplexSliceLower r w := by
        rw [hminus_ext_fn w, Function.update_self]
      refine sum_collapse_pair _ hne _ ?_ (by rw [hzero, zero_mul]) fun i hik0 hiprev ↦ ?_
      · rw [hkeep, hev_prev, h_orig_prev, h_orig_k0]; ring
      · rw [phiMinusSign_of_ne α hik0 (fun _ ↦ hiprev), hminus_ext_fn w,
          Function.update_of_ne hik0]
    · have hk_eq0 : k₀.1 = 0 := Nat.eq_zero_of_not_pos hk0
      have hr0 : ¬ 0 < r.1 := by rw [hr_pos_iff]; dsimp [k₀] at hk_eq0; omega
      have hlo0 : simplexSliceLower r w = 0 := by simp [simplexSliceLower_def, hr0]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hik : i = k₀
      · rw [hik, hminus_ext_fn w, Function.update_self, hlo0, phiMinusSign_self]; simp
      · rw [phiMinusSign_of_ne α hik (fun h ↦ absurd h hk0), hminus_ext_fn w,
          Function.update_of_ne hik]
  have hplus_ext : ∀ (w : Fin N → ℝ) (i : Fin (2 * q)), i ≠ k₀ →
      extendVar (phiPlusSign k₀ α) (fun j ↦ w (j.cast hcard_plus)) i =
        extendVar α (fun k ↦ (Fin.insertNth (α := fun _ ↦ ℝ) r
          (simplexSliceUpper r T w) w) (k.cast hcardN)) i := by
    intro w i hik
    by_cases hi_mem : i ∈ activePositions (phiPlusSign k₀ α)
    · obtain ⟨j₀, rfl⟩ : i ∈ Set.range (activeEmb (phiPlusSign k₀ α)) := by
        rw [activeEmb_def, Finset.range_orderEmbOfFin]; exact hi_mem
      have hj₀ := hplus_emb (j₀.cast hcard_plus)
      have hj₀' : activeEmb (phiPlusSign k₀ α) j₀ =
          activeEmb α ((r.succAbove (j₀.cast hcard_plus)).cast hcardN.symm) := by
        simpa using hj₀
      rw [extendVar_activeEmb, hj₀', extendVar_activeEmb]; simp
    · rw [extendVar_of_notMem _ _ hi_mem]
      have hi_not : i ∉ activePositions α := fun hi ↦
        hi_mem ((activePositions_phiPlusSign k₀ α hk₀_some hnext_some).symm ▸
          Finset.mem_erase.mpr ⟨hik, hi⟩)
      rw [extendVar_of_notMem _ _ hi_not]
  have hplus_ext_fn : ∀ w : Fin N → ℝ,
      extendVar α (fun k ↦ (Fin.insertNth (α := fun _ ↦ ℝ) r
        (simplexSliceUpper r T w) w) (k.cast hcardN)) =
        Function.update (extendVar (phiPlusSign k₀ α) (fun j ↦ w (j.cast hcard_plus))) k₀
          (simplexSliceUpper r T w) := fun w ↦ by
    ext i; by_cases hik : i = k₀
    · rw [hik, Function.update_self, ← hr_emb, extendVar_activeEmb]
      simp [Fin.insertNth_apply_same]
    · rw [Function.update_of_ne hik, hplus_ext w i hik]
  have hplus_val : ∀ w : Fin N → ℝ,
      F (extendVar α (fun k ↦ (Fin.insertNth (α := fun _ ↦ ℝ) r
        (simplexSliceUpper r T w) w) (k.cast hcardN))) =
        phiPlusFun T k₀ F (extendVar (phiPlusSign k₀ α) (fun j ↦ w (j.cast hcard_plus))) :=
    fun w ↦ by
      rw [hplus_ext_fn w]
      have hkn : k₀.1 + 1 < 2 * q := by dsimp [k₀]; omega
      have hnext_val :
          extendVar (phiPlusSign k₀ α) (fun j ↦ w (j.cast hcard_plus)) ⟨k₀.1 + 1, hkn⟩ =
            simplexSliceUpper r T w := by
        have hne_next : (⟨r.1 + 1, by omega⟩ : Fin (N + 1)) ≠ r := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        obtain ⟨j_next, hj_next⟩ := Fin.exists_succAbove_eq hne_next
        have hj_emb : activeEmb (phiPlusSign k₀ α) (j_next.cast hcard_plus.symm) =
            ⟨k₀.1 + 1, hkn⟩ := by
          rw [hplus_emb j_next, hj_next, hr_next_emb]
        rw [← hj_emb, extendVar_activeEmb]
        have hsucc := Fin.succAbove_of_le_castSucc r j_next
          (by
            by_contra hlt; push Not at hlt
            have := Fin.succAbove_of_castSucc_lt r j_next hlt
            rw [this] at hj_next
            have hv := congrArg Fin.val hj_next
            have hlt' := Fin.lt_def.mp hlt
            simp only [Fin.val_castSucc] at hv hlt'; omega : r ≤ j_next.castSucc)
        rw [hsucc] at hj_next
        have hj_eq : j_next = ⟨r.1, hr_lt_N⟩ := Fin.ext (by
          have hv := congrArg Fin.val hj_next; simp only [Fin.val_succ] at hv; dsimp at hv ⊢; omega)
        simp [simplexSliceUpper_def, hr_lt_N, hj_eq]
      rw [phiPlusFun_apply_lt T hkn, hnext_val]
  have hplus_phase : ∀ w : Fin N → ℝ,
      phase (fun k ↦ (Fin.insertNth (α := fun _ ↦ ℝ) r
        (simplexSliceUpper r T w) w) (k.cast hcardN)) =
        Complex.exp (-((2 * Real.pi * lam * (∑ j : Fin (activePositions (phiPlusSign k₀ α)).card,
          (activeCoeffs (phiPlusSign k₀ α) j : ℝ) * w (j.cast hcard_plus)) : ℝ) : ℂ) *
            Complex.I) := fun w ↦ by
    dsimp only [phase]; congr 5
    rw [sum_activeCoeffs_mul_eq, sum_activeCoeffs_mul_eq]
    have hkn : k₀.1 + 1 < 2 * q := by dsimp [k₀]; omega
    let kNext : Fin (2 * q) := ⟨k₀.1 + 1, hkn⟩
    have hne : k₀ ≠ kNext := fun h ↦ by simp [kNext, Fin.ext_iff] at h
    have hkeep : ((phiPlusSign k₀ α kNext).getD 0 : ℝ) =
        ((α kNext).getD 0 : ℝ) + ((α k₀).getD 0 : ℝ) := by
      rw [phiPlusSign_next hkn]
      obtain ⟨z₁, hz₁⟩ := Option.isSome_iff_exists.mp (hnext_some hkn)
      rw [hz₁, hk₀_eq]; simp [Option.map₂]
    have hzero : ((phiPlusSign k₀ α k₀).getD 0 : ℝ) = 0 := by simp [phiPlusSign_self]
    have hev_next : extendVar (phiPlusSign k₀ α) (fun j ↦ w (j.cast hcard_plus)) kNext =
        simplexSliceUpper r T w := by
      have hne_next : (⟨r.1 + 1, by omega⟩ : Fin (N + 1)) ≠ r := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      obtain ⟨j_next, hj_next⟩ := Fin.exists_succAbove_eq hne_next
      have hj_emb : activeEmb (phiPlusSign k₀ α) (j_next.cast hcard_plus.symm) = kNext := by
        rw [hplus_emb j_next, hj_next, hr_next_emb]
      rw [← hj_emb, extendVar_activeEmb]
      have hsucc := Fin.succAbove_of_le_castSucc r j_next
        (by
          by_contra hlt; push Not at hlt
          have := Fin.succAbove_of_castSucc_lt r j_next hlt
          rw [this] at hj_next
          have hv := congrArg Fin.val hj_next
          have hlt' := Fin.lt_def.mp hlt
          simp only [Fin.val_castSucc] at hv hlt'; omega : r ≤ j_next.castSucc)
      rw [hsucc] at hj_next
      have hj_eq : j_next = ⟨r.1, hr_lt_N⟩ := Fin.ext (by
        have hv := congrArg Fin.val hj_next; simp only [Fin.val_succ] at hv; dsimp at hv ⊢; omega)
      simp [simplexSliceUpper_def, hr_lt_N, hj_eq]
    have h_orig_next : extendVar α
        (fun k ↦ (Fin.insertNth (α := fun _ ↦ ℝ) r
          (simplexSliceUpper r T w) w) (k.cast hcardN)) kNext =
        simplexSliceUpper r T w := by
      rw [hplus_ext_fn w, Function.update_of_ne hne.symm, hev_next]
    have h_orig_k0 : extendVar α
        (fun k ↦ (Fin.insertNth (α := fun _ ↦ ℝ) r
          (simplexSliceUpper r T w) w) (k.cast hcardN)) k₀ =
        simplexSliceUpper r T w := by
      rw [hplus_ext_fn w, Function.update_self]
    refine sum_collapse_pair _ hne _ ?_ (by rw [hzero, zero_mul]) fun i hik0 hinext ↦ ?_
    · rw [hkeep, hev_next, h_orig_next, h_orig_k0]; ring
    · rw [phiPlusSign_of_ne α hik0 (fun _ ↦ hinext), hplus_ext_fn w,
        Function.update_of_ne hik0]
  let gMinus : (Fin N → ℝ) → ℂ := fun w ↦
    Complex.exp (-((2 * Real.pi * lam * (∑ j : Fin (activePositions (phiMinusSign k₀ α)).card,
      (activeCoeffs (phiMinusSign k₀ α) j : ℝ) * w (j.cast hcard_minus)) : ℝ) : ℂ) *
        Complex.I) *
      (phiMinusFun k₀ F (extendVar (phiMinusSign k₀ α) (fun j ↦ w (j.cast hcard_minus))) : ℂ)
  let gPlus : (Fin N → ℝ) → ℂ := fun w ↦
    Complex.exp (-((2 * Real.pi * lam * (∑ j : Fin (activePositions (phiPlusSign k₀ α)).card,
      (activeCoeffs (phiPlusSign k₀ α) j : ℝ) * w (j.cast hcard_plus)) : ℝ) : ℂ) *
        Complex.I) *
      (phiPlusFun T k₀ F (extendVar (phiPlusSign k₀ α) (fun j ↦ w (j.cast hcard_plus))) : ℂ)
  let gDeriv : (Fin N → ℝ) → ℂ := fun w ↦
    ∫ t in Set.Ioo (simplexSliceLower r w) (simplexSliceUpper r T w), h_deriv (Fin.insertNth r t w)
  have hgMinus_int : IntegrableOn gMinus (simplexDelta N T) volume := by
    have h_raw := integrableOn_simplexDelta_prefixFun hH0 hH1 hT hm1 τMinus hε
    rw [hα_minus, hF_minus] at h_raw
    have h_trans : IntegrableOn (fun w : Fin N → ℝ ↦
        phiMinusFun k₀ F (extendVar (phiMinusSign k₀ α) (fun j ↦ w (j.cast hcard_minus))))
        (simplexDelta N T) volume := by subst hcard_minus; exact h_raw
    have hcont_p : Continuous fun w : Fin N → ℝ ↦
        Complex.exp (-((2 * Real.pi * lam * (∑ j : Fin (activePositions (phiMinusSign k₀ α)).card,
          (activeCoeffs (phiMinusSign k₀ α) j : ℝ) * w (j.cast hcard_minus)) : ℝ) : ℂ) *
            Complex.I) := by fun_prop
    exact h_trans.ofReal.bdd_mul hcont_p.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ by
        rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I])
  have hgPlus_int : IntegrableOn gPlus (simplexDelta N T) volume := by
    have h_raw := integrableOn_simplexDelta_prefixFun hH0 hH1 hT hm1 τPlus hε
    rw [hα_plus, hF_plus] at h_raw
    have h_trans : IntegrableOn (fun w : Fin N → ℝ ↦
        phiPlusFun T k₀ F (extendVar (phiPlusSign k₀ α) (fun j ↦ w (j.cast hcard_plus))))
        (simplexDelta N T) volume := by subst hcard_plus; exact h_raw
    have hcont_p : Continuous fun w : Fin N → ℝ ↦
        Complex.exp (-((2 * Real.pi * lam * (∑ j : Fin (activePositions (phiPlusSign k₀ α)).card,
          (activeCoeffs (phiPlusSign k₀ α) j : ℝ) * w (j.cast hcard_plus)) : ℝ) : ℂ) *
            Complex.I) := by fun_prop
    exact h_trans.ofReal.bdd_mul hcont_p.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ by
        rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I])
  have hgDeriv_int : IntegrableOn gDeriv (simplexDelta N T) volume := by
    let pi := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) r
    have hpi := volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) r
    let g_d : (Fin N → ℝ) × ℝ → ℂ := fun p ↦
      (simplexDelta N T).indicator (fun w ↦
        (Set.Ioo (simplexSliceLower r w) (simplexSliceUpper r T w)).indicator
          (fun t ↦ h_deriv (Fin.insertNth r t w)) p.2) p.1
    have hpre : pi.symm ⁻¹' simplexDelta (N + 1) T =
        {p : ℝ × (Fin N → ℝ) | p.2 ∈ simplexDelta N T ∧
          p.1 ∈ Set.Ioo (simplexSliceLower r p.2) (simplexSliceUpper r T p.2)} := by
      ext ⟨t, w⟩; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      exact insertNth_mem_simplexDelta_iff r w t
    have h_ind1 : Integrable ((pi.symm ⁻¹' simplexDelta (N + 1) T).indicator
        (fun q ↦ h_deriv (pi.symm q))) volume := by
      rw [integrable_indicator_iff ((measurableSet_simplexDelta _ _).preimage pi.symm.measurable)]
      exact (hpi.symm.integrableOn_comp_preimage pi.symm.measurableEmbedding).mpr hh_deriv_int
    have hswap : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := Fin N → ℝ))
        volume volume := by
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
      exact Measure.measurePreserving_swap
    have hg_d_int : Integrable g_d (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      refine (hswap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mp
        (h_ind1.congr (Filter.Eventually.of_forall fun ⟨t, w⟩ ↦ ?_))
      change _ = g_d (w, t); dsimp only [g_d]
      by_cases hw : w ∈ simplexDelta N T
      · rw [Set.indicator_of_mem hw]
        by_cases ht : t ∈ Set.Ioo (simplexSliceLower r w) (simplexSliceUpper r T w)
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (by rw [hpre]; exact ⟨hw, ht⟩)]; rfl
        · rw [Set.indicator_of_notMem ht,
            Set.indicator_of_notMem (by rw [hpre]; exact fun h' ↦ ht h'.2)]
      · rw [Set.indicator_of_notMem hw,
          Set.indicator_of_notMem (by rw [hpre]; exact fun h' ↦ hw h'.1)]
    have h_ip := hg_d_int.integral_prod_left
    rw [← integrable_indicator_iff (measurableSet_simplexDelta _ _)]
    refine h_ip.congr (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only [g_d, gDeriv]
    by_cases hw : w ∈ simplexDelta N T
    · simp [Set.indicator_of_mem hw, integral_indicator measurableSet_Ioo]
    · simp [Set.indicator_of_notMem hw]
  have hae_eq :
      (fun w : Fin N → ℝ ↦ ∫ t in Set.Ioo (simplexSliceLower r w) (simplexSliceUpper r T w),
        h_orig (Fin.insertNth r t w)) =ᵐ[volume.restrict (simplexDelta N T)]
      fun w ↦ (1 / (2 * Real.pi * Complex.I * lam * (ε k₀ : ℂ))) *
        (gMinus w - gPlus w + gDeriv w) := by
    filter_upwards [hae_ibp] with w hw
    rw [hw]; congr 2; dsimp only [gMinus, gPlus, gDeriv]
    rw [hminus_phase w, hminus_val w, hplus_phase w, hplus_val w]
  rw [integral_congr_ae hae_eq, integral_const_mul,
    integral_add (f := fun w ↦ gMinus w - gPlus w) (hgMinus_int.sub hgPlus_int) hgDeriv_int,
    integral_sub hgMinus_int hgPlus_int]
  have h_int_minus : (∫ w in simplexDelta N T, gMinus w) =
      simplexOscIntegral T lam (phiMinusSign k₀ α) (phiMinusFun k₀ F) := by
    rw [simplexOscIntegral_def]; subst hcard_minus; rfl
  have h_int_plus : (∫ w in simplexDelta N T, gPlus w) =
      simplexOscIntegral T lam (phiPlusSign k₀ α) (phiPlusFun T k₀ F) := by
    rw [simplexOscIntegral_def]; subst hcard_plus; rfl
  have h_int_deriv : (∫ w in simplexDelta N T, gDeriv w) =
      simplexOscIntegral T lam α (partialDeriv k₀ F) := by
    rw [← hd_fub.2, simplexOscIntegral_def, hcast_int]
  rw [h_int_minus, h_int_plus, h_int_deriv]

/-- **Lemma (`lem:I[eps,G]`, `\eqref{I[eps,G]}`)**: for `0 < H < 1`, `0 < T`, `lam ≠ 0`, and
`ε ∈ rademacherSet (2 * q)`, integrating by parts sequentially over the odd (0-based even)
variables expands `simplexOscIntegral T lam (fun i ↦ some (ε i)) (fbmGaussianExp H ε)` into the
sum over all `σ : SigmaChoice q` of `sigmaOscIntegral T lam σ ε (fbmGaussianExp H ε)`. -/
theorem simplexOscIntegral_eq_sum_sigmaOscIntegral {q : ℕ} {H T lam : ℝ} (hH0 : 0 < H)
    (hH1 : H < 1) (hT : 0 < T) (hlam : lam ≠ 0) {ε : Fin (2 * q) → ℤ}
    (hε : ε ∈ rademacherSet (2 * q)) :
    simplexOscIntegral T lam (fun i ↦ some (ε i)) (fbmGaussianExp H (fun i ↦ some (ε i))) =
      ((1 / (2 * Real.pi * Complex.I * lam) : ℂ) ^ q *
        ∏ j : Fin q, (ε ⟨2 * j.1, by omega⟩ : ℂ)⁻¹) *
        ∑ σ : SigmaChoice q,
          sigmaOscIntegral T lam σ ε (fbmGaussianExp H (fun i ↦ some (ε i))) := by
  let G := fbmGaussianExp H (fun i ↦ some (ε i))
  have h_ind : ∀ (m : ℕ) (hm : m ≤ q),
      simplexOscIntegral T lam (fun i ↦ some (ε i)) G =
        ((1 / (2 * Real.pi * Complex.I * lam) : ℂ) ^ m *
          ∏ j : Fin m, (ε ⟨2 * j.1, by omega⟩ : ℂ)⁻¹) *
          ∑ τ : SigmaChoice m,
            (-1 : ℂ) ^ (J2 τ).card *
              simplexOscIntegral T lam (prefixSigns m hm τ ε) (prefixFun T m hm τ G) := by
    intro m; induction m with
    | zero =>
      intro hm
      rw [pow_zero, Fin.prod_univ_zero, mul_one, one_mul, Fintype.sum_unique]
      simp [J2_def, prefixSigns_zero, prefixFun_zero]
    | succ m ih =>
      intro hm1
      have hm_le : m ≤ q := Nat.le_of_succ_le hm1
      have hm : m < q := Nat.lt_of_succ_le hm1
      rw [ih hm_le]
      let k₀ : Fin (2 * q) := ⟨2 * m, by omega⟩
      let τ_snoc (τ : SigmaChoice m) (op : SigmaOp) : SigmaChoice (m + 1) := Fin.snoc τ op
      have heach : ∀ τ : SigmaChoice m,
          (-1 : ℂ) ^ (J2 τ).card *
              simplexOscIntegral T lam (prefixSigns m hm_le τ ε) (prefixFun T m hm_le τ G) =
            (1 / (2 * Real.pi * Complex.I * lam) * (ε k₀ : ℂ)⁻¹) *
              ∑ op : SigmaOp,
                (-1 : ℂ) ^ (J2 (τ_snoc τ op)).card *
                  simplexOscIntegral T lam (prefixSigns (m + 1) hm1 (τ_snoc τ op) ε)
                    (prefixFun T (m + 1) hm1 (τ_snoc τ op) G) := fun τ ↦ by
        have hstep := one_step_simplex_ibp hH0 hH1 hT hlam hm τ hε
        have hJ2_snoc : ∀ op : SigmaOp,
            (J2 (τ_snoc τ op)).card =
              (J2 τ).card + (if op = .phiPlus then 1 else 0) := fun op ↦ by
          have hfin : (Finset.univ.filter fun j : Fin (m + 1) ↦ τ_snoc τ op j = .phiPlus) =
              ((Finset.univ.filter fun j : Fin m ↦ τ j = .phiPlus).map Fin.castSuccEmb) ∪
                (if op = .phiPlus then {Fin.last m} else ∅) := by
            ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
            · simp only [τ_snoc, Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_last,
                Finset.mem_union, Finset.mem_map, Fin.castSuccEmb_apply]
              split_ifs with hop <;> simp [hop, Fin.castSucc_ne_last]
            · simp only [τ_snoc, Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_castSucc,
                Finset.mem_union, Finset.mem_map, Fin.castSuccEmb_apply]
              split_ifs with hop <;> simp [Fin.castSucc_ne_last]
          have hdisj : Disjoint
              ((Finset.univ.filter fun j : Fin m ↦ τ j = .phiPlus).map Fin.castSuccEmb)
              (if op = .phiPlus then {Fin.last m} else ∅) := by
            split_ifs <;> simp [Fin.castSucc_ne_last]
          rw [J2_def, J2_def, hfin, Finset.card_union_of_disjoint hdisj, Finset.card_map]
          split_ifs <;> simp
        have hcast : ∀ op : SigmaOp, (fun j : Fin m ↦ τ_snoc τ op j.castSucc) = τ :=
          fun op ↦ funext fun j ↦ Fin.snoc_castSucc _ _ _
        have hs0 : prefixSigns (m + 1) hm1 (τ_snoc τ .phiMinus) ε =
            phiMinusSign k₀ (prefixSigns m hm_le τ ε) := by
          rw [prefixSigns_succ m hm1 (τ_snoc τ .phiMinus) ε, hcast]
          dsimp only [τ_snoc]; rw [Fin.snoc_last]
        have hf0 : prefixFun T (m + 1) hm1 (τ_snoc τ .phiMinus) G =
            phiMinusFun k₀ (prefixFun T m hm_le τ G) := by
          rw [prefixFun_succ T m hm1 (τ_snoc τ .phiMinus) G, hcast]
          dsimp only [τ_snoc]; rw [Fin.snoc_last]
        have hs1 : prefixSigns (m + 1) hm1 (τ_snoc τ .phiPlus) ε =
            phiPlusSign k₀ (prefixSigns m hm_le τ ε) := by
          rw [prefixSigns_succ m hm1 (τ_snoc τ .phiPlus) ε, hcast]
          dsimp only [τ_snoc]; rw [Fin.snoc_last]
        have hf1 : prefixFun T (m + 1) hm1 (τ_snoc τ .phiPlus) G =
            phiPlusFun T k₀ (prefixFun T m hm_le τ G) := by
          rw [prefixFun_succ T m hm1 (τ_snoc τ .phiPlus) G, hcast]
          dsimp only [τ_snoc]; rw [Fin.snoc_last]
        have hs2 : prefixSigns (m + 1) hm1 (τ_snoc τ .deriv) ε = prefixSigns m hm_le τ ε := by
          rw [prefixSigns_succ m hm1 (τ_snoc τ .deriv) ε, hcast]
          dsimp only [τ_snoc]; rw [Fin.snoc_last]
        have hf2 : prefixFun T (m + 1) hm1 (τ_snoc τ .deriv) G =
            partialDeriv k₀ (prefixFun T m hm_le τ G) := by
          rw [prefixFun_succ T m hm1 (τ_snoc τ .deriv) G, hcast]
          dsimp only [τ_snoc]; rw [Fin.snoc_last]
        have hsum_op : (∑ op : SigmaOp,
            (-1 : ℂ) ^ (J2 (τ_snoc τ op)).card *
              simplexOscIntegral T lam (prefixSigns (m + 1) hm1 (τ_snoc τ op) ε)
                (prefixFun T (m + 1) hm1 (τ_snoc τ op) G)) =
            (-1 : ℂ) ^ (J2 τ).card *
              (simplexOscIntegral T lam (phiMinusSign k₀ (prefixSigns m hm_le τ ε))
                  (phiMinusFun k₀ (prefixFun T m hm_le τ G)) -
                simplexOscIntegral T lam (phiPlusSign k₀ (prefixSigns m hm_le τ ε))
                  (phiPlusFun T k₀ (prefixFun T m hm_le τ G)) +
                simplexOscIntegral T lam (prefixSigns m hm_le τ ε)
                  (partialDeriv k₀ (prefixFun T m hm_le τ G))) := by
          have hfin : (Finset.univ : Finset SigmaOp) = {.phiMinus, .phiPlus, .deriv} := by decide
          rw [hfin, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_singleton]
          simp only [hJ2_snoc, hs0, hf0, hs1, hf1, hs2, hf2, ↓reduceIte,
            show SigmaOp.phiMinus ≠ .phiPlus by decide, show SigmaOp.deriv ≠ .phiPlus by decide,
            add_zero, pow_add, pow_one, mul_neg, mul_one]
          ring
        rw [hstep, hsum_op]
        have hc : (1 / (2 * Real.pi * Complex.I * lam * (ε k₀ : ℂ))) =
            1 / (2 * Real.pi * Complex.I * lam) * (ε k₀ : ℂ)⁻¹ := by
          rw [one_div, mul_inv, one_div]
        rw [hc]; ring
      simp_rw [heach, ← Finset.mul_sum]
      have hsplit_sum :
          (∑ τ : SigmaChoice m, ∑ op : SigmaOp,
            (-1 : ℂ) ^ (J2 (τ_snoc τ op)).card *
              simplexOscIntegral T lam (prefixSigns (m + 1) hm1 (τ_snoc τ op) ε)
                (prefixFun T (m + 1) hm1 (τ_snoc τ op) G)) =
          ∑ τ' : SigmaChoice (m + 1),
            (-1 : ℂ) ^ (J2 τ').card *
              simplexOscIntegral T lam (prefixSigns (m + 1) hm1 τ' ε)
                (prefixFun T (m + 1) hm1 τ' G) := by
        let e : SigmaChoice m × SigmaOp ≃ SigmaChoice (m + 1) :=
          { toFun := fun p ↦ τ_snoc p.1 p.2
            invFun := fun τ' ↦ (fun j ↦ τ' j.castSucc, τ' (Fin.last m))
            left_inv := fun ⟨τ, op⟩ ↦ Prod.ext
              (funext fun j ↦ @Fin.snoc_castSucc m (fun _ ↦ SigmaOp) op τ j)
              (@Fin.snoc_last m (fun _ ↦ SigmaOp) op τ)
            right_inv := fun τ' ↦ funext (Fin.lastCases
              (@Fin.snoc_last m (fun _ ↦ SigmaOp) _ _)
              (fun j ↦ @Fin.snoc_castSucc m (fun _ ↦ SigmaOp) _ _ j)) }
        rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]; rfl
      rw [hsplit_sum, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [pow_succ]
      change _ * (_ * _) = ((1 / (2 * Real.pi * Complex.I * lam)) ^ m *
          (1 / (2 * Real.pi * Complex.I * lam)) *
          ((∏ x : Fin m, (ε ⟨2 * x.1, by omega⟩ : ℂ)⁻¹) * (ε k₀ : ℂ)⁻¹)) * _
      ring
  have htop := h_ind q le_rfl
  rw [htop]; congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [sigmaOscIntegral_def, prefixSigns_top, prefixFun_top]

end SimplexIBPInduction

end Papers.arxiv_2510_09818
