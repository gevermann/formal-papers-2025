module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "A simple geometric proof
   for the characterisation of e-merging functions", arXiv:2512.09708,
   https://arxiv.org/abs/2512.09708. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ConcaveEnvelope
public import Mathlib.Analysis.Normed.Module.Dual

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-!
# Concave Envelopes and Supporting Hyperplanes

This module develops a coordinate-free API for concave envelopes on convex subsets of real vector
spaces using `Convex.IsConcaveMajorantOn` and `Convex.IsConcaveEnvelopeOn` from
`PaperLib.Analysis.Convex.ConcaveEnvelope`, proves the convex-combination supremum
representation of the concave envelope for any function admitting at least one concave majorant
(without compactness of the domain or semicontinuity of the function), and establishes supporting
hyperplane domination on the hypograph of a nonnegative concave function in a normed space without
assuming closedness of the hypograph.

## Main declarations

* `Papers.«arxiv-2512.09708».concaveEnvelopeOn`,
  `Papers.«arxiv-2512.09708».concaveEnvelopeOn_def`: pointwise infimum of concave majorants
  (`Convex.IsConcaveMajorantOn`) on `C`.
* `Papers.«arxiv-2512.09708».concaveCombSup`, `Papers.«arxiv-2512.09708».concaveCombSup_def`,
  `Papers.«arxiv-2512.09708».le_concaveCombSup_of_mem`,
  `Papers.«arxiv-2512.09708».le_concaveCombSup_of_convexComb`,
  `Papers.«arxiv-2512.09708».concaveCombSup_le_of_isConcaveMajorantOn`,
  `Papers.«arxiv-2512.09708».concaveOn_concaveCombSup`,
  `Papers.«arxiv-2512.09708».isConcaveEnvelopeOn_concaveCombSup`,
  `Papers.«arxiv-2512.09708».concaveEnvelopeOn_eq_concaveCombSup`,
  `Papers.«arxiv-2512.09708».isConcaveEnvelopeOn_concaveEnvelopeOn`,
  `Papers.«arxiv-2512.09708».le_concaveEnvelopeOn_of_mem`,
  `Papers.«arxiv-2512.09708».concaveOn_concaveEnvelopeOn`,
  `Papers.«arxiv-2512.09708».concaveEnvelopeOn_le_of_isConcaveMajorantOn`,
  `Papers.«arxiv-2512.09708».concaveEnvelopeOn_le_of_convexComb`,
  `Papers.«arxiv-2512.09708».le_concaveEnvelopeOn_of_convexComb`,
  `Papers.«arxiv-2512.09708».eqOn_concaveEnvelopeOn`: supremum-of-convex-combinations formula
  and characterization (`Convex.IsConcaveEnvelopeOn`) of `concaveEnvelopeOn`.
* `Papers.«arxiv-2512.09708».exists_supporting_affine_majorant_of_nonneg`,
  `Papers.«arxiv-2512.09708».exists_supporting_affine_majorant_pi_of_nonneg`: supporting continuous
  affine majorants for nonnegative concave functions at interior domain points, both on general
  real normed spaces and on finite coordinate spaces `Fin K → ℝ`.

## Source correspondence

Corresponds to the concave-envelope and hyperplane-separation step in
`main.tex` (lines 92–113), citing Hiriart-Urruty and Lemaréchal,
*Fundamentals of Convex Analysis* (Springer, 2001):
* Convex-combination characterization of the concave envelope:
  `Papers.«arxiv-2512.09708».concaveEnvelopeOn_eq_concaveCombSup`,
  `Papers.«arxiv-2512.09708».isConcaveEnvelopeOn_concaveEnvelopeOn`,
  `Papers.«arxiv-2512.09708».concaveEnvelopeOn_le_of_convexComb`.
* Chapter A, §4.1 (hyperplane separation of disjoint convex sets applied to the hypograph and
  `{(1, s) : s > 1}`, formalized via Hahn–Banach separation on convex sets with nonempty interior
  without requiring hypograph closedness):
  `Papers.«arxiv-2512.09708».exists_supporting_affine_majorant_of_nonneg`,
  `Papers.«arxiv-2512.09708».exists_supporting_affine_majorant_pi_of_nonneg`.
-/

public section

namespace Papers.arxiv_2512_09708

open Convex

/-! ### 1. Concave Envelopes and Convex-Combination Supremum Representation -/

section MajorantAndEnvelope

section Definitions

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Pointwise infimum of all concave majorants of `f` on `C`. On `C`, when `f` admits at least one
concave majorant, this function is the concave envelope of `f` on `C`. -/
noncomputable def concaveEnvelopeOn (C : Set E) (f : E → ℝ) (x : E) : ℝ :=
  sInf {y : ℝ | ∃ g, IsConcaveMajorantOn C f g ∧ g x = y}

/-- Definitional expansion of `concaveEnvelopeOn`. -/
theorem concaveEnvelopeOn_def (C : Set E) (f : E → ℝ) (x : E) :
    concaveEnvelopeOn C f x = sInf {y : ℝ | ∃ g, IsConcaveMajorantOn C f g ∧ g x = y} := by
  rw [concaveEnvelopeOn]

/-- Supremum of convex combinations `∑ j, q j * f (u j)` over finite convex combinations
`∑ j, q j • u j = x` of points `u j ∈ C`. -/
noncomputable def concaveCombSup (C : Set E) (f : E → ℝ) (x : E) : ℝ :=
  sSup {y : ℝ | ∃ (n : ℕ) (q : Fin n → ℝ) (u : Fin n → E),
    (∀ j, q j ∈ Set.Icc (0 : ℝ) 1) ∧ (∑ j, q j = 1) ∧ (∀ j, u j ∈ C) ∧
      (∑ j, q j • u j = x) ∧ (∑ j, q j * f (u j) = y)}

/-- Definitional expansion of `concaveCombSup`. -/
theorem concaveCombSup_def (C : Set E) (f : E → ℝ) (x : E) :
    concaveCombSup C f x =
      sSup {y : ℝ | ∃ (n : ℕ) (q : Fin n → ℝ) (u : Fin n → E),
        (∀ j, q j ∈ Set.Icc (0 : ℝ) 1) ∧ (∑ j, q j = 1) ∧ (∀ j, u j ∈ C) ∧
          (∑ j, q j • u j = x) ∧ (∑ j, q j * f (u j) = y)} := by
  rw [concaveCombSup]

private lemma mem_concaveCombSet_self {C : Set E} {f : E → ℝ} {x : E} (hx : x ∈ C) :
    f x ∈ {y : ℝ | ∃ (n : ℕ) (q : Fin n → ℝ) (u : Fin n → E),
      (∀ j, q j ∈ Set.Icc (0 : ℝ) 1) ∧ (∑ j, q j = 1) ∧ (∀ j, u j ∈ C) ∧
        (∑ j, q j • u j = x) ∧ (∑ j, q j * f (u j) = y)} := by
  refine ⟨1, fun _ ↦ 1, fun _ ↦ x, fun _ ↦ ⟨zero_le_one, le_rfl⟩, by simp, fun _ ↦ hx,
    by simp, by simp⟩

end Definitions

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {C : Set E} {f g M : E → ℝ} {c : ℝ}

private lemma bddAbove_concaveCombSet (hbound : ∃ M, IsConcaveMajorantOn C f M) (x : E) :
    BddAbove {y : ℝ | ∃ (n : ℕ) (q : Fin n → ℝ) (u : Fin n → E),
      (∀ j, q j ∈ Set.Icc (0 : ℝ) 1) ∧ (∑ j, q j = 1) ∧ (∀ j, u j ∈ C) ∧
        (∑ j, q j • u j = x) ∧ (∑ j, q j * f (u j) = y)} := by
  obtain ⟨M, hM⟩ := hbound
  refine ⟨M x, ?_⟩
  rintro y ⟨n, q, u, hq, hsum, hu, hxu, rfl⟩
  rw [← hxu]
  exact hM.sum_le_of_convexComb (fun j _ ↦ (hq j).1) hsum (fun j _ ↦ hu j)

/-- For any function `f` admitting a concave majorant on `C`, `f x ≤ concaveCombSup C f x` for
every `x ∈ C`. -/
theorem le_concaveCombSup_of_mem (hbound : ∃ M, IsConcaveMajorantOn C f M)
    {x : E} (hx : x ∈ C) : f x ≤ concaveCombSup C f x :=
  le_csSup (bddAbove_concaveCombSet hbound x) (mem_concaveCombSet_self hx)

/-- Any finite convex combination of `f` on `C` is bounded above by `concaveCombSup C f` at the
combined point, provided `f` admits at least one concave majorant on `C`. -/
theorem le_concaveCombSup_of_convexComb (hbound : ∃ M, IsConcaveMajorantOn C f M)
    {n : ℕ} {q : Fin n → ℝ} {u : Fin n → E}
    (hq : ∀ j, q j ∈ Set.Icc (0 : ℝ) 1) (hsum : ∑ j, q j = 1) (hu : ∀ j, u j ∈ C) :
    ∑ j, q j * f (u j) ≤ concaveCombSup C f (∑ j, q j • u j) :=
  le_csSup (bddAbove_concaveCombSet hbound _) ⟨n, q, u, hq, hsum, hu, rfl, rfl⟩

/-- At any point `x ∈ C`, `concaveCombSup C f x` is bounded above by every concave majorant `M` of
`f` on `C`. -/
theorem concaveCombSup_le_of_isConcaveMajorantOn (hM : IsConcaveMajorantOn C f M)
    {x : E} (hx : x ∈ C) : concaveCombSup C f x ≤ M x := by
  refine csSup_le ⟨f x, mem_concaveCombSet_self hx⟩ ?_
  rintro y ⟨n, q, u, hq, hsum, hu, hxu, rfl⟩
  rw [← hxu]
  exact hM.sum_le_of_convexComb (fun j _ ↦ (hq j).1) hsum (fun j _ ↦ hu j)

/-- Concavity of `concaveCombSup C f` on `C`, proved by concatenating finite convex combinations
via `Fin.append` and `Fin.addCases` without compactness or semicontinuity assumptions. -/
theorem concaveOn_concaveCombSup (hbound : ∃ M, IsConcaveMajorantOn C f M) :
    ConcaveOn ℝ C (concaveCombSup C f) := by
  obtain ⟨M, hM⟩ := hbound
  refine concaveOn_iff_forall_pos.mpr ⟨hM.convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomb : ∀ u ∈ {u : ℝ | ∃ (n : ℕ) (q : Fin n → ℝ) (w : Fin n → E),
      (∀ j, q j ∈ Set.Icc (0 : ℝ) 1) ∧ (∑ j, q j = 1) ∧ (∀ j, w j ∈ C) ∧
        (∑ j, q j • w j = x) ∧ (∑ j, q j * f (w j) = u)},
      ∀ v ∈ {v : ℝ | ∃ (n : ℕ) (q : Fin n → ℝ) (w : Fin n → E),
      (∀ j, q j ∈ Set.Icc (0 : ℝ) 1) ∧ (∑ j, q j = 1) ∧ (∀ j, w j ∈ C) ∧
        (∑ j, q j • w j = y) ∧ (∑ j, q j * f (w j) = v)},
      a * u + b * v ≤ concaveCombSup C f (a • x + b • y) := by
    rintro u ⟨n₁, q₁, u₁, hq₁, hs₁, hu₁, hx₁, hy₁⟩ v ⟨n₂, q₂, u₂, hq₂, hs₂, hu₂, hx₂, hy₂⟩
    let q : Fin (n₁ + n₂) → ℝ := Fin.append (fun j ↦ a * q₁ j) (fun j ↦ b * q₂ j)
    let w : Fin (n₁ + n₂) → E := Fin.append u₁ u₂
    have ha1 : a ≤ 1 := by linarith
    have hb1 : b ≤ 1 := by linarith
    have hq_mem : ∀ j, q j ∈ Set.Icc (0 : ℝ) 1 := by
      intro j
      induction j using Fin.addCases with
      | left i =>
        simp only [q, Fin.append_left]
        exact ⟨mul_nonneg ha.le (hq₁ i).1, by nlinarith [ha, ha1, (hq₁ i).1, (hq₁ i).2]⟩
      | right i =>
        simp only [q, Fin.append_right]
        exact ⟨mul_nonneg hb.le (hq₂ i).1, by nlinarith [hb, hb1, (hq₂ i).1, (hq₂ i).2]⟩
    have hq_sum : ∑ j, q j = 1 := by
      rw [Fin.sum_univ_add]
      simp only [q, Fin.append_left, Fin.append_right, ← Finset.mul_sum, hs₁, hs₂, mul_one, hab]
    have hw_mem : ∀ j, w j ∈ C := by
      intro j
      induction j using Fin.addCases with
      | left i => simpa [w] using hu₁ i
      | right i => simpa [w] using hu₂ i
    have hw_comb : ∑ j, q j • w j = a • x + b • y := by
      rw [Fin.sum_univ_add]
      simp only [q, w, Fin.append_left, Fin.append_right, mul_smul, ← Finset.smul_sum, hx₁, hx₂]
    have hf_comb : ∑ j, q j * f (w j) = a * u + b * v := by
      rw [Fin.sum_univ_add]
      simp only [q, w, Fin.append_left, Fin.append_right, mul_assoc, ← Finset.mul_sum, hy₁, hy₂]
    rw [← hf_comb, ← hw_comb]
    exact le_concaveCombSup_of_convexComb ⟨M, hM⟩ hq_mem hq_sum hw_mem
  have step₁ : ∀ v ∈ {v : ℝ | ∃ (n : ℕ) (q : Fin n → ℝ) (w : Fin n → E),
      (∀ j, q j ∈ Set.Icc (0 : ℝ) 1) ∧ (∑ j, q j = 1) ∧ (∀ j, w j ∈ C) ∧
        (∑ j, q j • w j = y) ∧ (∑ j, q j * f (w j) = v)},
      a * concaveCombSup C f x + b * v ≤ concaveCombSup C f (a • x + b • y) := by
    intro v hv
    have hx_le : concaveCombSup C f x ≤ (concaveCombSup C f (a • x + b • y) - b * v) / a := by
      refine csSup_le ⟨f x, mem_concaveCombSet_self hx⟩ fun u hu ↦ ?_
      exact (le_div_iff₀ ha).mpr (by linarith [hcomb u hu v hv])
    linarith [(le_div_iff₀ ha).mp hx_le]
  have hy_le : concaveCombSup C f y ≤
      (concaveCombSup C f (a • x + b • y) - a * concaveCombSup C f x) / b := by
    refine csSup_le ⟨f y, mem_concaveCombSet_self hy⟩ fun v hv ↦ ?_
    exact (le_div_iff₀ hb).mpr (by linarith [step₁ v hv])
  have hy_mul : b * concaveCombSup C f y ≤
      concaveCombSup C f (a • x + b • y) - a * concaveCombSup C f x := by
    linarith [(le_div_iff₀ hb).mp hy_le]
  simpa [smul_eq_mul] using by linarith

/-- `concaveCombSup C f` is a concave envelope of `f` on `C` whenever `f` admits at least one
concave majorant on `C`. -/
theorem isConcaveEnvelopeOn_concaveCombSup (hbound : ∃ M, IsConcaveMajorantOn C f M) :
    IsConcaveEnvelopeOn C f (concaveCombSup C f) :=
  ⟨⟨concaveOn_concaveCombSup hbound, fun _ hx ↦ le_concaveCombSup_of_mem hbound hx⟩,
    fun _ hh _ hx ↦ concaveCombSup_le_of_isConcaveMajorantOn hh hx⟩

/-- Equality on `C` between the infimum definition `concaveEnvelopeOn C f` and the
convex-combination supremum `concaveCombSup C f` whenever `f` admits a concave majorant on `C`. -/
theorem concaveEnvelopeOn_eq_concaveCombSup (hbound : ∃ M, IsConcaveMajorantOn C f M) :
    ∀ x ∈ C, concaveEnvelopeOn C f x = concaveCombSup C f x := by
  intro x hx
  have hleast : IsLeast {y : ℝ | ∃ g, IsConcaveMajorantOn C f g ∧ g x = y}
      (concaveCombSup C f x) := by
    refine ⟨⟨concaveCombSup C f, (isConcaveEnvelopeOn_concaveCombSup hbound).1, rfl⟩, ?_⟩
    rintro y ⟨g, hg, rfl⟩
    exact concaveCombSup_le_of_isConcaveMajorantOn hg hx
  exact hleast.csInf_eq

/-- Whenever `f` admits at least one concave majorant on `C`, `concaveEnvelopeOn C f` satisfies
`IsConcaveEnvelopeOn C f (concaveEnvelopeOn C f)`. -/
theorem isConcaveEnvelopeOn_concaveEnvelopeOn (hbound : ∃ M, IsConcaveMajorantOn C f M) :
    IsConcaveEnvelopeOn C f (concaveEnvelopeOn C f) :=
  (isConcaveEnvelopeOn_concaveCombSup hbound).congr (Set.eqOn_refl f C)
    fun x hx ↦ (concaveEnvelopeOn_eq_concaveCombSup hbound x hx).symm

/-- Pointwise domination `f x ≤ concaveEnvelopeOn C f x` for `x ∈ C` when `f` admits a concave
majorant on `C`. -/
theorem le_concaveEnvelopeOn_of_mem (hbound : ∃ M, IsConcaveMajorantOn C f M)
    {x : E} (hx : x ∈ C) : f x ≤ concaveEnvelopeOn C f x :=
  (isConcaveEnvelopeOn_concaveEnvelopeOn hbound).le_of_mem hx

/-- Concavity of `concaveEnvelopeOn C f` on `C` when `f` admits a concave majorant on `C`. -/
theorem concaveOn_concaveEnvelopeOn (hbound : ∃ M, IsConcaveMajorantOn C f M) :
    ConcaveOn ℝ C (concaveEnvelopeOn C f) :=
  (isConcaveEnvelopeOn_concaveEnvelopeOn hbound).concaveOn

/-- At any `x ∈ C`, `concaveEnvelopeOn C f x` is bounded above by every concave majorant `g` of
`f` on `C`. -/
theorem concaveEnvelopeOn_le_of_isConcaveMajorantOn (hg : IsConcaveMajorantOn C f g)
    {x : E} (hx : x ∈ C) : concaveEnvelopeOn C f x ≤ g x :=
  (isConcaveEnvelopeOn_concaveEnvelopeOn ⟨g, hg⟩).2 g hg x hx

/-- If every finite convex combination `∑ j, q j • u j = x` of points in `C` has
`∑ j, q j * f (u j) ≤ c`, and `f` admits at least one concave majorant on `C`, then
`concaveEnvelopeOn C f x ≤ c` for `x ∈ C`. -/
theorem concaveEnvelopeOn_le_of_convexComb (hbound : ∃ M, IsConcaveMajorantOn C f M)
    {x : E} (hx : x ∈ C)
    (hcomb : ∀ (n : ℕ) (q : Fin n → ℝ) (u : Fin n → E),
      (∀ j, q j ∈ Set.Icc (0 : ℝ) 1) → (∑ j, q j = 1) → (∀ j, u j ∈ C) →
      (∑ j, q j • u j = x) → ∑ j, q j * f (u j) ≤ c) :
    concaveEnvelopeOn C f x ≤ c := by
  rw [concaveEnvelopeOn_eq_concaveCombSup hbound x hx]
  refine csSup_le ⟨f x, mem_concaveCombSet_self hx⟩ ?_
  rintro y ⟨n, q, u, hq, hsum, hu, hxu, rfl⟩
  exact hcomb n q u hq hsum hu hxu

/-- Jensen lower bound for `concaveEnvelopeOn`: any finite convex combination `∑ j, q j * f (u j)`
with `u j ∈ C` is bounded above by `concaveEnvelopeOn C f (∑ j, q j • u j)`, provided `f` admits
a concave majorant on `C`. -/
theorem le_concaveEnvelopeOn_of_convexComb (hbound : ∃ M, IsConcaveMajorantOn C f M)
    {n : ℕ} {q : Fin n → ℝ} {u : Fin n → E}
    (hq : ∀ j, q j ∈ Set.Icc (0 : ℝ) 1) (hsum : ∑ j, q j = 1) (hu : ∀ j, u j ∈ C) :
    ∑ j, q j * f (u j) ≤ concaveEnvelopeOn C f (∑ j, q j • u j) := by
  obtain ⟨M, hM⟩ := hbound
  have hxC : (∑ j, q j • u j) ∈ C :=
    hM.convex.sum_mem (fun j _ ↦ (hq j).1) hsum (fun j _ ↦ hu j)
  rw [concaveEnvelopeOn_eq_concaveCombSup ⟨M, hM⟩ _ hxC]
  exact le_concaveCombSup_of_convexComb ⟨M, hM⟩ hq hsum hu

/-- Any concave envelope `g` of `f` on `C` agrees with `concaveEnvelopeOn C f` on `C`. -/
theorem eqOn_concaveEnvelopeOn (hg : IsConcaveEnvelopeOn C f g) :
    Set.EqOn g (concaveEnvelopeOn C f) C :=
  hg.eqOn (isConcaveEnvelopeOn_concaveEnvelopeOn ⟨g, hg.1⟩)

end MajorantAndEnvelope

/-! ### 2. Supporting Hyperplane Domination on the Hypograph -/

section SupportingHyperplane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Supporting hyperplane domination on a normed space without hypograph closedness: if `g` is
concave and nonnegative on `C` and `x₀ ∈ interior C`, then there exists a continuous linear
functional `ψ : StrongDual ℝ E` such that `g x ≤ g x₀ + ψ (x - x₀)` for all `x ∈ C`. -/
theorem exists_supporting_affine_majorant_of_nonneg {C : Set E} {g : E → ℝ} {x₀ : E}
    (hx₀ : x₀ ∈ interior C) (hg : ConcaveOn ℝ C g) (hgnn : ∀ x ∈ C, 0 ≤ g x) :
    ∃ ψ : StrongDual ℝ E, ∀ x ∈ C, g x ≤ g x₀ + ψ (x - x₀) := by
  let H : Set (E × ℝ) := {p : E × ℝ | p.1 ∈ C ∧ p.2 ≤ g p.1}
  have hH_conv : Convex ℝ H := hg.convex_hypograph
  have hH_sub : (interior C) ×ˢ Set.Iio (0 : ℝ) ⊆ H := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨interior_subset hx, (le_of_lt ht).trans (hgnn x (interior_subset hx))⟩
  have hH_int_sub : (interior C) ×ˢ Set.Iio (0 : ℝ) ⊆ interior H :=
    interior_maximal hH_sub (isOpen_interior.prod isOpen_Iio)
  have hH_int_ne : (interior H).Nonempty := ⟨(x₀, -1), hH_int_sub ⟨hx₀, by norm_num⟩⟩
  have hx₀g_not_int : (x₀, g x₀) ∉ interior H := by
    intro hmem
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hmem)
    have hp_ball : (x₀, g x₀ + r / 2) ∈ Metric.ball (x₀, g x₀) r := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
      simp only [add_sub_cancel_left, abs_of_pos (half_pos hr_pos)]
      exact max_lt hr_pos (half_lt_self hr_pos)
    have hpH : (x₀, g x₀ + r / 2) ∈ H := hr_ball hp_ball
    have hle : g x₀ + r / 2 ≤ g x₀ := hpH.2
    linarith
  obtain ⟨φ, hφ_ne, hφ_le⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point hH_conv hx₀g_not_int hH_int_ne
  let φ₁ : StrongDual ℝ E := φ.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let α : ℝ := φ (0, 1)
  have hφ_decomp : ∀ (x : E) (t : ℝ), φ (x, t) = φ₁ x + t * α := by
    intro x t
    have hsplit : (x, t) = (x, (0 : ℝ)) + t • ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul]
    rfl
  have hg_nonneg : 0 ≤ g x₀ := hgnn x₀ (interior_subset hx₀)
  have hα_nonneg : 0 ≤ α := by
    have hpH : (x₀, -1) ∈ H := ⟨interior_subset hx₀, by linarith⟩
    have hle := hφ_le (x₀, -1) hpH
    rw [hφ_decomp x₀ (-1), hφ_decomp x₀ (g x₀)] at hle
    nlinarith
  have hα_ne : α ≠ 0 := by
    intro hα0
    have hφ₁_ne : φ₁ ≠ 0 := by
      intro hzero
      refine hφ_ne (DFunLike.ext _ _ fun ⟨x, t⟩ ↦ ?_)
      have hx0 : φ₁ x = 0 := DFunLike.congr_fun hzero x
      simp [hφ_decomp, hx0, hα0]
    obtain ⟨y, hy⟩ : ∃ y : E, φ₁ y ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hφ₁_ne (DFunLike.ext _ _ hall)
    obtain ⟨z, hz⟩ : ∃ z : E, 0 < φ₁ z := by
      rcases lt_or_gt_of_ne hy with hlt | hgt
      · exact ⟨-y, by simpa [map_neg] using neg_pos.mpr hlt⟩
      · exact ⟨y, hgt⟩
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
    let δ : ℝ := r / (2 * (‖z‖ + 1))
    have hδ_pos : 0 < δ := by positivity
    have hx_ball : x₀ + δ • z ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hδ_pos.le]
      have hmul : δ * ‖z‖ < r / 2 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
        nlinarith [norm_nonneg z]
      linarith
    have hxC : x₀ + δ • z ∈ C := hr_ball hx_ball
    have hpH : (x₀ + δ • z, 0) ∈ H := ⟨hxC, hgnn _ hxC⟩
    have hle := hφ_le (x₀ + δ • z, 0) hpH
    rw [hφ_decomp (x₀ + δ • z) 0, hφ_decomp x₀ (g x₀), hα0, mul_zero, mul_zero, add_zero, add_zero,
      map_add, map_smul, smul_eq_mul] at hle
    have hneg : δ * φ₁ z ≤ 0 := by linarith
    exact (mul_pos hδ_pos hz).not_ge hneg
  have hα_pos : 0 < α := lt_of_le_of_ne hα_nonneg hα_ne.symm
  refine ⟨-(α⁻¹ • φ₁), fun x hx ↦ ?_⟩
  have hpH : (x, g x) ∈ H := ⟨hx, le_rfl⟩
  have hle := hφ_le (x, g x) hpH
  rw [hφ_decomp x (g x), hφ_decomp x₀ (g x₀)] at hle
  have hmul : g x * α ≤ g x₀ * α + (φ₁ x₀ - φ₁ x) := by linarith
  have hdiv : g x ≤ g x₀ + α⁻¹ * (φ₁ x₀ - φ₁ x) := by
    have h : g x * α ≤ (g x₀ + α⁻¹ * (φ₁ x₀ - φ₁ x)) * α := by
      calc
        g x * α ≤ g x₀ * α + (φ₁ x₀ - φ₁ x) := hmul
        _ = (g x₀ + α⁻¹ * (φ₁ x₀ - φ₁ x)) * α := by field_simp [hα_pos.ne']
    exact le_of_mul_le_mul_right h hα_pos
  change g x ≤ g x₀ + -(α⁻¹ * φ₁ (x - x₀))
  rw [map_sub]
  linarith

/-- Finite-dimensional coordinate specialization of `exists_supporting_affine_majorant_of_nonneg`
to `Fin K → ℝ`: if `g` is concave and nonnegative on `C ⊆ (Fin K → ℝ)` and `x₀ ∈ interior C`,
then there exist coefficients `w : Fin K → ℝ` such that
`g x ≤ g x₀ + ∑ k, w k * (x k - x₀ k)` for all `x ∈ C`. -/
theorem exists_supporting_affine_majorant_pi_of_nonneg {K : ℕ} {C : Set (Fin K → ℝ)}
    {g : (Fin K → ℝ) → ℝ} {x₀ : Fin K → ℝ}
    (hx₀ : x₀ ∈ interior C) (hg : ConcaveOn ℝ C g) (hgnn : ∀ x ∈ C, 0 ≤ g x) :
    ∃ w : Fin K → ℝ, ∀ x ∈ C, g x ≤ g x₀ + ∑ k, w k * (x k - x₀ k) := by
  obtain ⟨ψ, hψ⟩ := exists_supporting_affine_majorant_of_nonneg hx₀ hg hgnn
  refine ⟨fun k ↦ ψ (Pi.single k 1), fun x hx ↦ ?_⟩
  have hdecomp : x - x₀ = ∑ k : Fin K, (x k - x₀ k) • Pi.single k (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have heval : ψ (x - x₀) = ∑ k : Fin K, ψ (Pi.single k 1) * (x k - x₀ k) := by
    conv_lhs => rw [hdecomp]
    simp [map_sum, map_smul, smul_eq_mul, mul_comm]
  simpa [heval] using hψ x hx

end SupportingHyperplane

end Papers.arxiv_2512_09708
