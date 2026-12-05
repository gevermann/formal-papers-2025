module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup, "Any fully graphic region of degree
sequences can be sampled rapidly", arXiv:2511.13564 (v1), https://arxiv.org/abs/2511.13564v1.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2511_13564/README.md. -/

public import Papers.arxiv_2511_13564.RegionDiscriminant
public import Papers.arxiv_2511_13564.SigmaInterval
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Overlap Quadratic, Endpoint Gluing, and Quantitative Non-$P$-Stability Bound

Formalizes the consecutive-interval overlap quadratic (Claim 3.5), extremal overlap indices
$x_{\min}, x_{\max}$ and degree-sum endpoints $\Sigma_{\min}, \Sigma_{\max}$ with their
non-$P$-stability corollary, the quantitative degree-sum interval bound for large perturbation
quotient (Theorem 1.6), the super-polynomial non-$P$-stability criterion (Remark 1.7), and
concrete nontrivial witnesses from Section 1 and Section 3.2 of Péter L. Erdős, Gábor Lippner,
Na'ama Nevo, and Lajos Soukup, *Any fully graphic region of degree sequences can be sampled
rapidly* (`arXiv:2511.13564v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_13564.overlapQuad`: consecutive-interval overlap quadratic
  $x^2 - x(c_1 + c_2 - r) + r + c_2(n - 1 - r)$, with
  `sigmaIntervalLo_succ_le_sigmaIntervalHi_iff` and `exists_mem_sigmaInterval_of_mem_Icc` gluing
  overlapping split-half-graph intervals.
* `Papers.arxiv_2511_13564.overlapFinset`, `Papers.arxiv_2511_13564.xMin`,
  `Papers.arxiv_2511_13564.xMax`, `Papers.arxiv_2511_13564.sigmaMin`,
  `Papers.arxiv_2511_13564.sigmaMax`: extremal overlap indices and degree-sum interval
  $[\Sigma_{\min}, \Sigma_{\max}]$, together with
  `exists_large_partialPP_of_mem_Icc_sigmaMin_sigmaMax` and
  `exists_two_rpow_le_partialPP_of_mem_Icc_sigmaMin_sigmaMax`.
* `Papers.arxiv_2511_13564.overlapDiscriminant`: shifted overlap discriminant
  $Q(r) = (c_1 - c_2 - r)^2 - 4 c_2 (n - 1 - c_1) - 4 r$.
* `Papers.arxiv_2511_13564.exists_large_partialPP_of_sigma_bound`: Theorem 1.6
  (`thm:sigmabound`), producing $D \in \mathbb{D}(n, \Sigma, c_1, c_2)$ with
  $\partial^{++}(D) \ge 2^{r/2}$ for all $r \in \mathbb{N}$ under the $\beta$-discriminant and
  $\varepsilon$-degree-sum conditions.
* `Papers.arxiv_2511_13564.not_isPStable_of_sigma_bound`: Remark 1.7 infinite-family
  non-$P$-stability criterion.
* `Papers.arxiv_2511_13564.exists_sigma_bound_fin100_witness`,
  `Papers.arxiv_2511_13564.exists_not_isPStable_sigma_bound_witness`: concrete nontrivial
  witnesses on `Fin 100` (with odd $r = 7$) and along $r(n) = (\lfloor \log_2 n \rfloor)^2$.

## Source correspondence

`p-stable-final.tex` (`arXiv:2511.13564v1`):
* Claim 3.5 (`\label{eq:newxbound}`, lines 1328–1335): `overlapQuad`,
  `sigmaIntervalLo_succ_le_sigmaIntervalHi_iff`, `sigmaIntervalLo_le_succ`,
  `sigmaIntervalHi_le_succ`, `sigmaInterval_inter_succ_nonempty_iff`,
  `exists_mem_sigmaInterval_of_mem_Icc`.
* Extremal overlap indices and corollary (lines 1336–1345): `overlapFinset`, `xMin`, `xMax`,
  `sigmaMin`, `sigmaMax`, `exists_large_partialPP_of_mem_Icc_sigmaMin_sigmaMax`,
  `exists_two_rpow_le_partialPP_of_mem_Icc_sigmaMin_sigmaMax`.
* Theorem 1.6 (`\label{thm:sigmabound}`, lines 265–282; proof lines 1352–1411):
  `overlapDiscriminant`, `exists_large_partialPP_of_sigma_bound`.
* Remark 1.7 (lines 284–288): `not_isPStable_of_sigma_bound`,
  `exists_not_isPStable_sigma_bound_witness`.

## Formalization Notes

* `p-stable-final.tex` (`arXiv:2511.13564v1`), Section 3.2, line
  1387 writes `Q(r) := (c_1 - c_2 - r)^2 - 4 c_2 (n - 1 - c_1) + 4r` with `+ 4r` instead of the
  `- 4r` appearing in the radical on lines 1378 and 1384, and propagates this sign flip as `- 4r`
  in the numerator of line 1403. Using the corrected definition
  `overlapDiscriminant n r c₁ c₂ = (c₁ - c₂ - r)^2 - 4 c₂ (n - 1 - c₁) - 4r` (giving `+ 4r` in
  $Q - Q(r)$), the upper bound in lines 1404–1406 holds verbatim since
  `3 * (r + 3) * (c₁ - c₂) - ((r + 3) * (c₁ - c₂ + 1) + ((r + 1) * (2 * c₁ - 2 * c₂ + 1 - r) +
  4 * r)) = 4 * (c₁ - c₂) + r^2 - 5 * r - 4 > 0` whenever `3 * (r + 3) ≤ c₁ - c₂`.
* `p-stable-final.tex` (`arXiv:2511.13564v1`), Section 3.2, line
  1396 writes `2r + a_{\min} - (c_1 + c_2 + 1)` missing the factor of `2` on $a_{\min}$; the
  correct expression (matching line 1371) is `2r + 2 a_{\min} - (c_1 + c_2 + 1)`.
-/

public section

namespace Papers.arxiv_2511_13564

open Finset SimpleGraph

/-! ### Consecutive-interval overlap quadratic and gluing -/

section OverlapQuad

/-- The consecutive-interval overlap quadratic
`x^2 - x * (c₁ + c₂ - r) + r + c₂ * (n - 1 - r)`. -/
def overlapQuad (n r c₁ c₂ : ℕ) (x : ℤ) : ℤ :=
  x ^ 2 - x * ((c₁ : ℤ) + c₂ - r) + r + c₂ * ((n : ℤ) - 1 - r)

/-- Definitional equation for `overlapQuad`. -/
theorem overlapQuad_def (n r c₁ c₂ : ℕ) (x : ℤ) :
    overlapQuad n r c₁ c₂ x =
      x ^ 2 - x * ((c₁ : ℤ) + c₂ - r) + r + c₂ * ((n : ℤ) - 1 - r) := by rfl

/-- Real cast of `overlapQuad`. -/
@[simp, grind =]
theorem cast_overlapQuad_real (n r c₁ c₂ : ℕ) (x : ℤ) :
    ((overlapQuad n r c₁ c₂ x : ℤ) : ℝ) =
      (x : ℝ) ^ 2 - (x : ℝ) * ((c₁ : ℝ) + c₂ - r) + r + c₂ * ((n : ℝ) - 1 - r) := by
  rw [overlapQuad_def]; push_cast; ring

/-- Exact difference between the upper endpoint at `x` and the lower endpoint at `x + 1`. -/
theorem sigmaIntervalHi_sub_sigmaIntervalLo_succ (n r c₁ c₂ x : ℕ) :
    sigmaIntervalHi r c₁ x - sigmaIntervalLo n r c₂ (x + 1) =
      -2 * (overlapQuad n r c₁ c₂ x : ℝ) := by
  rw [sigmaIntervalHi_def, sigmaIntervalLo_def, cast_overlapQuad_real]; push_cast; ring

/-- Consecutive interval endpoints overlap if and only if `overlapQuad n r c₁ c₂ x ≤ 0`. -/
theorem sigmaIntervalLo_succ_le_sigmaIntervalHi_iff (n r c₁ c₂ x : ℕ) :
    sigmaIntervalLo n r c₂ (x + 1) ≤ sigmaIntervalHi r c₁ x ↔
      overlapQuad n r c₁ c₂ x ≤ 0 := by
  have hdiff := sigmaIntervalHi_sub_sigmaIntervalLo_succ n r c₁ c₂ x
  constructor
  · intro h; exact_mod_cast (by linarith : (overlapQuad n r c₁ c₂ x : ℝ) ≤ 0)
  · intro h
    have : (overlapQuad n r c₁ c₂ x : ℝ) ≤ 0 := by exact_mod_cast h
    linarith

/-- Monotonicity of `sigmaIntervalLo` in `x` once `c₂ ≤ x + r`. -/
theorem sigmaIntervalLo_le_succ {n r c₂ x : ℕ} (hx : c₂ ≤ x + r) :
    sigmaIntervalLo n r c₂ x ≤ sigmaIntervalLo n r c₂ (x + 1) := by
  rw [sigmaIntervalLo_def, sigmaIntervalLo_def]
  have : (c₂ : ℝ) ≤ (x : ℝ) + r := by exact_mod_cast hx
  push_cast; linarith

/-- Monotonicity of `sigmaIntervalHi` in `x` while `x ≤ c₁`. -/
theorem sigmaIntervalHi_le_succ {r c₁ x : ℕ} (hx : x ≤ c₁) :
    sigmaIntervalHi r c₁ x ≤ sigmaIntervalHi r c₁ (x + 1) := by
  rw [sigmaIntervalHi_def, sigmaIntervalHi_def]
  have : (x : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast hx
  push_cast; linarith

/-- Nonemptiness of the intersection of consecutive intervals under endpoint monotonicity
`c₂ ≤ x + r` and `x ≤ c₁`. -/
theorem sigmaInterval_inter_succ_nonempty_iff {n r c₁ c₂ x : ℕ}
    (hc₂ : c₂ ≤ x + r) (hc₁ : x ≤ c₁) :
    (sigmaInterval n r c₁ c₂ x ∩ sigmaInterval n r c₁ c₂ (x + 1)).Nonempty ↔
      overlapQuad n r c₁ c₂ x ≤ 0 := by
  constructor
  · rintro ⟨s, hs⟩
    rw [Set.mem_inter_iff, mem_sigmaInterval_iff, mem_sigmaInterval_iff] at hs
    exact (sigmaIntervalLo_succ_le_sigmaIntervalHi_iff n r c₁ c₂ x).mp (hs.2.1.trans hs.1.2)
  · intro hquad
    have hle := (sigmaIntervalLo_succ_le_sigmaIntervalHi_iff n r c₁ c₂ x).mpr hquad
    refine ⟨sigmaIntervalLo n r c₂ (x + 1), ?_⟩
    rw [Set.mem_inter_iff, mem_sigmaInterval_iff, mem_sigmaInterval_iff]
    exact ⟨⟨sigmaIntervalLo_le_succ hc₂, hle⟩, ⟨le_rfl, hle.trans (sigmaIntervalHi_le_succ hc₁)⟩⟩

/-- Interval gluing: if consecutive degree-sum intervals overlap across `Finset.Ico a b` with
`a ≤ b`, then every `s ∈ [sigmaIntervalLo n r c₂ a, sigmaIntervalHi r c₁ b]` belongs to
`sigmaInterval n r c₁ c₂ x` for some `x ∈ Finset.Icc a b`. -/
theorem exists_mem_sigmaInterval_of_mem_Icc {n r c₁ c₂ a b : ℕ} {s : ℝ} (hab : a ≤ b)
    (hstep : ∀ x ∈ Finset.Ico a b, sigmaIntervalLo n r c₂ (x + 1) ≤ sigmaIntervalHi r c₁ x)
    (hs : s ∈ Set.Icc (sigmaIntervalLo n r c₂ a) (sigmaIntervalHi r c₁ b)) :
    ∃ x ∈ Finset.Icc a b, s ∈ sigmaInterval n r c₁ c₂ x := by
  let S : Finset ℕ := (Finset.Icc a b).filter fun x ↦ sigmaIntervalLo n r c₂ x ≤ s
  have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hab⟩, hs.1⟩
  let x : ℕ := S.max' ⟨a, haS⟩
  have hxS : x ∈ S := Finset.max'_mem S ⟨a, haS⟩
  rw [Finset.mem_filter, Finset.mem_Icc] at hxS
  refine ⟨x, Finset.mem_Icc.mpr hxS.1, ?_⟩
  rw [mem_sigmaInterval_iff]
  refine ⟨hxS.2, ?_⟩
  rcases eq_or_lt_of_le hxS.1.2 with hxb | hlt
  · rw [hxb]; exact hs.2
  · have hx1_mem : x + 1 ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, hlt⟩
    have hx1_not : x + 1 ∉ S := fun h ↦ by have hle := Finset.le_max' S (x + 1) h; omega
    have hlt_lo : s < sigmaIntervalLo n r c₂ (x + 1) := by
      by_contra hle; push Not at hle; exact hx1_not (Finset.mem_filter.mpr ⟨hx1_mem, hle⟩)
    exact hlt_lo.le.trans (hstep x (Finset.mem_Ico.mpr ⟨hxS.1.1, hlt⟩))

end OverlapQuad

/-! ### Extremal overlap roots and interval corollary -/

section OverlapRoots

/-- Finite set of valid split-clique sizes `x ∈ [c₂, c₁ + 1 - r]` satisfying
`overlapQuad n r c₁ c₂ x ≤ 0`. -/
def overlapFinset (n r c₁ c₂ : ℕ) : Finset ℕ :=
  (Finset.Icc c₂ (c₁ + 1 - r)).filter fun (x : ℕ) ↦ overlapQuad n r c₁ c₂ x ≤ 0

/-- Definitional equation for `overlapFinset`. -/
theorem overlapFinset_def (n r c₁ c₂ : ℕ) :
    overlapFinset n r c₁ c₂ =
      (Finset.Icc c₂ (c₁ + 1 - r)).filter fun (x : ℕ) ↦ overlapQuad n r c₁ c₂ x ≤ 0 := by rfl

/-- Membership characterization for `overlapFinset`. -/
@[simp, grind =]
theorem mem_overlapFinset_iff {n r c₁ c₂ x : ℕ} :
    x ∈ overlapFinset n r c₁ c₂ ↔
      c₂ ≤ x ∧ x ≤ c₁ + 1 - r ∧ overlapQuad n r c₁ c₂ x ≤ 0 := by
  simp [overlapFinset, and_assoc]

/-- Smallest valid index `x` in `overlapFinset n r c₁ c₂` (defaulting to `0` when empty). -/
def xMin (n r c₁ c₂ : ℕ) : ℕ :=
  if h : (overlapFinset n r c₁ c₂).Nonempty then (overlapFinset n r c₁ c₂).min' h else 0

/-- Definitional equation for `xMin`. -/
theorem xMin_def (n r c₁ c₂ : ℕ) :
    xMin n r c₁ c₂ =
      if h : (overlapFinset n r c₁ c₂).Nonempty then (overlapFinset n r c₁ c₂).min' h else 0 := by
  rfl

/-- Largest valid index `x` in `overlapFinset n r c₁ c₂` (defaulting to `0` when empty). -/
def xMax (n r c₁ c₂ : ℕ) : ℕ :=
  if h : (overlapFinset n r c₁ c₂).Nonempty then (overlapFinset n r c₁ c₂).max' h else 0

/-- Definitional equation for `xMax`. -/
theorem xMax_def (n r c₁ c₂ : ℕ) :
    xMax n r c₁ c₂ =
      if h : (overlapFinset n r c₁ c₂).Nonempty then (overlapFinset n r c₁ c₂).max' h else 0 := by
  rfl

/-- Minimum covered degree sum `\Sigma_{\min} = I^{x_{\min}}_0`. -/
noncomputable def sigmaMin (n r c₁ c₂ : ℕ) : ℝ :=
  sigmaIntervalLo n r c₂ (xMin n r c₁ c₂)

/-- Definitional equation for `sigmaMin`. -/
theorem sigmaMin_def (n r c₁ c₂ : ℕ) :
    sigmaMin n r c₁ c₂ = sigmaIntervalLo n r c₂ (xMin n r c₁ c₂) := by rfl

/-- Maximum covered degree sum `\Sigma_{\max} = I^{x_{\max}}_1`. -/
noncomputable def sigmaMax (n r c₁ c₂ : ℕ) : ℝ :=
  sigmaIntervalHi r c₁ (xMax n r c₁ c₂)

/-- Definitional equation for `sigmaMax`. -/
theorem sigmaMax_def (n r c₁ c₂ : ℕ) :
    sigmaMax n r c₁ c₂ = sigmaIntervalHi r c₁ (xMax n r c₁ c₂) := by rfl

/-- When `overlapFinset n r c₁ c₂` is nonempty, `xMin` belongs to it. -/
theorem xMin_mem {n r c₁ c₂ : ℕ} (h : (overlapFinset n r c₁ c₂).Nonempty) :
    xMin n r c₁ c₂ ∈ overlapFinset n r c₁ c₂ := by
  rw [xMin_def]; split_ifs; exact Finset.min'_mem _ h

/-- When `overlapFinset n r c₁ c₂` is nonempty, `xMax` belongs to it. -/
theorem xMax_mem {n r c₁ c₂ : ℕ} (h : (overlapFinset n r c₁ c₂).Nonempty) :
    xMax n r c₁ c₂ ∈ overlapFinset n r c₁ c₂ := by
  rw [xMax_def]; split_ifs; exact Finset.max'_mem _ h

/-- Every element of `overlapFinset n r c₁ c₂` is at least `xMin`. -/
theorem xMin_le_of_mem {n r c₁ c₂ x : ℕ} (hx : x ∈ overlapFinset n r c₁ c₂) :
    xMin n r c₁ c₂ ≤ x := by
  have hne : (overlapFinset n r c₁ c₂).Nonempty := ⟨x, hx⟩
  rw [xMin_def]; split_ifs; exact Finset.min'_le _ _ hx

/-- Every element of `overlapFinset n r c₁ c₂` is at most `xMax`. -/
theorem le_xMax_of_mem {n r c₁ c₂ x : ℕ} (hx : x ∈ overlapFinset n r c₁ c₂) :
    x ≤ xMax n r c₁ c₂ := by
  have hne : (overlapFinset n r c₁ c₂).Nonempty := ⟨x, hx⟩
  rw [xMax_def]; split_ifs; exact Finset.le_max' _ _ hx

/-- When `overlapFinset n r c₁ c₂` is nonempty, `xMin ≤ xMax`. -/
theorem xMin_le_xMax {n r c₁ c₂ : ℕ} (h : (overlapFinset n r c₁ c₂).Nonempty) :
    xMin n r c₁ c₂ ≤ xMax n r c₁ c₂ :=
  xMin_le_of_mem (xMax_mem h)

/-- Convexity of `overlapQuad`: if `overlapQuad n r c₁ c₂ a ≤ 0` and `overlapQuad n r c₁ c₂ b ≤ 0`
with `a ≤ x ≤ b` in `ℤ`, then `overlapQuad n r c₁ c₂ x ≤ 0`. -/
theorem overlapQuad_le_zero_of_mem_Icc {n r c₁ c₂ : ℕ} {a b x : ℤ}
    (hax : a ≤ x) (hxb : x ≤ b)
    (ha : overlapQuad n r c₁ c₂ a ≤ 0) (hb : overlapQuad n r c₁ c₂ b ≤ 0) :
    overlapQuad n r c₁ c₂ x ≤ 0 := by
  rcases eq_or_lt_of_le (hax.trans hxb) with rfl | hab
  · have hxa : x = a := le_antisymm hxb hax; rwa [hxa]
  · have hid :
        (b - x) * overlapQuad n r c₁ c₂ a + (x - a) * overlapQuad n r c₁ c₂ b -
          (b - a) * overlapQuad n r c₁ c₂ x = (b - a) * (x - a) * (b - x) := by
      simp only [overlapQuad_def]; ring
    have h1 : (b - x) * overlapQuad n r c₁ c₂ a ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) ha
    have h2 : (x - a) * overlapQuad n r c₁ c₂ b ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) hb
    have h3 : 0 ≤ (b - a) * (x - a) * (b - x) :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have h4 : (b - a) * overlapQuad n r c₁ c₂ x ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right h4 (by omega)

/-- Every integer `x ∈ Finset.Icc (xMin n r c₁ c₂) (xMax n r c₁ c₂)` satisfies
`overlapQuad n r c₁ c₂ x ≤ 0` when `overlapFinset n r c₁ c₂` is nonempty. -/
theorem overlapQuad_le_zero_of_mem_Icc_xMin_xMax {n r c₁ c₂ x : ℕ}
    (hne : (overlapFinset n r c₁ c₂).Nonempty)
    (hx : x ∈ Finset.Icc (xMin n r c₁ c₂) (xMax n r c₁ c₂)) :
    overlapQuad n r c₁ c₂ x ≤ 0 := by
  rw [Finset.mem_Icc] at hx
  exact overlapQuad_le_zero_of_mem_Icc (by exact_mod_cast hx.1) (by exact_mod_cast hx.2)
    (mem_overlapFinset_iff.mp (xMin_mem hne)).2.2 (mem_overlapFinset_iff.mp (xMax_mem hne)).2.2

/-- Gluing realization over `[sigmaMin, sigmaMax]`: for even `r`, `1 ≤ c₂ ≤ c₁ < n`, and even `σ`
in `[sigmaMin n r c₁ c₂, sigmaMax n r c₁ c₂]` with nonempty `overlapFinset`, `simpleRegion`
contains a graphical sequence whose perturbation quotient dominates both
`partialPPStrict (h_{r/2})` and the non-edge lower bound `(n * (n - 1) - σ) / 2`. -/
theorem exists_large_partialPP_of_mem_Icc_sigmaMin_sigmaMax {n σ c₁ c₂ r : ℕ}
    (heven_r : Even r) (hc₂ : 1 ≤ c₂) (hc₁₂ : c₂ ≤ c₁) (hc₁ : c₁ < n)
    (hne : (overlapFinset n r c₁ c₂).Nonempty) (heven_σ : Even σ)
    (hσ : (σ : ℝ) ∈ Set.Icc (sigmaMin n r c₁ c₂) (sigmaMax n r c₁ c₂)) :
    ∃ D ∈ simpleRegion n σ c₁ c₂, IsGraphical D ∧
      partialPPStrict (halfGraphSeq (r / 2)) ≤ partialPPStrict D ∧
      ((n * (n - 1) - σ : ℕ) : ℝ) / 2 ≤ partialPPStrict D ∧
      ((n * (n - 1) - σ : ℕ) : ℝ) / 2 ≤ partialPP D := by
  have hmin := mem_overlapFinset_iff.mp (xMin_mem hne)
  have hmax := mem_overlapFinset_iff.mp (xMax_mem hne)
  have hstep : ∀ x ∈ Finset.Ico (xMin n r c₁ c₂) (xMax n r c₁ c₂),
      sigmaIntervalLo n r c₂ (x + 1) ≤ sigmaIntervalHi r c₁ x := fun x hx ↦
    (sigmaIntervalLo_succ_le_sigmaIntervalHi_iff n r c₁ c₂ x).mpr
      (overlapQuad_le_zero_of_mem_Icc_xMin_xMax hne
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hx).1, (Finset.mem_Ico.mp hx).2.le⟩))
  obtain ⟨x, hx_mem, hσ_mem⟩ := exists_mem_sigmaInterval_of_mem_Icc (xMin_le_xMax hne) hstep hσ
  rw [Finset.mem_Icc] at hx_mem
  obtain ⟨D, hD_mem, hD_gr, hD_half, hD_nonedge⟩ :=
    exists_large_partialPP_of_mem_sigmaInterval heven_r hc₂ hc₁₂ hc₁ (hmin.1.trans hx_mem.1)
      (by omega : x + r ≤ c₁ + 1) heven_σ hσ_mem
  exact ⟨D, hD_mem, hD_gr, hD_half, hD_nonedge, hD_nonedge.trans (partialPPStrict_le_partialPP D)⟩

/-- Exponential perturbation-quotient bound over `[sigmaMin, sigmaMax]` when `6 ≤ r` and `Even r`,
yielding both `2 ^ (r / 2) ≤ partialPP D` and `2 ^ ((r + 1) / 2) ≤ partialPP D`. -/
theorem exists_two_rpow_le_partialPP_of_mem_Icc_sigmaMin_sigmaMax {n σ c₁ c₂ r : ℕ}
    (hr : 6 ≤ r) (heven_r : Even r) (hc₂ : 1 ≤ c₂) (hc₁ : c₁ < n)
    (hne : (overlapFinset n r c₁ c₂).Nonempty) (heven_σ : Even σ)
    (hσ : (σ : ℝ) ∈ Set.Icc (sigmaMin n r c₁ c₂) (sigmaMax n r c₁ c₂)) :
    ∃ D ∈ simpleRegion n σ c₁ c₂, IsGraphical D ∧
      (2 : ℝ) ^ ((r : ℝ) / 2) ≤ partialPPStrict D ∧
      (2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) / 2) ≤ partialPPStrict D ∧
      (2 : ℝ) ^ ((r : ℝ) / 2) ≤ partialPP D ∧
      (2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) / 2) ≤ partialPP D := by
  have hmin := mem_overlapFinset_iff.mp (xMin_mem hne)
  have hmax := mem_overlapFinset_iff.mp (xMax_mem hne)
  have hstep : ∀ x ∈ Finset.Ico (xMin n r c₁ c₂) (xMax n r c₁ c₂),
      sigmaIntervalLo n r c₂ (x + 1) ≤ sigmaIntervalHi r c₁ x := fun x hx ↦
    (sigmaIntervalLo_succ_le_sigmaIntervalHi_iff n r c₁ c₂ x).mpr
      (overlapQuad_le_zero_of_mem_Icc_xMin_xMax hne
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hx).1, (Finset.mem_Ico.mp hx).2.le⟩))
  obtain ⟨x, hx_mem, hσ_mem⟩ := exists_mem_sigmaInterval_of_mem_Icc (xMin_le_xMax hne) hstep hσ
  rw [Finset.mem_Icc] at hx_mem
  exact exists_two_rpow_le_partialPP_of_mem_sigmaInterval hr heven_r hc₂ hc₁
    (hmin.1.trans hx_mem.1) (by omega : x + r ≤ c₁ + 1) heven_σ hσ_mem

end OverlapRoots

/-! ### Quantitative degree-sum bound and non-$P$-stability -/

section SigmaBound

/-- Shifted discriminant `Q(r) = (c₁ - c₂ - r)^2 - 4 * c₂ * (n - 1 - c₁) - 4 * r` of the
overlap quadratic `overlapQuad n r c₁ c₂`. -/
def overlapDiscriminant (n r c₁ c₂ : ℕ) : ℤ :=
  ((c₁ : ℤ) - c₂ - r) ^ 2 - 4 * c₂ * ((n : ℤ) - 1 - c₁) - 4 * r

/-- Definitional equation for `overlapDiscriminant`. -/
theorem overlapDiscriminant_def (n r c₁ c₂ : ℕ) :
    overlapDiscriminant n r c₁ c₂ =
      ((c₁ : ℤ) - c₂ - r) ^ 2 - 4 * c₂ * ((n : ℤ) - 1 - c₁) - 4 * r := by rfl

/-- Real cast of `overlapDiscriminant`. -/
@[simp, grind =]
theorem cast_overlapDiscriminant_real (n r c₁ c₂ : ℕ) :
    ((overlapDiscriminant n r c₁ c₂ : ℤ) : ℝ) =
      ((c₁ : ℝ) - c₂ - r) ^ 2 - 4 * c₂ * ((n : ℝ) - 1 - c₁) - 4 * r := by
  rw [overlapDiscriminant_def]; push_cast; ring

/-- Completed-square identity relating `overlapQuad` and `overlapDiscriminant`. -/
theorem four_mul_overlapQuad_eq (n r c₁ c₂ : ℕ) (x : ℤ) :
    4 * overlapQuad n r c₁ c₂ x =
      (2 * x - ((c₁ : ℤ) + c₂ - r)) ^ 2 - overlapDiscriminant n r c₁ c₂ := by
  rw [overlapQuad_def, overlapDiscriminant_def]; ring

private theorem sigmaMin_le_add_mul {n r c₁ c₂ : ℕ} (hc₂ : 1 ≤ c₂)
    (hne : (overlapFinset n r c₁ c₂).Nonempty) :
    sigmaMin n r c₁ c₂ ≤ ((xMin n r c₁ c₂ : ℝ) + r) * ((c₁ : ℝ) - c₂) + n * c₂ := by
  have hmem := mem_overlapFinset_iff.mp (xMin_mem hne)
  have hx_lo : (c₂ : ℝ) ≤ (xMin n r c₁ c₂ : ℝ) := by exact_mod_cast hmem.1
  have hx_hi : (xMin n r c₁ c₂ : ℝ) + r ≤ (c₁ : ℝ) + 1 := by
    exact_mod_cast (by omega : xMin n r c₁ c₂ + r ≤ c₁ + 1)
  have hquad : (overlapQuad n r c₁ c₂ (xMin n r c₁ c₂) : ℝ) ≤ 0 := by exact_mod_cast hmem.2.2
  rw [sigmaMin_def, sigmaIntervalLo_def]
  have hid :
      ((xMin n r c₁ c₂ : ℝ) + r) * ((c₁ : ℝ) - c₂) + n * c₂ -
          ((r : ℝ) ^ 2 / 2 + (xMin n r c₁ c₂ : ℝ) * ((xMin n r c₁ c₂ : ℝ) + 2 * r - 1) +
            2 * c₂ * ((n : ℝ) - xMin n r c₁ c₂ - r)) =
        -(overlapQuad n r c₁ c₂ (xMin n r c₁ c₂) : ℝ) +
          (r : ℝ) * ((c₁ : ℝ) - xMin n r c₁ c₂ - (r : ℝ) / 2 + 1) +
          ((xMin n r c₁ c₂ : ℝ) - c₂) := by
    rw [cast_overlapQuad_real]; push_cast; ring
  have hterm : 0 ≤ (r : ℝ) * ((c₁ : ℝ) - xMin n r c₁ c₂ - (r : ℝ) / 2 + 1) :=
    mul_nonneg (Nat.cast_nonneg r) (by linarith)
  linarith

private theorem mul_le_sigmaMax {n r c₁ c₂ : ℕ} (hne : (overlapFinset n r c₁ c₂).Nonempty) :
    (xMax n r c₁ c₂ : ℝ) * ((c₁ : ℝ) - c₂) + n * c₂ ≤ sigmaMax n r c₁ c₂ := by
  have hmem := mem_overlapFinset_iff.mp (xMax_mem hne)
  have hx_lo : (c₂ : ℝ) ≤ (xMax n r c₁ c₂ : ℝ) := by exact_mod_cast hmem.1
  have hquad : (overlapQuad n r c₁ c₂ (xMax n r c₁ c₂) : ℝ) ≤ 0 := by exact_mod_cast hmem.2.2
  rw [sigmaMax_def, sigmaIntervalHi_def]
  have hid :
      (r : ℝ) ^ 2 / 2 + (xMax n r c₁ c₂ : ℝ) * ((xMax n r c₁ c₂ : ℝ) + 2 * r - 1) +
          2 * (xMax n r c₁ c₂ : ℝ) * ((c₁ : ℝ) - xMax n r c₁ c₂ - r + 1) -
          ((xMax n r c₁ c₂ : ℝ) * ((c₁ : ℝ) - c₂) + n * c₂) =
        -(overlapQuad n r c₁ c₂ (xMax n r c₁ c₂) : ℝ) +
          (r : ℝ) * ((xMax n r c₁ c₂ : ℝ) - c₂ + (r : ℝ) / 2 + 1) +
          ((xMax n r c₁ c₂ : ℝ) - c₂) := by
    rw [cast_overlapQuad_real]; push_cast; ring
  have hterm : 0 ≤ (r : ℝ) * ((xMax n r c₁ c₂ : ℝ) - c₂ + (r : ℝ) / 2 + 1) :=
    mul_nonneg (Nat.cast_nonneg r) (by linarith)
  linarith

private theorem overlapDiscriminant_bounds {n r c₁ c₂ : ℕ} {β : ℝ}
    (hβ : 0 < β) (hc₁₂ : c₂ < c₁) (hc₁ : c₁ < n)
    (hβ_bound : (1 - β) * ((c₁ : ℝ) - c₂ + 1) ^ 2 ≥ 4 * (c₂ : ℝ) * ((n : ℝ) - 1 - c₁))
    (hr_bound : 3 * ((r : ℝ) + 3) ≤ β * ((c₁ : ℝ) - c₂)) :
    β ≤ 1 ∧
    3 * ((r : ℝ) + 3) ≤ (c₁ : ℝ) - c₂ ∧
    ((r : ℝ) + 3) ^ 2 < (overlapDiscriminant n r c₁ c₂ : ℝ) ∧
    (overlapDiscriminant n r c₁ c₂ : ℝ) < ((c₁ : ℝ) - c₂ - r + 2) ^ 2 := by
  set d : ℝ := (c₁ : ℝ) - c₂
  have hd_pos : 0 < d := sub_pos.mpr (by exact_mod_cast hc₁₂)
  have hc₂_nn : (0 : ℝ) ≤ c₂ := Nat.cast_nonneg c₂
  have hnc₁ : (0 : ℝ) ≤ (n : ℝ) - 1 - c₁ := by
    have : (c₁ : ℝ) + 1 ≤ n := by exact_mod_cast hc₁
    linarith
  have h4_nn : 0 ≤ 4 * (c₂ : ℝ) * ((n : ℝ) - 1 - c₁) := by positivity
  have hβ_le : β ≤ 1 := by
    have hprod : 0 ≤ (1 - β) * (d + 1) ^ 2 := h4_nn.trans hβ_bound
    linarith [nonneg_of_mul_nonneg_left hprod (sq_pos_of_pos (by linarith : 0 < d + 1))]
  have hd_ge : 3 * ((r : ℝ) + 3) ≤ d := by nlinarith only [hr_bound, hβ_le, hd_pos]
  have hQr_gt : ((r : ℝ) + 3) ^ 2 < (overlapDiscriminant n r c₁ c₂ : ℝ) := by
    rw [cast_overlapDiscriminant_real]
    have hβd1 : 3 * ((r : ℝ) + 3) * d ≤ (β * d) * d :=
      mul_le_mul_of_nonneg_right hr_bound hd_pos.le
    have hβ_extra : 0 < β * (2 * d + 1) := mul_pos hβ (by linarith)
    have hβ_expand : 3 * ((r : ℝ) + 3) * d < β * (d + 1) ^ 2 := by
      have : β * (d + 1) ^ 2 = (β * d) * d + β * (2 * d + 1) := by ring
      linarith
    have hsq_r : 0 ≤ (r : ℝ) ^ 2 := sq_nonneg (r : ℝ)
    have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hlin : (r : ℝ) * 10 + 10 < ((r : ℝ) + 7) * d := by nlinarith only [hd_ge, hr_nn]
    nlinarith only [hβ_bound, hβ_expand, hsq_r, hlin]
  have hQr_lt : (overlapDiscriminant n r c₁ c₂ : ℝ) < (d - r + 2) ^ 2 := by
    rw [cast_overlapDiscriminant_real]
    nlinarith only [hd_pos, h4_nn, Nat.cast_nonneg (α := ℝ) r]
  exact ⟨hβ_le, hd_ge, hQr_gt, hQr_lt⟩

private theorem mem_overlapFinset_of_real_bounds {n r c₁ c₂ : ℕ} {x : ℤ}
    (hc₂_gt : (c₂ : ℝ) - 1 < x) (hc₁_lt : (x : ℝ) < (c₁ : ℝ) - r + 1)
    (hr_le : r ≤ c₁ + 1) (hQr : 0 ≤ (overlapDiscriminant n r c₁ c₂ : ℝ))
    (habs : |2 * (x : ℝ) - ((c₁ : ℝ) + c₂ - r)| ≤ Real.sqrt (overlapDiscriminant n r c₁ c₂ : ℝ)) :
    x.toNat ∈ overlapFinset n r c₁ c₂ ∧ (x.toNat : ℝ) = x := by
  have hc₂_le : (c₂ : ℤ) ≤ x := by
    have : (c₂ : ℤ) - 1 < x := by exact_mod_cast hc₂_gt
    omega
  have hx_cast : (x.toNat : ℤ) = x :=
    Int.toNat_of_nonneg (le_trans (Int.natCast_nonneg c₂) hc₂_le)
  have hx_castR : (x.toNat : ℝ) = (x : ℝ) := by exact_mod_cast hx_cast
  have hx_c₂ : c₂ ≤ x.toNat := by exact_mod_cast hx_cast.symm ▸ hc₂_le
  have hx_c₁ : x.toNat ≤ c₁ + 1 - r := by
    have : (x : ℤ) < (c₁ : ℤ) + 1 - r + 1 := by
      exact_mod_cast (by linarith : (x : ℝ) < (c₁ : ℝ) + 1 - r + 1)
    omega
  have hx_quad : overlapQuad n r c₁ c₂ x.toNat ≤ 0 := by
    have h4 : 4 * (overlapQuad n r c₁ c₂ x.toNat : ℝ) ≤ 0 := by
      have hcast := congrArg (Int.cast (R := ℝ)) (four_mul_overlapQuad_eq n r c₁ c₂ x.toNat)
      push_cast at hcast
      rw [hcast, hx_castR]
      have hsq : (2 * (x : ℝ) - ((c₁ : ℝ) + c₂ - r)) ^ 2 ≤
          (Real.sqrt (overlapDiscriminant n r c₁ c₂ : ℝ)) ^ 2 := by
        rw [sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact habs
      have hRsq := Real.sq_sqrt hQr
      linarith
    exact_mod_cast (by linarith : (overlapQuad n r c₁ c₂ x.toNat : ℝ) ≤ 0)
  exact ⟨mem_overlapFinset_iff.mpr ⟨hx_c₂, hx_c₁, hx_quad⟩, hx_castR⟩

private theorem overlapFinset_nonempty_and_root_bounds {n r c₁ c₂ : ℕ} {β : ℝ}
    (hβ : 0 < β) (hc₁₂ : c₂ < c₁) (hc₁ : c₁ < n)
    (hβ_bound : (1 - β) * ((c₁ : ℝ) - c₂ + 1) ^ 2 ≥ 4 * (c₂ : ℝ) * ((n : ℝ) - 1 - c₁))
    (hr_bound : 3 * ((r : ℝ) + 3) ≤ β * ((c₁ : ℝ) - c₂)) :
    (overlapFinset n r c₁ c₂).Nonempty ∧
    2 * (r : ℝ) + 2 * (xMin n r c₁ c₂ : ℝ) - (1 + c₁ + c₂) ≤
      (r : ℝ) + 1 - Real.sqrt (overlapDiscriminant n r c₁ c₂ : ℝ) ∧
    Real.sqrt (overlapDiscriminant n r c₁ c₂ : ℝ) - ((r : ℝ) + 3) ≤
      2 * (xMax n r c₁ c₂ : ℝ) - (1 + c₁ + c₂) := by
  obtain ⟨_, hd_ge, hQr_gt, hQr_lt⟩ :=
    overlapDiscriminant_bounds hβ hc₁₂ hc₁ hβ_bound hr_bound
  set Qr : ℝ := (overlapDiscriminant n r c₁ c₂ : ℝ)
  set R : ℝ := Real.sqrt Qr
  have hQr_nn : 0 ≤ Qr := le_trans (sq_nonneg _) hQr_gt.le
  have hR_gt : (r : ℝ) + 3 < R := Real.lt_sqrt_of_sq_lt hQr_gt
  have hd_sub_pos : 0 ≤ (c₁ : ℝ) - c₂ - r + 2 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hR_lt : R < (c₁ : ℝ) - c₂ - r + 2 := by
    rw [← Real.sqrt_sq hd_sub_pos]
    exact Real.sqrt_lt_sqrt hQr_nn hQr_lt
  have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr_le_c₁ : r ≤ c₁ + 1 := by
    exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) c₂] : (r : ℝ) ≤ (c₁ : ℝ) + 1)
  set tMin : ℝ := ((c₁ : ℝ) + c₂ - r - R) / 2
  set xLoZ : ℤ := ⌈tMin⌉
  have hxLo_ge : tMin ≤ (xLoZ : ℝ) := Int.le_ceil tMin
  have hxLo_lt : (xLoZ : ℝ) < tMin + 1 := Int.ceil_lt_add_one tMin
  obtain ⟨hxLo_mem, hxLo_cast⟩ := mem_overlapFinset_of_real_bounds
    (by dsimp [tMin] at *; linarith) (by dsimp [tMin] at *; linarith) hr_le_c₁ hQr_nn
    (abs_le.mpr ⟨by dsimp [tMin] at *; linarith, by dsimp [tMin] at *; linarith⟩)
  set tMax : ℝ := ((c₁ : ℝ) + c₂ - r + R) / 2
  set xHiZ : ℤ := ⌊tMax⌋
  have hxHi_le : (xHiZ : ℝ) ≤ tMax := Int.floor_le tMax
  have hxHi_gt : tMax - 1 < (xHiZ : ℝ) := Int.sub_one_lt_floor tMax
  obtain ⟨hxHi_mem, hxHi_cast⟩ := mem_overlapFinset_of_real_bounds
    (by dsimp [tMax] at *; linarith) (by dsimp [tMax] at *; linarith) hr_le_c₁ hQr_nn
    (abs_le.mpr ⟨by dsimp [tMax] at *; linarith, by dsimp [tMax] at *; linarith⟩)
  have hmin_le : (xMin n r c₁ c₂ : ℝ) ≤ xLoZ := by
    rw [← hxLo_cast]; exact_mod_cast xMin_le_of_mem hxLo_mem
  have hmax_ge : (xHiZ : ℝ) ≤ xMax n r c₁ c₂ := by
    rw [← hxHi_cast]; exact_mod_cast le_xMax_of_mem hxHi_mem
  exact ⟨⟨xLoZ.toNat, hxLo_mem⟩, by dsimp [tMin] at *; linarith, by dsimp [tMax] at *; linarith⟩

private theorem eps_bound_of_discriminant {n r c₁ c₂ : ℕ} {β : ℝ}
    (hβ : 0 < β) (hc₁₂ : c₂ < c₁) (hc₁ : c₁ < n)
    (hβ_bound : (1 - β) * ((c₁ : ℝ) - c₂ + 1) ^ 2 ≥ 4 * (c₂ : ℝ) * ((n : ℝ) - 1 - c₁))
    (hr_bound : 3 * ((r : ℝ) + 3) ≤ β * ((c₁ : ℝ) - c₂)) :
    Real.sqrt (regionDiscriminant n c₁ c₂ : ℝ) -
        (Real.sqrt (overlapDiscriminant n r c₁ c₂ : ℝ) - ((r : ℝ) + 3)) ≤
      3 * ((r : ℝ) + 3) / (β * ((c₁ : ℝ) - c₂)) *
        Real.sqrt (regionDiscriminant n c₁ c₂ : ℝ) := by
  obtain ⟨_, hd_ge, hQr_gt, _⟩ :=
    overlapDiscriminant_bounds hβ hc₁₂ hc₁ hβ_bound hr_bound
  set d : ℝ := (c₁ : ℝ) - c₂
  set Q : ℝ := (regionDiscriminant n c₁ c₂ : ℝ)
  set Qr : ℝ := (overlapDiscriminant n r c₁ c₂ : ℝ)
  have hd_pos : 0 < d := sub_pos.mpr (by exact_mod_cast hc₁₂)
  have hQ_eq : Q = (d + 1) ^ 2 - 4 * (c₂ : ℝ) * ((n : ℝ) - 1 - c₁) := by
    dsimp [Q, d]; rw [cast_regionDiscriminant_real]
  have hQ_ge : β * (d + 1) ^ 2 ≤ Q := by linarith
  have hQ_pos : 0 < Q := lt_of_lt_of_le (mul_pos hβ (sq_pos_of_pos (by linarith))) hQ_ge
  have hQ_le : Q ≤ (d + 1) ^ 2 := by
    have hc₂_nn : (0 : ℝ) ≤ c₂ := Nat.cast_nonneg c₂
    have hnc₁ : (0 : ℝ) ≤ (n : ℝ) - 1 - c₁ := by
      have : (c₁ : ℝ) + 1 ≤ n := by exact_mod_cast hc₁
      linarith
    have h4 : 0 ≤ 4 * (c₂ : ℝ) * ((n : ℝ) - 1 - c₁) := by positivity
    linarith
  have hsqrtQ_pos : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ_pos
  have hsqrtQ_le : Real.sqrt Q ≤ d + 1 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ d + 1)]
    exact Real.sqrt_le_sqrt hQ_le
  have hQr_nn : 0 ≤ Qr := le_trans (sq_nonneg _) hQr_gt.le
  have hsqrtQr_nn : 0 ≤ Real.sqrt Qr := Real.sqrt_nonneg _
  have hsum_pos : 0 < Real.sqrt Q + Real.sqrt Qr := by linarith
  have hdiff_sq :
      (Real.sqrt Q - Real.sqrt Qr) * (Real.sqrt Q + Real.sqrt Qr) = Q - Qr := by
    calc (Real.sqrt Q - Real.sqrt Qr) * (Real.sqrt Q + Real.sqrt Qr)
        = (Real.sqrt Q) ^ 2 - (Real.sqrt Qr) ^ 2 := by ring
      _ = Q - Qr := by rw [Real.sq_sqrt hQ_pos.le, Real.sq_sqrt hQr_nn]
  have hQ_sub : Q - Qr = (r + 1) * (2 * d + 1 - r) + 4 * r := by
    dsimp [Q, Qr, d]; rw [cast_regionDiscriminant_real, cast_overlapDiscriminant_real]; ring
  have hdiff_le : Real.sqrt Q - Real.sqrt Qr ≤ (Q - Qr) / Real.sqrt Q := by
    rw [eq_div_of_mul_eq hsum_pos.ne' hdiff_sq]
    have hQ_sub_nn : 0 ≤ Q - Qr := by
      rw [hQ_sub]; nlinarith only [hd_ge, Nat.cast_nonneg (α := ℝ) r]
    exact div_le_div_of_nonneg_left hQ_sub_nn hsqrtQ_pos (by linarith)
  have hnum_le : ((r : ℝ) + 3) * Real.sqrt Q + (Q - Qr) ≤ 3 * ((r : ℝ) + 3) * d := by
    rw [hQ_sub]
    have h1 : ((r : ℝ) + 3) * Real.sqrt Q ≤ ((r : ℝ) + 3) * (d + 1) :=
      mul_le_mul_of_nonneg_left hsqrtQ_le (by linarith [Nat.cast_nonneg (α := ℝ) r])
    nlinarith only [h1, hd_ge, Nat.cast_nonneg (α := ℝ) r, sq_nonneg (r : ℝ)]
  have hstep1 :
      Real.sqrt Q - (Real.sqrt Qr - ((r : ℝ) + 3)) ≤ 3 * ((r : ℝ) + 3) * d / Real.sqrt Q := by
    rw [le_div_iff₀ hsqrtQ_pos]
    have hmul : (Real.sqrt Q - Real.sqrt Qr) * Real.sqrt Q ≤ Q - Qr :=
      (le_div_iff₀ hsqrtQ_pos).mp hdiff_le
    linarith
  have hstep2 :
      3 * ((r : ℝ) + 3) * d / Real.sqrt Q ≤ 3 * ((r : ℝ) + 3) / (β * d) * Real.sqrt Q := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hsqrtQ_pos (mul_pos hβ hd_pos)]
    have hmul1 : d * (β * d) ≤ β * (d + 1) ^ 2 := by
      rw [show d * (β * d) = β * (d * d) by ring]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hd_pos] : d * d ≤ (d + 1) ^ 2) hβ.le
    have hmul2 : 3 * ((r : ℝ) + 3) * d * (β * d) ≤ 3 * ((r : ℝ) + 3) * (β * (d + 1) ^ 2) := by
      rw [mul_assoc (3 * ((r : ℝ) + 3)) d (β * d)]
      exact mul_le_mul_of_nonneg_left hmul1 (by positivity)
    have hmul3 : 3 * ((r : ℝ) + 3) * (β * (d + 1) ^ 2) ≤ 3 * ((r : ℝ) + 3) * Q :=
      mul_le_mul_of_nonneg_left hQ_ge (by positivity)
    rw [mul_assoc (3 * ((r : ℝ) + 3)) (Real.sqrt Q) (Real.sqrt Q), Real.mul_self_sqrt hQ_pos.le]
    exact hmul2.trans hmul3
  exact hstep1.trans hstep2

private theorem mem_Icc_sigmaMin_sigmaMax_of_sigma_bound {n σ c₁ c₂ r : ℕ} {β : ℝ}
    (hβ : 0 < β) (hc₂ : 1 ≤ c₂) (hc₁₂ : c₂ < c₁) (hc₁ : c₁ < n)
    (hβ_bound : (1 - β) * ((c₁ : ℝ) - c₂ + 1) ^ 2 ≥ 4 * (c₂ : ℝ) * ((n : ℝ) - 1 - c₁))
    (hσ_bound : |((σ : ℝ) - n * c₂) / (((c₁ : ℝ) - c₂) / 2) - (1 + c₁ + c₂)| ≤
      (1 - 3 * ((r : ℝ) + 3) / (β * ((c₁ : ℝ) - c₂))) *
        Real.sqrt (regionDiscriminant n c₁ c₂)) :
    (overlapFinset n r c₁ c₂).Nonempty ∧
    (σ : ℝ) ∈ Set.Icc (sigmaMin n r c₁ c₂) (sigmaMax n r c₁ c₂) := by
  set d : ℝ := (c₁ : ℝ) - c₂
  have hd_pos : 0 < d := sub_pos.mpr (by exact_mod_cast hc₁₂)
  have hQ_pos : 0 < (regionDiscriminant n c₁ c₂ : ℝ) := by
    rw [cast_regionDiscriminant_real]
    have hsq_pos : 0 < β * (d + 1) ^ 2 := mul_pos hβ (sq_pos_of_pos (by linarith))
    dsimp [d] at hsq_pos; linarith
  have hsqrtQ_pos : 0 < Real.sqrt (regionDiscriminant n c₁ c₂ : ℝ) := Real.sqrt_pos.mpr hQ_pos
  have h1_sub_nn : 0 ≤ 1 - 3 * ((r : ℝ) + 3) / (β * d) :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hσ_bound) hsqrtQ_pos
  have hr_bound : 3 * ((r : ℝ) + 3) ≤ β * d :=
    (div_le_one (mul_pos hβ hd_pos)).mp (by linarith)
  obtain ⟨hne, hmin_bound, hmax_bound⟩ :=
    overlapFinset_nonempty_and_root_bounds hβ hc₁₂ hc₁ hβ_bound hr_bound
  have heps := eps_bound_of_discriminant hβ hc₁₂ hc₁ hβ_bound hr_bound
  have hσ_abs := abs_le.mp hσ_bound
  have hd2_pos : 0 < d / 2 := by linarith
  have hmul_lo : ((xMin n r c₁ c₂ : ℝ) + r) * d + n * c₂ ≤ σ := by
    have h1 : 2 * (r : ℝ) + 2 * (xMin n r c₁ c₂ : ℝ) ≤ ((σ : ℝ) - n * c₂) / (d / 2) := by
      linarith
    have h2 := (le_div_iff₀ hd2_pos).mp h1
    linarith
  have hmul_hi : (σ : ℝ) ≤ (xMax n r c₁ c₂ : ℝ) * d + n * c₂ := by
    have h1 : ((σ : ℝ) - n * c₂) / (d / 2) ≤ 2 * (xMax n r c₁ c₂ : ℝ) := by linarith
    have h2 := (div_le_iff₀ hd2_pos).mp h1
    linarith
  exact ⟨hne, (sigmaMin_le_add_mul hc₂ hne).trans hmul_lo, hmul_hi.trans (mul_le_sigmaMax hne)⟩

private theorem nonedge_bound_of_sigma_bound {n σ c₁ c₂ r : ℕ} {β : ℝ}
    (hβ : 0 < β) (hc₁₂ : c₂ < c₁) (hc₁ : c₁ < n)
    (hβ_bound : (1 - β) * ((c₁ : ℝ) - c₂ + 1) ^ 2 ≥ 4 * (c₂ : ℝ) * ((n : ℝ) - 1 - c₁))
    (hσ_bound : |((σ : ℝ) - n * c₂) / (((c₁ : ℝ) - c₂) / 2) - (1 + c₁ + c₂)| ≤
      (1 - 3 * ((r : ℝ) + 3) / (β * ((c₁ : ℝ) - c₂))) *
        Real.sqrt (regionDiscriminant n c₁ c₂)) :
    81 / 4 ≤ ((n : ℝ) * ((n : ℝ) - 1) - (σ : ℝ)) / 2 := by
  set d : ℝ := (c₁ : ℝ) - c₂
  have hd_pos : 0 < d := sub_pos.mpr (by exact_mod_cast hc₁₂)
  have hc₂_nn : (0 : ℝ) ≤ c₂ := Nat.cast_nonneg c₂
  have hnc₁ : (0 : ℝ) ≤ (n : ℝ) - 1 - c₁ := by
    have : (c₁ : ℝ) + 1 ≤ n := by exact_mod_cast hc₁
    linarith
  have h4_nn : 0 ≤ 4 * (c₂ : ℝ) * ((n : ℝ) - 1 - c₁) := by positivity
  have hβ_le : β ≤ 1 := by
    have hprod : 0 ≤ (1 - β) * (d + 1) ^ 2 := h4_nn.trans hβ_bound
    linarith [nonneg_of_mul_nonneg_left hprod (sq_pos_of_pos (by linarith : 0 < d + 1))]
  have hQ_pos : 0 < (regionDiscriminant n c₁ c₂ : ℝ) := by
    rw [cast_regionDiscriminant_real]
    have hsq_pos : 0 < β * (d + 1) ^ 2 := mul_pos hβ (sq_pos_of_pos (by linarith))
    dsimp [d] at hsq_pos; linarith
  have hsqrtQ_pos : 0 < Real.sqrt (regionDiscriminant n c₁ c₂ : ℝ) := Real.sqrt_pos.mpr hQ_pos
  have hQ_le : (regionDiscriminant n c₁ c₂ : ℝ) ≤ (d + 1) ^ 2 := by
    rw [cast_regionDiscriminant_real]; linarith
  have hsqrtQ_le : Real.sqrt (regionDiscriminant n c₁ c₂ : ℝ) ≤ d + 1 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ d + 1)]
    exact Real.sqrt_le_sqrt hQ_le
  set eps : ℝ := 3 * ((r : ℝ) + 3) / (β * d)
  have h1_sub_nn : 0 ≤ 1 - eps :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hσ_bound) hsqrtQ_pos
  have hr_bound : 3 * ((r : ℝ) + 3) ≤ β * d :=
    (div_le_one (mul_pos hβ hd_pos)).mp (by linarith)
  have hd_ge : 9 ≤ d := by nlinarith only [hr_bound, hβ_le, hd_pos, Nat.cast_nonneg (α := ℝ) r]
  have heps_d : 9 ≤ eps * d := by
    have heq : eps * d = 3 * ((r : ℝ) + 3) / β := by dsimp [eps]; field_simp
    rw [heq, le_div_iff₀ hβ]
    nlinarith only [hβ_le, hβ, Nat.cast_nonneg (α := ℝ) r]
  have hσ_hi :
      (σ : ℝ) ≤ n * c₂ + (d / 2) * (1 + c₁ + c₂ + (1 - eps) * (d + 1)) := by
    have h1 := (abs_le.mp hσ_bound).2
    have hmul : (1 - eps) * Real.sqrt (regionDiscriminant n c₁ c₂ : ℝ) ≤ (1 - eps) * (d + 1) :=
      mul_le_mul_of_nonneg_left hsqrtQ_le h1_sub_nn
    have h2 : ((σ : ℝ) - n * c₂) / (d / 2) ≤ 1 + c₁ + c₂ + (1 - eps) * (d + 1) := by linarith
    have h3 := (div_le_iff₀ (by linarith : 0 < d / 2)).mp h2
    linarith
  have hid :
      (n : ℝ) * ((n : ℝ) - 1) - (n * c₂ + (d / 2) * (1 + c₁ + c₂ + (1 - eps) * (d + 1))) =
        ((n : ℝ) - 1 - c₁) * ((n : ℝ) + d) + (eps * d) * (d + 1) / 2 := by
    dsimp [d]; ring
  have hrem1 : 0 ≤ ((n : ℝ) - 1 - c₁) * ((n : ℝ) + d) := mul_nonneg hnc₁ (by positivity)
  have hrem2 : 81 / 2 ≤ (eps * d) * (d + 1) / 2 := by nlinarith only [heps_d, hd_ge]
  linarith

/-- Quantitative non-$P$-stability threshold (Theorem 1.6): under the $\beta$-discriminant bound
and $\varepsilon$-degree-sum concentration with $\varepsilon = 3(r + 3)/(\beta(c_1 - c_2))$,
`simpleRegion n σ c₁ c₂` contains a graphical sequence `D` satisfying
`(2 : ℝ) ^ ((r : ℝ) / 2) ≤ partialPP D`. -/
theorem exists_large_partialPP_of_sigma_bound {n σ c₁ c₂ r : ℕ} {β : ℝ}
    (hβ : 0 < β) (hc₂ : 1 ≤ c₂) (hc₁₂ : c₂ < c₁) (hc₁ : c₁ < n) (hσ_even : Even σ)
    (hβ_bound : (1 - β) * ((c₁ : ℝ) - c₂ + 1) ^ 2 ≥ 4 * (c₂ : ℝ) * ((n : ℝ) - 1 - c₁))
    (hσ_bound : |((σ : ℝ) - n * c₂) / (((c₁ : ℝ) - c₂) / 2) - (1 + c₁ + c₂)| ≤
      (1 - 3 * ((r : ℝ) + 3) / (β * ((c₁ : ℝ) - c₂))) *
        Real.sqrt (regionDiscriminant n c₁ c₂)) :
    ∃ D ∈ simpleRegion n σ c₁ c₂, IsGraphical D ∧ (2 : ℝ) ^ ((r : ℝ) / 2) ≤ partialPP D := by
  have hQ_nn : 0 ≤ Real.sqrt (regionDiscriminant n c₁ c₂ : ℝ) := Real.sqrt_nonneg _
  have hβd_pos : 0 < β * ((c₁ : ℝ) - c₂) :=
    mul_pos hβ (sub_pos.mpr (by exact_mod_cast hc₁₂))
  have hrelax : ∀ {r' : ℕ}, r' ≤ r →
      |((σ : ℝ) - n * c₂) / (((c₁ : ℝ) - c₂) / 2) - (1 + c₁ + c₂)| ≤
        (1 - 3 * ((r' : ℝ) + 3) / (β * ((c₁ : ℝ) - c₂))) *
          Real.sqrt (regionDiscriminant n c₁ c₂) := by
    intro r' hr'
    have hr'_real : (r' : ℝ) ≤ r := by exact_mod_cast hr'
    have heps : 3 * ((r' : ℝ) + 3) / (β * ((c₁ : ℝ) - c₂)) ≤
        3 * ((r : ℝ) + 3) / (β * ((c₁ : ℝ) - c₂)) :=
      div_le_div_of_nonneg_right (by linarith) hβd_pos.le
    exact hσ_bound.trans (mul_le_mul_of_nonneg_right (by linarith) hQ_nn)
  by_cases hr5 : r ≤ 5
  · obtain ⟨hne0, hσ_mem0⟩ :=
      mem_Icc_sigmaMin_sigmaMax_of_sigma_bound hβ hc₂ hc₁₂ hc₁ hβ_bound (hrelax (Nat.zero_le r))
    obtain ⟨D, hD_mem, hD_gr, _, _, hD_nonedge⟩ :=
      exists_large_partialPP_of_mem_Icc_sigmaMin_sigmaMax
        (⟨0, rfl⟩ : Even 0) hc₂ hc₁₂.le hc₁ hne0 hσ_even hσ_mem0
    have hnonedge := nonedge_bound_of_sigma_bound hβ hc₁₂ hc₁ hβ_bound hσ_bound
    have hσ_le : σ ≤ n * (n - 1) := by
      have hmem := mem_simpleRegion_iff.mp hD_mem
      have hsum : ∑ i : Fin n, D i ≤ ∑ _i : Fin n, (n - 1) :=
        Finset.sum_le_sum fun i _ ↦ by have := (hmem.2.1 i).2; omega
      simpa [hmem.2.2, Finset.sum_const, Fintype.card_fin, smul_eq_mul] using hsum
    have hcast_nonedge :
        ((n * (n - 1) - σ : ℕ) : ℝ) / 2 = ((n : ℝ) * ((n : ℝ) - 1) - (σ : ℝ)) / 2 := by
      rw [Nat.cast_sub hσ_le, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hpow_le : (2 : ℝ) ^ ((r : ℝ) / 2) ≤ 81 / 4 := by
      have hr_real : (r : ℝ) / 2 ≤ (5 : ℝ) / 2 := by
        have : (r : ℝ) ≤ 5 := by exact_mod_cast hr5
        linarith
      have h2 : (2 : ℝ) ^ ((5 : ℝ) / 2) ≤ 81 / 4 := by
        rw [← sq_le_sq₀ (by positivity) (by norm_num)]
        have hsq : ((2 : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 = 2 ^ 5 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
        rw [hsq]; norm_num
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr_real).trans h2
    exact ⟨D, hD_mem, hD_gr, by linarith⟩
  · push Not at hr5
    rcases Nat.even_or_odd r with hev | hodd
    · obtain ⟨hne, hσ_mem⟩ :=
        mem_Icc_sigmaMin_sigmaMax_of_sigma_bound hβ hc₂ hc₁₂ hc₁ hβ_bound (hrelax le_rfl)
      obtain ⟨D, hD_mem, hD_gr, _, _, hD_pp, _⟩ :=
        exists_two_rpow_le_partialPP_of_mem_Icc_sigmaMin_sigmaMax hr5 hev hc₂ hc₁ hne hσ_even
          hσ_mem
      exact ⟨D, hD_mem, hD_gr, hD_pp⟩
    · obtain ⟨k, rfl⟩ := hodd
      have hr6 : 6 ≤ 2 * k + 1 - 1 := by omega
      have hev' : Even (2 * k + 1 - 1) := ⟨k, by omega⟩
      obtain ⟨hne, hσ_mem⟩ :=
        mem_Icc_sigmaMin_sigmaMax_of_sigma_bound hβ hc₂ hc₁₂ hc₁ hβ_bound
          (hrelax (Nat.sub_le (2 * k + 1) 1))
      obtain ⟨D, hD_mem, hD_gr, _, _, _, hD_pp⟩ :=
        exists_two_rpow_le_partialPP_of_mem_Icc_sigmaMin_sigmaMax hr6 hev' hc₂ hc₁ hne hσ_even
          hσ_mem
      rw [show 2 * k + 1 - 1 + 1 = 2 * k + 1 by omega] at hD_pp
      exact ⟨D, hD_mem, hD_gr, hD_pp⟩

private theorem polynomial_eval_le_pow (p : Polynomial ℝ) :
    ∃ M : ℕ, ∀ n : ℕ, 2 ≤ n → p.eval (n : ℝ) ≤ (n : ℝ) ^ (M + p.natDegree) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (∑ i ∈ p.support, |p.coeff i|)
  refine ⟨M, fun n hn2 ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have heval : p.eval (n : ℝ) ≤ (∑ i ∈ p.support, |p.coeff i|) * (n : ℝ) ^ p.natDegree := by
    rw [Polynomial.eval_eq_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    calc p.coeff i * (n : ℝ) ^ i
        ≤ |p.coeff i| * (n : ℝ) ^ i :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hn_nn i)
      _ ≤ |p.coeff i| * (n : ℝ) ^ p.natDegree :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hn1 (Polynomial.le_natDegree_of_mem_supp i hi)) (abs_nonneg _)
  have hM_le : (M : ℝ) ≤ (n : ℝ) ^ M :=
    (by exact_mod_cast M.lt_two_pow_self.le : (M : ℝ) ≤ (2 : ℝ) ^ M).trans
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn2) M)
  calc p.eval (n : ℝ)
      ≤ (M : ℝ) * (n : ℝ) ^ p.natDegree :=
        heval.trans (mul_le_mul_of_nonneg_right hM (pow_nonneg hn_nn _))
    _ ≤ (n : ℝ) ^ M * (n : ℝ) ^ p.natDegree :=
        mul_le_mul_of_nonneg_right hM_le (pow_nonneg hn_nn _)
    _ = (n : ℝ) ^ (M + p.natDegree) := (pow_add (n : ℝ) M p.natDegree).symm

/-- Infinite-family non-$P$-stability criterion (Remark 1.7): for fixed `β > 0`, if for every
polynomial degree `d` there is an index `n` satisfying the quantitative discriminant and
degree-sum hypotheses with `(n : ℝ) ^ d < (2 : ℝ) ^ ((r n : ℝ) / 2)`, then the family
`fun n ↦ simpleRegion n (σ n) (c₁ n) (c₂ n)` is not `$P$-stable`. -/
theorem not_isPStable_of_sigma_bound (σ c₁ c₂ r : ℕ → ℕ) {β : ℝ} (hβ : 0 < β)
    (h : ∀ d : ℕ, ∃ n : ℕ, 1 ≤ c₂ n ∧ c₂ n < c₁ n ∧ c₁ n < n ∧ Even (σ n) ∧
      (1 - β) * ((c₁ n : ℝ) - c₂ n + 1) ^ 2 ≥ 4 * (c₂ n : ℝ) * ((n : ℝ) - 1 - c₁ n) ∧
      |((σ n : ℝ) - n * c₂ n) / (((c₁ n : ℝ) - c₂ n) / 2) - (1 + c₁ n + c₂ n)| ≤
        (1 - 3 * ((r n : ℝ) + 3) / (β * ((c₁ n : ℝ) - c₂ n))) *
          Real.sqrt (regionDiscriminant n (c₁ n) (c₂ n)) ∧
      (n : ℝ) ^ d < (2 : ℝ) ^ ((r n : ℝ) / 2)) :
    ¬ IsPStable (fun n ↦ simpleRegion n (σ n) (c₁ n) (c₂ n)) := by
  rw [isPStable_iff]
  rintro ⟨p, hp⟩
  obtain ⟨M, hM⟩ := polynomial_eval_le_pow p
  obtain ⟨n, hc₂, hc₁₂, hc₁, hσ_ev, hβ_b, hσ_b, hgrow⟩ := h (M + p.natDegree)
  obtain ⟨D, hD_mem, hD_gr, hD_pp⟩ :=
    exists_large_partialPP_of_sigma_bound hβ hc₂ hc₁₂ hc₁ hσ_ev hβ_b hσ_b
  have hpoly_le := hM n (by omega)
  have hle := (isPolyStable_iff _ _).mp hp n D hD_mem hD_gr
  linarith

end SigmaBound

/-! ### Concrete nontrivial witnesses -/

section Witness

private theorem six_mul_sq_add_le_pow {m : ℕ} (hm : 9 ≤ m) : 6 * (m ^ 2 + 3) + 3 ≤ 2 ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : 2 ^ (9 + (k + 1)) = 2 * 2 ^ (9 + k) := by ring
    have h2 : 6 * ((9 + (k + 1)) ^ 2 + 3) + 3 ≤ 2 * (6 * ((9 + k) ^ 2 + 3) + 3) := by nlinarith
    omega

/-- Concrete nontrivial witness on `Fin 100` instantiating all hypotheses of the quantitative
degree-sum bound with odd `r = 7` (`n = 100, σ = 5050, c₁ = 99, c₂ = 1, β = 1/2`). -/
theorem exists_sigma_bound_fin100_witness :
    Nontrivial (Fin 100) ∧
    (1 - (1 / 2 : ℝ)) * ((99 : ℝ) - 1 + 1) ^ 2 ≥ 4 * (1 : ℝ) * ((100 : ℝ) - 1 - 99) ∧
    |((5050 : ℝ) - 100 * 1) / (((99 : ℝ) - 1) / 2) - (1 + 99 + 1)| ≤
      (1 - 3 * ((7 : ℝ) + 3) / ((1 / 2 : ℝ) * ((99 : ℝ) - 1))) *
        Real.sqrt (regionDiscriminant 100 99 1) ∧
    ∃ D ∈ simpleRegion 100 5050 99 1, IsGraphical D ∧
      (2 : ℝ) ^ ((7 : ℝ) / 2) ≤ partialPP D := by
  have hQ : (regionDiscriminant 100 99 1 : ℝ) = 99 ^ 2 := by
    rw [cast_regionDiscriminant_real]; norm_num
  refine ⟨inferInstance, by norm_num, ?_, ?_⟩
  · rw [hQ, Real.sqrt_sq (by norm_num)]; norm_num
  · refine exists_large_partialPP_of_sigma_bound (n := 100) (σ := 5050) (c₁ := 99) (c₂ := 1)
      (r := 7) (β := 1 / 2) (by norm_num) (by decide) (by decide) (by decide) ⟨2525, rfl⟩
      (by norm_num) ?_
    rw [hQ, Real.sqrt_sq (by norm_num)]; norm_num

/-- Concrete infinite-family witness instantiating `not_isPStable_of_sigma_bound` along
`r n = (Nat.log 2 n) ^ 2` with `c₁ n = n - 2`, `c₂ n = 1`, `β = 1 / 2`. -/
theorem exists_not_isPStable_sigma_bound_witness :
    ∃ σ c₁ c₂ : ℕ → ℕ, ¬ IsPStable (fun n ↦ simpleRegion n (σ n) (c₁ n) (c₂ n)) := by
  let r : ℕ → ℕ := fun n ↦ (Nat.log 2 n) ^ 2
  let c₁ : ℕ → ℕ := fun n ↦ n - 2
  let c₂ : ℕ → ℕ := fun _ ↦ 1
  let σ : ℕ → ℕ := fun n ↦ n + (n - 3) * (n / 2)
  refine ⟨σ, c₁, c₂, not_isPStable_of_sigma_bound σ c₁ c₂ r (β := 1 / 2) (by norm_num) fun d ↦ ?_⟩
  let m : ℕ := max 9 (2 * d + 1)
  have hm9 : 9 ≤ m := le_max_left _ _
  have hmd : 2 * d + 1 ≤ m := le_max_right _ _
  let n : ℕ := 2 ^ m
  have hn_pow : n = 2 ^ m := rfl
  have hm_poly : 6 * (m ^ 2 + 3) + 3 ≤ n := hn_pow ▸ six_mul_sq_add_le_pow hm9
  have h29 : 512 ≤ n :=
    (by norm_num : 512 ≤ 2 ^ 9).trans (Nat.pow_le_pow_right (by norm_num) hm9)
  have h4div : 4 ∣ n := by
    have : m = (m - 2) + 2 := by omega
    rw [hn_pow, this, pow_add]
    exact ⟨2 ^ (m - 2), by ring⟩
  obtain ⟨t, ht⟩ := h4div
  have hσ_even : Even (σ n) := by
    dsimp [σ]
    rw [show n / 2 = 2 * t by omega]
    exact ⟨2 * t + (n - 3) * t, by rw [ht]; ring⟩
  have hlog : Nat.log 2 n = m := Nat.log_pow (by norm_num) m
  have hc₁_eq : (c₁ n : ℝ) = (n : ℝ) - 2 := by
    dsimp [c₁]; rw [Nat.cast_sub (by omega)]; norm_num
  have hr_real : (r n : ℝ) = (m : ℝ) ^ 2 := by
    dsimp [r]; rw [hlog]; push_cast; ring
  refine ⟨n, le_rfl, by dsimp [c₁, c₂]; omega, by dsimp [c₁]; omega, hσ_even, ?_, ?_, ?_⟩
  · dsimp [c₂]; rw [hc₁_eq]
    have hn_real : (512 : ℝ) ≤ n := by exact_mod_cast h29
    nlinarith
  · have hndiv : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
      have h2div : 2 ∣ n := ⟨2 * t, by omega⟩
      rw [Nat.cast_div h2div (by norm_num)]; norm_num
    have hσ_eq : (σ n : ℝ) = (n : ℝ) + ((n : ℝ) - 3) * ((n : ℝ) / 2) := by
      dsimp [σ]; push_cast [Nat.cast_sub (by omega : 3 ≤ n)]; rw [hndiv]
    have hne : ((n : ℝ) - 3) / 2 ≠ 0 := by
      have hn_real : (512 : ℝ) ≤ n := by exact_mod_cast h29
      linarith
    have hlhs :
        ((σ n : ℝ) - n * c₂ n) / (((c₁ n : ℝ) - c₂ n) / 2) - (1 + c₁ n + c₂ n) = 0 := by
      dsimp [c₂]; rw [hc₁_eq, hσ_eq]
      push_cast
      rw [show (n : ℝ) + ((n : ℝ) - 3) * ((n : ℝ) / 2) - (n : ℝ) * 1 =
          (n : ℝ) * (((n : ℝ) - 3) / 2) by ring,
        show ((n : ℝ) - 2 - 1) / 2 = ((n : ℝ) - 3) / 2 by ring,
        mul_div_cancel_right₀ _ hne]
      ring
    rw [hlhs, abs_zero]
    have heps_le : 3 * ((r n : ℝ) + 3) / ((1 / 2 : ℝ) * ((c₁ n : ℝ) - c₂ n)) ≤ 1 := by
      dsimp [c₂]; rw [hc₁_eq, hr_real]; push_cast
      have hden : 0 < (1 / 2 : ℝ) * ((n : ℝ) - 3) := by
        have hn_real : (512 : ℝ) ≤ n := by exact_mod_cast h29
        linarith
      rw [show (n : ℝ) - 2 - 1 = (n : ℝ) - 3 by ring, div_le_one hden]
      have hcast : 6 * ((m : ℝ) ^ 2 + 3) + 3 ≤ (n : ℝ) := by exact_mod_cast hm_poly
      linarith
    exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  · rw [hr_real]
    have hn_cast : (n : ℝ) ^ d = (2 : ℝ) ^ ((m * d : ℕ) : ℝ) := by
      rw [hn_pow, Real.rpow_natCast]; push_cast; rw [← pow_mul]
    rw [hn_cast]
    refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
    have hexp : 2 * (m * d) < m ^ 2 := by nlinarith
    have hexp_real : (2 : ℝ) * ((m * d : ℕ) : ℝ) < (m : ℝ) ^ 2 := by exact_mod_cast hexp
    linarith

end Witness

end Papers.arxiv_2511_13564
