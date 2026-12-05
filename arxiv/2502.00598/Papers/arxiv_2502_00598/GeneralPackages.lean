module
/- Source paper attribution (adapted work):
   Adapted in Lean 4 from Su Gao and Tianhao Wang, https://arxiv.org/abs/2502.00598 (v1, (c)
   2025 authors, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/), without warranties; no
   author endorsement implied (see README.md). -/
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2502_00598.Packaging

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General-Generator Packages, Parallelopipeds, and Slanted Direction Markers

This module formalizes the Section 6.1 and 6.2 general-generator packaging and slanted marker
constructions on $\mathbb{Z}^n$, building on `Papers.«arxiv-2502.00598».Packaging` and
`PaperLib.Combinatorics.Grid.IntRect`.

## Main declarations

- `Arxiv250200598.genDirHeight`, `Arxiv250200598.lem_1directiongen`,
  `Arxiv250200598.lem_1directiongen_of_sideLen`: one-direction $d$-separated marker set
  $M \subseteq R$ hitting every $(\alpha \mathbf{e}_i)$-line through $R$ whenever coordinate $i$
  has cardinality (or side length) at least `2 * |α| * d^n - d + (|α| - 1)^2`.
- `Arxiv250200598.genMultiDirHeight`, `Arxiv250200598.lem_1directiongenmultiple_of_sideCard`,
  `Arxiv250200598.lem_1directiongenmultiple`,
  `Arxiv250200598.lem_1directiongenmultiple_of_sideLen`: simultaneous $d$-separated marker set
  $M \subseteq R$ hitting every $(\alpha_j \mathbf{e}_i)$-line for $\alpha : \mathrm{Fin}\,m \to
  \mathbb{Z}$.
- `Arxiv250200598.genParallelopiped`, `Arxiv250200598.infGenParallelopiped`,
  `Papers.arxiv_2502_00598.deltaExt`, `Arxiv250200598.mem_deltaCore_iff`: discrete
  generalized parallelopipeds $L(S, v, h)$, infinite parallelopipeds $L(S, v)$, and
  $\delta$-extensions of generalized rectangles with exact $\delta$-core characterization.
- `Arxiv250200598.slantedHeight`, `Arxiv250200598.lem_1directionslanted_of_height`,
  `Arxiv250200598.lem_1directionslanted`: slanted one-direction $d$-separated marker set inside
  $L(S, v, H)$ covering every $v$-line of $L(S, v)$.
- `Arxiv250200598.slantedDelta`, `Arxiv250200598.lem_1directionslanted2_of_delta`,
  `Arxiv250200598.lem_1directionslanted2`: annular $d$-separated marker set inside
  $R_1 \setminus R_0$ at distance at least $d$ from $R_1^c$ covering every $v$-line through $R_0$.
- `Arxiv250200598.exists_witness_lem_1directiongen`,
  `Arxiv250200598.exists_witness_lem_1directiongenmultiple`,
  `Arxiv250200598.exists_witness_lem_1directionslanted`,
  `Arxiv250200598.exists_witness_lem_1directionslanted2`: non-vacuity witnesses on nondegenerate
  2D integer rectangles and slanted vectors.

## Source correspondence

- `main.tex`:
  - `\label{lem:1directiongen}`: `Arxiv250200598.genDirHeight`,
    `Arxiv250200598.lem_1directiongen`, `Arxiv250200598.lem_1directiongen_of_sideLen`.
  - `\label{lem:1directiongenmultiple}`: `Arxiv250200598.genMultiDirHeight`,
    `Arxiv250200598.lem_1directiongenmultiple_of_sideCard`,
    `Arxiv250200598.lem_1directiongenmultiple`,
    `Arxiv250200598.lem_1directiongenmultiple_of_sideLen`.
  - Section 6.2 definitions (`L(S, v, h)`, `L(S, v)`, $\delta$-extension):
    `Arxiv250200598.genParallelopiped`, `Arxiv250200598.infGenParallelopiped`,
    `Papers.arxiv_2502_00598.deltaExt`, `Arxiv250200598.mem_deltaCore_iff`.
  - `\label{lem:1directionslanted}`: `Arxiv250200598.slantedHeight`,
    `Arxiv250200598.lem_1directionslanted_of_height`,
    `Arxiv250200598.lem_1directionslanted`.
  - `\label{lem:1directionslanted2}`: `Arxiv250200598.slantedDelta`,
    `Arxiv250200598.lem_1directionslanted2_of_delta`,
    `Arxiv250200598.lem_1directionslanted2`.

-/

@[expose] public section

namespace Papers.arxiv_2502_00598

open Combinatorics.Grid

private lemma int_dist_reverse_tri {a b M : ℤ} {d : ℕ}
    (h1 : |a| ≤ M) (h2 : M + (d : ℤ) ≤ |b|) : d ≤ (a + b).natAbs := by
  have h4 := abs_add_le (a + b) (-a)
  simp only [add_neg_cancel_comm, abs_neg] at h4
  have hcast : (d : ℤ) ≤ ((a + b).natAbs : ℤ) := by rw [Int.natCast_natAbs]; omega
  exact_mod_cast hcast

private lemma one_le_abs_sub {a b : ℤ} (h : a ≠ b) : (1 : ℤ) ≤ |a - b| := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [le_abs]; right; omega
  · rw [le_abs]; left; omega

private lemma real_abs_le_intLInfNorm {n : ℕ} (v : Fin n → ℤ) (k : Fin n) :
    |(v k : ℝ)| ≤ (intLInfNorm v : ℝ) := by
  have h1 : ((v k).natAbs : ℤ) ≤ (intLInfNorm v : ℤ) :=
    Int.ofNat_le.mpr (natAbs_le_intLInfNorm v k)
  rw [Int.natCast_natAbs] at h1
  exact_mod_cast h1

section OneDirectionGen

/-- Height threshold $D(n, d, \alpha) = 2 |\alpha| d^n - d + (|\alpha| - 1)^2$ for
one-direction markers with step $\alpha \mathbf{e}_i$ in $\mathbb{Z}^n$. -/
def genDirHeight (n d : ℕ) (α : ℤ) : ℕ :=
  2 * α.natAbs * d ^ n - d + (α.natAbs - 1) ^ 2

/-- Definitional unfolding of `Arxiv250200598.genDirHeight`. -/
lemma genDirHeight_def (n d : ℕ) (α : ℤ) :
    genDirHeight n d α = 2 * α.natAbs * d ^ n - d + (α.natAbs - 1) ^ 2 := rfl

/-- For $n \ge 1$, $d \ge 1$, and $\alpha \ne 0$, `genDirHeight n d α` is at least $|\alpha|$. -/
lemma natAbs_le_genDirHeight {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {α : ℤ} (hα : α ≠ 0) :
    α.natAbs ≤ genDirHeight n d α := by
  have hdn : d ≤ d ^ n := (pow_one d).symm.trans_le (Nat.pow_le_pow_right hd hn)
  have ha : 1 ≤ α.natAbs := Int.natAbs_pos.mpr hα
  have h2 : α.natAbs + d ≤ 2 * α.natAbs * d ^ n := by nlinarith
  rw [genDirHeight_def]; omega

/-- For $n \ge 1$, $d \ge 1$, and $\alpha \ne 0$, `genDirHeight n d α` is at least $1$. -/
lemma one_le_genDirHeight {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {α : ℤ} (hα : α ≠ 0) :
    1 ≤ genDirHeight n d α :=
  (Nat.succ_le_of_lt (Int.natAbs_pos.mpr hα)).trans (natAbs_le_genDirHeight hn hd hα)

private lemma natCast_genDirHeight {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {α : ℤ} (hα : α ≠ 0) :
    (genDirHeight n d α : ℤ) =
      2 * (α.natAbs : ℤ) * (d : ℤ) ^ n - (d : ℤ) + ((α.natAbs : ℤ) - 1) ^ 2 := by
  have hdn : d ≤ d ^ n := (pow_one d).symm.trans_le (Nat.pow_le_pow_right hd hn)
  have ha : 1 ≤ α.natAbs := Int.natAbs_pos.mpr hα
  have hle1 : d ≤ 2 * α.natAbs * d ^ n := by nlinarith
  rw [genDirHeight_def]; push_cast [hle1, ha]; ring

/-- One-direction marker lemma for a multiple $\alpha \mathbf{e}_i$: for $d \ge 1$, $\alpha \ne 0$,
and any generalized $n$-dimensional rectangle $R$ with `R.sideCard i ≥ genDirHeight n d α`, there
exists a $d$-separated finite marker set $M \subseteq R$ hitting every $(\alpha \mathbf{e}_i)$-line
through $R$. -/
theorem lem_1directiongen {n d : ℕ} (hd : 1 ≤ d) {α : ℤ} (hα : α ≠ 0) (i : Fin n)
    (R : GenIntRect n) (hR : genDirHeight n d α ≤ R.sideCard i) :
    ∃ M : Finset (Fin n → ℤ),
      (M : Set (Fin n → ℤ)) ⊆ R.toSet ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → d ≤ intLInfDist x y) ∧
      (∀ x ∈ R.toSet, ∃ a : ℤ, x + a • (α • stdBasisVec n i) ∈ M) := by
  classical
  have hn : 1 ≤ n := by have := i.isLt; omega
  let A : ℕ := α.natAbs
  have hA_pos : 1 ≤ A := Int.natAbs_pos.mpr hα
  have hA_int : (0 : ℤ) < (A : ℤ) := by omega
  have hdn : d ≤ d ^ n := (pow_one d).symm.trans_le (Nat.pow_le_pow_right hd hn)
  let w : ℕ := 2 * d ^ n - d
  have hw_cast : (w : ℤ) = 2 * (d : ℤ) ^ n - (d : ℤ) := by
    have hle : d ≤ 2 * d ^ n := by omega
    dsimp only [w]; push_cast [hle]; rfl
  let R₀ : GenIntRect n := R.updateCoord i (R.lower i) (R.lower i + (w : ℤ) - 1) (by omega)
  obtain ⟨M₀, hM₀_sub, hM₀_sep, hM₀_cov⟩ := lem_1direction hd i R₀
    (by rw [GenIntRect.sideCard_def]; simp [R₀]; omega)
  let c : ℤ := (1 - 2 * (d : ℤ) ^ n) % (A : ℤ)
  have hc_nn : 0 ≤ c := Int.emod_nonneg _ (ne_of_gt hA_int)
  have hc_lt : c < (A : ℤ) := Int.emod_lt_of_pos _ hA_int
  have hc_dvd : (A : ℤ) ∣ 2 * (d : ℤ) ^ n + c - 1 := ⟨-((1 - 2 * (d : ℤ) ^ n) / (A : ℤ)), by
    have : 2 * (d : ℤ) ^ n + c - 1 = c - (1 - 2 * (d : ℤ) ^ n) := by ring
    rw [this, show c = (1 - 2 * (d : ℤ) ^ n) % (A : ℤ) from rfl, Int.emod_def]; ring⟩
  let step : ℤ := 2 * (d : ℤ) ^ n + c
  let M : Finset (Fin n → ℤ) :=
    (M₀ ×ˢ Finset.range A).image fun p ↦ p.1 + ((p.2 : ℤ) * step) • stdBasisVec n i
  have hR_int : (genDirHeight n d α : ℤ) ≤ R.upper i - R.lower i + 1 := by
    have hcast : (genDirHeight n d α : ℤ) ≤ (R.sideCard i : ℤ) := by exact_mod_cast hR
    rwa [R.natCast_sideCard i] at hcast
  rw [natCast_genDirHeight hn hd hα] at hR_int
  refine ⟨M, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_coe, M, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨⟨y, t⟩, ⟨hyM₀, htA⟩, rfl⟩ := hx
    intro k; have hyk := hM₀_sub hyM₀ k
    by_cases hki : k = i
    · subst hki
      simp only [R₀, GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
        Function.update_self, hw_cast] at hyk
      have hmul : (t : ℤ) * step ≤ ((A : ℤ) - 1) * (2 * (d : ℤ) ^ n + (A : ℤ) - 1) :=
        mul_le_mul (by omega) (by dsimp only [step]; omega) (by positivity) (by omega)
      have hnn : 0 ≤ (t : ℤ) * step := mul_nonneg (by omega) (by dsimp only [step]; positivity)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasisVec_self, mul_one]
      have hexp :
          (2 * (d : ℤ) ^ n - (d : ℤ) - 1) + ((A : ℤ) - 1) * (2 * (d : ℤ) ^ n + (A : ℤ) - 1) =
            2 * (A : ℤ) * (d : ℤ) ^ n - (d : ℤ) + ((A : ℤ) - 1) ^ 2 - 1 := by ring
      constructor <;> linarith
    · simp only [R₀, GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
        Function.update_of_ne hki] at hyk
      simpa [stdBasisVec_ne hki] using hyk
  · intro x₁ hx₁ x₂ hx₂ hne
    simp only [M, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hx₁ hx₂
    obtain ⟨⟨y₁, t₁⟩, ⟨hy₁M₀, _⟩, rfl⟩ := hx₁
    obtain ⟨⟨y₂, t₂⟩, ⟨hy₂M₀, _⟩, rfl⟩ := hx₂
    by_cases ht : t₁ = t₂
    · subst ht; rw [intLInfDist_add_right]
      exact hM₀_sep y₁ hy₁M₀ y₂ hy₂M₀ (fun h ↦ hne (by rw [h]))
    · have hy₁i := (hM₀_sub hy₁M₀) i; have hy₂i := (hM₀_sub hy₂M₀) i
      simp only [R₀, GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
        Function.update_self, hw_cast] at hy₁i hy₂i
      have hstep_pos : (0 : ℤ) < step := by
        have : (1 : ℤ) ≤ (d : ℤ) ^ n := by exact_mod_cast hd.trans hdn
        dsimp only [step]; omega
      have hshift_diff : step ≤ |(t₁ : ℤ) * step - (t₂ : ℤ) * step| := by
        rw [show (t₁ : ℤ) * step - (t₂ : ℤ) * step = ((t₁ : ℤ) - (t₂ : ℤ)) * step by ring,
          abs_mul, abs_of_pos hstep_pos]
        exact le_mul_of_one_le_left (le_of_lt hstep_pos) (one_le_abs_sub (by omega))
      have hy_diff : |y₁ i - y₂ i| ≤ 2 * (d : ℤ) ^ n - (d : ℤ) - 1 := by rw [abs_le]; omega
      have hnat := int_dist_reverse_tri (d := d) (b := (t₁ : ℤ) * step - (t₂ : ℤ) * step) hy_diff
        (by dsimp only [step] at hshift_diff; linarith)
      have hcoord : (y₁ i - y₂ i) + ((t₁ : ℤ) * step - (t₂ : ℤ) * step) =
          (y₁ + ((t₁ : ℤ) * step) • stdBasisVec n i -
            (y₂ + ((t₂ : ℤ) * step) • stdBasisVec n i)) i := by
        simp [stdBasisVec_self]; ring
      exact (hcoord ▸ hnat).trans (natAbs_le_intLInfNorm _ i)
  · intro x hx
    let x' : Fin n → ℤ := Function.update x i (R.lower i)
    obtain ⟨a', ha'⟩ := hM₀_cov x' fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp [x', R₀]; omega
      · simp [x', R₀, hki, hx k]
    let ax : ℤ := R.lower i - x i + a'
    have hy₀ : x + ax • stdBasisVec n i ∈ M₀ := by
      rwa [show x + ax • stdBasisVec n i = x' + a' • stdBasisVec n i by
        ext k; by_cases hki : k = i <;>
          simp [x', ax, hki, stdBasisVec_ne, stdBasisVec_self]; ring]
    let t : ℕ := ((-ax) % (A : ℤ)).toNat
    have ht_nn := Int.emod_nonneg (-ax) (ne_of_gt hA_int)
    have ht_lt : t < A := by have := Int.emod_lt_of_pos (-ax) hA_int; omega
    have hdvd_sum : (A : ℤ) ∣ ax + (t : ℤ) := ⟨-((-ax) / (A : ℤ)), by
      rw [show (t : ℤ) = (-ax) % (A : ℤ) by omega, Int.emod_def]; ring⟩
    have hdvd_prod : (A : ℤ) ∣ ax + (t : ℤ) * step := by
      rw [show ax + (t : ℤ) * step = (ax + (t : ℤ)) + (t : ℤ) * (2 * (d : ℤ) ^ n + c - 1) by
        dsimp only [step]; ring]
      exact dvd_add hdvd_sum (dvd_mul_of_dvd_right hc_dvd _)
    obtain ⟨a, ha⟩ := Int.natAbs_dvd.mp hdvd_prod
    refine ⟨a, Finset.mem_image.mpr ⟨(x + ax • stdBasisVec n i, t),
      Finset.mem_product.mpr ⟨hy₀, Finset.mem_range.mpr ht_lt⟩, ?_⟩⟩
    ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, show a * α = ax + (t : ℤ) * step by linarith]; ring

/-- Side-length form of `Arxiv250200598.lem_1directiongen`: if `R.sideLen i ≥ genDirHeight n d α`
(with $d \ge 1$ and $\alpha \ne 0$), then there exists a $d$-separated finite marker set
$M \subseteq R$ hitting every $(\alpha \mathbf{e}_i)$-line through $R$. -/
theorem lem_1directiongen_of_sideLen {n d : ℕ} (hd : 1 ≤ d) {α : ℤ} (hα : α ≠ 0) (i : Fin n)
    (R : GenIntRect n) (hR : genDirHeight n d α ≤ R.sideLen i) :
    ∃ M : Finset (Fin n → ℤ),
      (M : Set (Fin n → ℤ)) ⊆ R.toSet ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → d ≤ intLInfDist x y) ∧
      (∀ x ∈ R.toSet, ∃ a : ℤ, x + a • (α • stdBasisVec n i) ∈ M) :=
  lem_1directiongen hd hα i R (hR.trans (by rw [GenIntRect.sideCard_eq_sideLen_add_one]; omega))

/-- Height threshold $D(n, d, \alpha_0, \dots, \alpha_{m-1}) = (m - 1) d + \sum_{j=0}^{m-1}
D(n, d, \alpha_j)$ for simultaneous one-direction markers along $m$ nonzero multiples of
$\mathbf{e}_i$ (returning $1$ when $m = 0$). -/
def genMultiDirHeight (n d : ℕ) {m : ℕ} (α : Fin m → ℤ) : ℕ :=
  if m = 0 then 1 else (m - 1) * d + ∑ j : Fin m, genDirHeight n d (α j)

/-- Definitional unfolding of `Arxiv250200598.genMultiDirHeight`. -/
lemma genMultiDirHeight_def (n d m : ℕ) (α : Fin m → ℤ) :
    genMultiDirHeight n d α =
      if m = 0 then 1 else (m - 1) * d + ∑ j : Fin m, genDirHeight n d (α j) := rfl

/-- For $n \ge 1$, $d \ge 1$, and $\alpha$ everywhere nonzero, `genMultiDirHeight n d α` is at
least $1$. -/
lemma one_le_genMultiDirHeight {n d m : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {α : Fin m → ℤ}
    (hα : ∀ j : Fin m, α j ≠ 0) : 1 ≤ genMultiDirHeight n d α := by
  rw [genMultiDirHeight_def]; split_ifs with hm
  · exact le_rfl
  · let j₀ : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    have h1 := one_le_genDirHeight hn hd (hα j₀)
    have h2 := Finset.single_le_sum (f := fun j : Fin m ↦ genDirHeight n d (α j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
    omega

/-- Explicit cardinality-bound form of `lem_1directiongenmultiple`: if `R.sideCard i` is at least
`genMultiDirHeight n d α` (for $d \ge 1$ and $\alpha_j \ne 0$), then there is a $d$-separated finite
marker set $M \subseteq R$ hitting every $(\alpha_j \mathbf{e}_i)$-line through $R$. -/
theorem lem_1directiongenmultiple_of_sideCard {n d m : ℕ} (hd : 1 ≤ d) (α : Fin m → ℤ)
    (hα : ∀ j : Fin m, α j ≠ 0) (i : Fin n) (R : GenIntRect n)
    (hR : genMultiDirHeight n d α ≤ R.sideCard i) :
    ∃ M : Finset (Fin n → ℤ),
      (M : Set (Fin n → ℤ)) ⊆ R.toSet ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → d ≤ intLInfDist x y) ∧
      (∀ j : Fin m, ∀ x ∈ R.toSet, ∃ a : ℤ, x + a • (α j • stdBasisVec n i) ∈ M) := by
  classical
  cases m with
  | zero => exact ⟨∅, by simp, fun _ hx ↦ by simp at hx, fun j ↦ Fin.elim0 j⟩
  | succ m =>
    have hn : 1 ≤ n := by have := i.isLt; omega
    let D : Fin (m + 1) → ℕ := fun j ↦ genDirHeight n d (α j)
    have hD_pos : ∀ j, 1 ≤ D j := fun j ↦ one_le_genDirHeight hn hd (hα j)
    have hD_natAbs : ∀ j, (α j).natAbs ≤ D j := fun j ↦ natAbs_le_genDirHeight hn hd (hα j)
    let blockStart : Fin (m + 1) → ℕ :=
      fun j ↦ ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ k.val < j.val), (D k + d - 1)
    have hstart_mono : ∀ {j₁ j₂ : Fin (m + 1)}, j₁.val < j₂.val →
        blockStart j₁ + D j₁ + d - 1 ≤ blockStart j₂ := fun {j₁ j₂} hlt ↦ by
      let S₁ := Finset.univ.filter (fun k : Fin (m + 1) ↦ k.val < j₁.val)
      have hj₁ : j₁ ∉ S₁ := by simp [S₁]
      have hsub : insert j₁ S₁ ⊆ Finset.univ.filter (fun k : Fin (m + 1) ↦ k.val < j₂.val) := by
        intro k hk; simp only [Finset.mem_insert, S₁, Finset.mem_filter, Finset.mem_univ,
          true_and] at hk ⊢; rcases hk with rfl | hk <;> omega
      have hsum := Finset.sum_le_sum_of_subset (f := fun k : Fin (m + 1) ↦ D k + d - 1) hsub
      rw [Finset.sum_insert hj₁] at hsum; dsimp only [S₁] at hsum
      have := hD_pos j₁
      change blockStart j₁ + D j₁ + d - 1 ≤ blockStart j₂; dsimp only [blockStart]; omega
    have hblock_end : ∀ j : Fin (m + 1), blockStart j + D j ≤ genMultiDirHeight n d α := fun j ↦ by
      let S₂ := Finset.univ.erase j
      have hsum_le : blockStart j ≤ ∑ k ∈ S₂, (D k + d - 1) :=
        Finset.sum_le_sum_of_subset fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by omega), Finset.mem_univ k⟩
      have hsplit : ∑ k ∈ S₂, (D k + d - 1) = (∑ k ∈ S₂, D k) + S₂.card * (d - 1) := by
        rw [← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by have := hD_pos k; omega
      have hcardS₂ : S₂.card = m := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; omega
      have huniv : (∑ k ∈ S₂, D k) + D j = ∑ k : Fin (m + 1), genDirHeight n d (α k) :=
        (add_comm _ _).trans (Finset.add_sum_erase Finset.univ D (Finset.mem_univ j))
      rw [hsplit, hcardS₂] at hsum_le
      have hmul : m * (d - 1) ≤ m * d := Nat.mul_le_mul_left m (by omega)
      rw [genMultiDirHeight_def]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, Nat.add_sub_cancel]; omega
    have hR_int : (genMultiDirHeight n d α : ℤ) ≤ R.upper i - R.lower i + 1 := by
      have hcast : (genMultiDirHeight n d α : ℤ) ≤ (R.sideCard i : ℤ) := by exact_mod_cast hR
      rwa [R.natCast_sideCard i] at hcast
    let Rj : Fin (m + 1) → GenIntRect n := fun j ↦
      R.updateCoord i (R.lower i + (blockStart j : ℤ))
        (R.lower i + (blockStart j : ℤ) + (D j : ℤ) - 1) (by have := hD_pos j; omega)
    have hRj_sub : ∀ j, (Rj j).toSet ⊆ R.toSet := fun j ↦ GenIntRect.subset_toSet_iff.mpr fun k ↦ by
      by_cases hki : k = i
      · subst hki; have : (blockStart j : ℤ) + (D j : ℤ) ≤ (genMultiDirHeight n d α : ℤ) := by
          exact_mod_cast hblock_end j
        simp [Rj]; omega
      · simp [Rj, hki]
    have hM_each : ∀ j, ∃ Mj : Finset (Fin n → ℤ),
        (Mj : Set (Fin n → ℤ)) ⊆ (Rj j).toSet ∧
        (∀ x ∈ Mj, ∀ y ∈ Mj, x ≠ y → d ≤ intLInfDist x y) ∧
        (∀ x ∈ (Rj j).toSet, ∃ a : ℤ, x + a • (α j • stdBasisVec n i) ∈ Mj) := fun j ↦
      lem_1directiongen hd (hα j) i (Rj j) (by rw [GenIntRect.sideCard_def]; simp [Rj, D]; omega)
    let Mj := fun j ↦ (hM_each j).choose
    refine ⟨Finset.univ.biUnion Mj, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
      exact hRj_sub j ((hM_each j).choose_spec.1 hxj)
    · intro x hx y hy hne
      obtain ⟨j₁, _, hxj₁⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨j₂, _, hyj₂⟩ := Finset.mem_biUnion.mp hy
      by_cases hj : j₁ = j₂
      · subst hj; exact (hM_each j₁).choose_spec.2.1 x hxj₁ y hyj₂ hne
      · have hsep : ∀ {u v : Fin n → ℤ} {a b : Fin (m + 1)},
            a.val < b.val → u ∈ Mj a → v ∈ Mj b → d ≤ intLInfDist u v := by
          intro u v a b hab hu hv
          have hui := ((hM_each a).choose_spec.1 hu) i
          have hvi := ((hM_each b).choose_spec.1 hv) i
          simp only [Rj, GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
            Function.update_self] at hui hvi
          have := hstart_mono hab; have := hD_pos a
          rw [intLInfDist_def]
          exact (show d ≤ (u i - v i).natAbs by omega).trans (natAbs_le_intLInfNorm (u - v) i)
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
        · exact hsep hlt hxj₁ hyj₂
        · rw [intLInfDist_comm]; exact hsep hgt hyj₂ hxj₁
    · intro j x hx
      let A : ℤ := ((α j).natAbs : ℤ)
      have hA_pos : 0 < A := by dsimp only [A]; have := Int.natAbs_pos.mpr (hα j); omega
      let L : ℤ := (Rj j).lower i; let r : ℤ := (x i - L) % A
      have hr_nn := Int.emod_nonneg (x i - L) (ne_of_gt hA_pos)
      have hr_lt := Int.emod_lt_of_pos (x i - L) hA_pos
      let x' : Fin n → ℤ := Function.update x i (L + r)
      have hx'_mem : x' ∈ (Rj j).toSet := fun k ↦ by
        by_cases hki : k = i
        · subst hki; have hAD : A ≤ (D j : ℤ) := by dsimp only [A]; exact_mod_cast hD_natAbs j
          simp [x', L, Rj]; omega
        · simp only [x', Rj, GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
            Function.update_of_ne hki]; exact hx k
      obtain ⟨b, hb⟩ := Int.natAbs_dvd.mp (⟨-((x i - L) / A), by
        dsimp only [r]; rw [Int.emod_def]; ring⟩ : A ∣ (L + r) - x i)
      have hx'_eq : x + b • (α j • stdBasisVec n i) = x' := by
        ext k; by_cases hki : k = i
        · subst hki; simp [x', stdBasisVec_self]; linarith [hb]
        · simp [x', stdBasisVec_ne hki, hki]
      obtain ⟨a', ha'⟩ := (hM_each j).choose_spec.2.2 x' hx'_mem
      refine ⟨b + a', Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩⟩
      rwa [show x + (b + a') • (α j • stdBasisVec n i) =
          (x + b • (α j • stdBasisVec n i)) + a' • (α j • stdBasisVec n i) by
        ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring, hx'_eq]

/-- Side-length form of `Arxiv250200598.lem_1directiongenmultiple`: if `R.sideLen i` is at
least `genMultiDirHeight n d α` (for $d \ge 1$ and $\alpha_j \ne 0$), then there is a $d$-separated
finite marker set $M \subseteq R$ hitting every $(\alpha_j \mathbf{e}_i)$-line through $R$. -/
theorem lem_1directiongenmultiple_of_sideLen {n d m : ℕ} (hd : 1 ≤ d) (α : Fin m → ℤ)
    (hα : ∀ j : Fin m, α j ≠ 0) (i : Fin n) (R : GenIntRect n)
    (hR : genMultiDirHeight n d α ≤ R.sideLen i) :
    ∃ M : Finset (Fin n → ℤ),
      (M : Set (Fin n → ℤ)) ⊆ R.toSet ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → d ≤ intLInfDist x y) ∧
      (∀ j : Fin m, ∀ x ∈ R.toSet, ∃ a : ℤ, x + a • (α j • stdBasisVec n i) ∈ M) :=
  lem_1directiongenmultiple_of_sideCard hd α hα i R
    (hR.trans (by rw [GenIntRect.sideCard_eq_sideLen_add_one]; omega))

/-- Multi-direction one-coordinate marker lemma: for $d \ge 1$ and nonzero integers
$\alpha_0, \dots, \alpha_{m-1}$, there exists $D \ge 1$ such that every generalized $n$-dimensional
rectangle $R$ with `R.sideCard i ≥ D` contains a $d$-separated finite marker set $M$ hitting every
$(\alpha_j \mathbf{e}_i)$-line through $R$. -/
theorem lem_1directiongenmultiple {n d m : ℕ} (hd : 1 ≤ d) (α : Fin m → ℤ)
    (hα : ∀ j : Fin m, α j ≠ 0) (i : Fin n) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ R : GenIntRect n, D ≤ R.sideCard i →
      ∃ M : Finset (Fin n → ℤ),
        (M : Set (Fin n → ℤ)) ⊆ R.toSet ∧
        (∀ x ∈ M, ∀ y ∈ M, x ≠ y → d ≤ intLInfDist x y) ∧
        (∀ j : Fin m, ∀ x ∈ R.toSet, ∃ a : ℤ, x + a • (α j • stdBasisVec n i) ∈ M) :=
  ⟨genMultiDirHeight n d α, one_le_genMultiDirHeight (by have := i.isLt; omega) hd hα,
    fun R hR ↦ lem_1directiongenmultiple_of_sideCard hd α hα i R hR⟩

end OneDirectionGen

section ParallelopipedsAndDeltaExt

/-- The discrete generalized parallelopiped $L(S, v, h) = P(\mathrm{Hull}(S), v, h) \cap
\mathbb{Z}^n$ with base $S$, direction $v$, and $\mathbf{e}_i$-height $h$. -/
def genParallelopiped {n : ℕ} (S : GenIntRect n) (v : Fin n → ℤ) (i : Fin n) (h : ℕ) :
    Set (Fin n → ℤ) :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ (h : ℝ) / |(v i : ℝ)| ∧
    ∀ k : Fin n, (S.lower k : ℝ) ≤ (x k : ℝ) - t * (v k : ℝ) ∧
      (x k : ℝ) - t * (v k : ℝ) ≤ (S.upper k : ℝ)}

/-- Definitional unfolding of `Arxiv250200598.genParallelopiped`. -/
lemma genParallelopiped_def {n : ℕ} (S : GenIntRect n) (v : Fin n → ℤ) (i : Fin n) (h : ℕ) :
    genParallelopiped S v i h = {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ (h : ℝ) / |(v i : ℝ)| ∧
      ∀ k : Fin n, (S.lower k : ℝ) ≤ (x k : ℝ) - t * (v k : ℝ) ∧
        (x k : ℝ) - t * (v k : ℝ) ≤ (S.upper k : ℝ)} := rfl

/-- Membership characterization for `Arxiv250200598.genParallelopiped`. -/
@[simp, grind =] lemma mem_genParallelopiped {n : ℕ} {S : GenIntRect n} {v : Fin n → ℤ}
    {i : Fin n} {h : ℕ} {x : Fin n → ℤ} :
    x ∈ genParallelopiped S v i h ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ (h : ℝ) / |(v i : ℝ)| ∧
      ∀ k : Fin n, (S.lower k : ℝ) ≤ (x k : ℝ) - t * (v k : ℝ) ∧
        (x k : ℝ) - t * (v k : ℝ) ≤ (S.upper k : ℝ) := Iff.rfl

/-- Monotonicity of `Arxiv250200598.genParallelopiped` in the height parameter $h$. -/
lemma genParallelopiped_mono {n : ℕ} {S : GenIntRect n} {v : Fin n → ℤ} {i : Fin n}
    {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) :
    genParallelopiped S v i h₁ ⊆ genParallelopiped S v i h₂ := fun _ ⟨t, ht0, hth, hx⟩ ↦
  ⟨t, ht0, hth.trans (div_le_div_of_nonneg_right (by exact_mod_cast hle) (abs_nonneg _)), hx⟩

/-- The discrete infinite generalized parallelopiped $L(S, v) = P(\mathrm{Hull}(S), v) \cap
\mathbb{Z}^n$ with base $S$ and direction $v$. -/
def infGenParallelopiped {n : ℕ} (S : GenIntRect n) (v : Fin n → ℤ) : Set (Fin n → ℤ) :=
  {x | ∃ t : ℝ, ∀ k : Fin n,
    (S.lower k : ℝ) ≤ (x k : ℝ) - t * (v k : ℝ) ∧ (x k : ℝ) - t * (v k : ℝ) ≤ (S.upper k : ℝ)}

/-- Definitional unfolding of `Arxiv250200598.infGenParallelopiped`. -/
lemma infGenParallelopiped_def {n : ℕ} (S : GenIntRect n) (v : Fin n → ℤ) :
    infGenParallelopiped S v = {x | ∃ t : ℝ, ∀ k : Fin n,
      (S.lower k : ℝ) ≤ (x k : ℝ) - t * (v k : ℝ) ∧
        (x k : ℝ) - t * (v k : ℝ) ≤ (S.upper k : ℝ)} := rfl

/-- Membership characterization for `Arxiv250200598.infGenParallelopiped`. -/
@[simp, grind =] lemma mem_infGenParallelopiped {n : ℕ} {S : GenIntRect n} {v : Fin n → ℤ}
    {x : Fin n → ℤ} :
    x ∈ infGenParallelopiped S v ↔ ∃ t : ℝ, ∀ k : Fin n,
      (S.lower k : ℝ) ≤ (x k : ℝ) - t * (v k : ℝ) ∧
        (x k : ℝ) - t * (v k : ℝ) ≤ (S.upper k : ℝ) := Iff.rfl

/-- Every point of the base $S$ belongs to `infGenParallelopiped S v`. -/
lemma toSet_subset_infGenParallelopiped {n : ℕ} (S : GenIntRect n) (v : Fin n → ℤ) :
    S.toSet ⊆ infGenParallelopiped S v := fun _ hx ↦
  ⟨0, fun k ↦ by simpa using ⟨by exact_mod_cast (hx k).1, by exact_mod_cast (hx k).2⟩⟩

/-- Every bounded parallelopiped `genParallelopiped S v i h` is contained in
`infGenParallelopiped S v`. -/
lemma genParallelopiped_subset_infGenParallelopiped {n : ℕ} (S : GenIntRect n) (v : Fin n → ℤ)
    (i : Fin n) (h : ℕ) : genParallelopiped S v i h ⊆ infGenParallelopiped S v :=
  fun _ ⟨t, _, _, hx⟩ ↦ ⟨t, hx⟩

/-- The $\delta$-extension of a generalized integer rectangle $R_0$, expanding each coordinate
interval $[a_i, b_i]$ to $[a_i - \delta, b_i + \delta]$. -/
def deltaExt {n : ℕ} (R₀ : GenIntRect n) (δ : ℕ) :
    GenIntRect n where
  lower := fun i ↦ R₀.lower i - (δ : ℤ)
  upper := fun i ↦ R₀.upper i + (δ : ℤ)
  le := fun i ↦ by have := R₀.le i; omega

/-- Lower endpoint of `deltaExt`. -/
@[simp, grind =] lemma deltaExt_lower {n : ℕ}
    (R₀ : GenIntRect n) (δ : ℕ) (i : Fin n) :
    (deltaExt R₀ δ).lower i = R₀.lower i - (δ : ℤ) := rfl

/-- Upper endpoint of `deltaExt`. -/
@[simp, grind =] lemma deltaExt_upper {n : ℕ}
    (R₀ : GenIntRect n) (δ : ℕ) (i : Fin n) :
    (deltaExt R₀ δ).upper i = R₀.upper i + (δ : ℤ) := rfl

/-- Exact $\delta$-core characterization: the set of points in $\mathrm{deltaExt}\,R_0\,\delta$ at
$\ell_\infty$-distance strictly greater than $\delta$ from the complement coincides with
$R_0.\mathrm{toSet}$. -/
theorem mem_deltaCore_iff {n : ℕ} (R₀ : GenIntRect n) (δ : ℕ) :
    {x ∈ (deltaExt R₀ δ).toSet | ∀ y ∉ (deltaExt R₀ δ).toSet, δ < intLInfDist x y} =
      R₀.toSet := by
  ext x
  simp only [Set.mem_ofPred_eq, GenIntRect.mem_toSet, deltaExt_lower,
    deltaExt_upper]
  refine ⟨fun ⟨hxext, hfar⟩ k ↦ ?_, fun hx ↦ ⟨fun k ↦ by have := hx k; omega, fun y hy ↦ ?_⟩⟩
  · have hxk := hxext k; by_contra hnot; rw [not_and_or, not_le, not_le] at hnot
    let yVal : ℤ :=
      if x k < R₀.lower k then R₀.lower k - (δ : ℤ) - 1 else R₀.upper k + (δ : ℤ) + 1
    let y : Fin n → ℤ := Function.update x k yVal
    have hdist : δ < intLInfDist x y := hfar y fun hy ↦ by
      have hyk := hy k; simp only [y, yVal, Function.update_self] at hyk; split_ifs at hyk <;> omega
    have hle : intLInfDist x y ≤ δ := intLInfDist_le_iff.mpr fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simp only [y, yVal, Function.update_self]; split_ifs <;> omega
      · simp only [y, Function.update_of_ne hjk, sub_self, Int.natAbs_zero]; omega
    omega
  · rw [not_forall] at hy; obtain ⟨k, hyk⟩ := hy
    rw [not_and_or, not_le, not_le] at hyk; have hxk := hx k
    exact lt_of_lt_of_le (by rcases hyk with _ | _ <;> omega : δ < (x k - y k).natAbs)
      (natAbs_le_intLInfNorm (x - y) k)

end ParallelopipedsAndDeltaExt

section SlantedOneDirection

/-- Auxiliary base height sequence $h_k$ for the active-dimension induction in
`lem_1directionslanted`. -/
def slantedBaseHeight (d normV vi : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let h := slantedBaseHeight d normV vi k
    h + (h * normV + d) * (h + 1) * d * vi

/-- Auxiliary slice height sequence $H_t$ bounding congruence slices $0 \le t < |v_i|$ in
`lem_1directionslanted`. -/
def slantedSliceHeight (d vi h0 : ℕ) : ℕ → ℕ
  | 0 => h0
  | t + 1 => (slantedSliceHeight d vi h0 t + d + 1) * vi + h0

/-- Explicit $\mathbf{e}_i$-height bound $H(n, d, v, i)$ for `lem_1directionslanted`. -/
def slantedHeight (n d : ℕ) (v : Fin n → ℤ) (i : Fin n) : ℕ :=
  slantedSliceHeight d (v i).natAbs
    (slantedBaseHeight d (intLInfNorm v) (v i).natAbs (n - 1)) ((v i).natAbs - 1)

/-- Lower bound `1 ≤ slantedBaseHeight d normV vi k`. -/
lemma one_le_slantedBaseHeight (d normV vi : ℕ) : ∀ k : ℕ, 1 ≤ slantedBaseHeight d normV vi k
  | 0 => le_rfl
  | k + 1 => (one_le_slantedBaseHeight d normV vi k).trans (Nat.le_add_right _ _)

/-- Lower bound `1 ≤ slantedSliceHeight d vi h0 t` when `1 ≤ h0`. -/
lemma one_le_slantedSliceHeight {d vi h0 : ℕ} (hh0 : 1 ≤ h0) :
    ∀ t : ℕ, 1 ≤ slantedSliceHeight d vi h0 t
  | 0 => hh0
  | _ + 1 => hh0.trans (Nat.le_add_left _ _)

/-- Monotonicity of `Arxiv250200598.slantedSliceHeight` in the slice index $t$. -/
lemma slantedSliceHeight_mono {d vi h0 : ℕ} (hvi : 1 ≤ vi) :
    ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → slantedSliceHeight d vi h0 t₁ ≤ slantedSliceHeight d vi h0 t₂ := by
  have hstep : ∀ t, slantedSliceHeight d vi h0 t ≤ slantedSliceHeight d vi h0 (t + 1) := fun t ↦ by
    dsimp only [slantedSliceHeight]; nlinarith
  intro t₁ t₂ hle; induction hle with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hstep _)

/-- Lower bound `1 ≤ slantedHeight n d v i`. -/
lemma one_le_slantedHeight (n d : ℕ) (v : Fin n → ℤ) (i : Fin n) : 1 ≤ slantedHeight n d v i :=
  one_le_slantedSliceHeight (one_le_slantedBaseHeight d (intLInfNorm v) (v i).natAbs (n - 1)) _

private def flipCoordVec {n : ℕ} (i : Fin n) (x : Fin n → ℤ) : Fin n → ℤ :=
  fun k ↦ if k = i then -x k else x k

private lemma flipCoordVec_invol {n : ℕ} (i : Fin n) (x : Fin n → ℤ) :
    flipCoordVec i (flipCoordVec i x) = x := by ext k; by_cases h : k = i <;> simp [flipCoordVec, h]

private lemma flipCoordVec_add {n : ℕ} (i : Fin n) (x y : Fin n → ℤ) :
    flipCoordVec i (x + y) = flipCoordVec i x + flipCoordVec i y := by
  ext k; by_cases h : k = i <;> simp [flipCoordVec, h]; ring

private lemma flipCoordVec_smul {n : ℕ} (i : Fin n) (a : ℤ) (x : Fin n → ℤ) :
    flipCoordVec i (a • x) = a • flipCoordVec i x := by
  ext k; by_cases h : k = i <;> simp [flipCoordVec, h]

private lemma intLInfNorm_flipCoordVec {n : ℕ} (i : Fin n) (x : Fin n → ℤ) :
    intLInfNorm (flipCoordVec i x) = intLInfNorm x := by
  simp only [intLInfNorm_def]
  exact Finset.sup_congr rfl fun k _ ↦ by by_cases h : k = i <;> simp [flipCoordVec, h]

private lemma intLInfDist_flipCoordVec {n : ℕ} (i : Fin n) (x y : Fin n → ℤ) :
    intLInfDist (flipCoordVec i x) (flipCoordVec i y) = intLInfDist x y := by
  rw [intLInfDist_def, intLInfDist_def, show flipCoordVec i x - flipCoordVec i y =
    flipCoordVec i (x - y) by ext k; by_cases h : k = i <;> simp [flipCoordVec, h]; ring,
    intLInfNorm_flipCoordVec]

private def flipCoordRect {n : ℕ} (i : Fin n) (S : GenIntRect n) : GenIntRect n where
  lower := fun k ↦ if k = i then -S.upper i else S.lower k
  upper := fun k ↦ if k = i then -S.lower i else S.upper k
  le := fun k ↦ by
    by_cases h : k = i
    · simp only [h, ↓reduceIte]; have := S.le i; omega
    · simp only [h, ↓reduceIte]; exact S.le k

private lemma mem_genParallelopiped_flipCoord {n : ℕ} (i : Fin n) (S : GenIntRect n)
    (v : Fin n → ℤ) (h : ℕ) (x : Fin n → ℤ) :
    flipCoordVec i x ∈ genParallelopiped (flipCoordRect i S) (flipCoordVec i v) i h ↔
      x ∈ genParallelopiped S v i h := by
  simp only [mem_genParallelopiped]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ and_congr (by simp [flipCoordVec]) ?_
  refine forall_congr' fun k ↦ ?_
  by_cases hki : k = i
  · subst hki; simp only [flipCoordRect, flipCoordVec, ↓reduceIte, Int.cast_neg]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  · simp only [flipCoordRect, flipCoordVec, hki, ↓reduceIte]

private lemma mem_infGenParallelopiped_flipCoord {n : ℕ} (i : Fin n) (S : GenIntRect n)
    (v : Fin n → ℤ) (x : Fin n → ℤ) :
    flipCoordVec i x ∈ infGenParallelopiped (flipCoordRect i S) (flipCoordVec i v) ↔
      x ∈ infGenParallelopiped S v := by
  simp only [mem_infGenParallelopiped]
  refine exists_congr fun t ↦ forall_congr' fun k ↦ ?_
  by_cases hki : k = i
  · subst hki; simp only [flipCoordRect, flipCoordVec, ↓reduceIte, Int.cast_neg]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  · simp only [flipCoordRect, flipCoordVec, hki, ↓reduceIte]

private def activeDim {n : ℕ} (Q : GenIntRect n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ Q.lower k < Q.upper k).card

private lemma activeDim_le_sub_one {n : ℕ} (Q : GenIntRect n) (i : Fin n) :
    activeDim Q i ≤ n - 1 := by
  have hle := Finset.card_le_card (show
    (Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ Q.lower k < Q.upper k) ⊆ Finset.univ.erase i from
    fun k hk ↦ Finset.mem_erase.mpr
      ⟨(Finset.mem_filter.mp hk).2.1, Finset.mem_univ k⟩)
  rwa [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin] at hle

private lemma activeDim_updateCoord_lt {n : ℕ} (Q : GenIntRect n) (i j : Fin n) (hji : j ≠ i)
    (hj : Q.lower j < Q.upper j) (lam : ℤ) :
    activeDim (Q.updateCoord j lam lam le_rfl) i + 1 ≤ activeDim Q i := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hk with ⟨hki, hklt⟩
    simp only [GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper] at hklt
    by_cases hkj : k = j
    · subst hkj; simp only [Function.update_self, lt_self_iff_false] at hklt
    · simp only [Function.update_of_ne hkj] at hklt; exact ⟨hki, hklt⟩
  · have hmem : j ∈ Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ Q.lower k < Q.upper k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, hj⟩
    rw [← heq] at hmem
    have hlt := (Finset.mem_filter.mp hmem).2.2
    simp only [GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
      Function.update_self, lt_self_iff_false] at hlt

private lemma mem_genParallelopiped_zero_coord {n : ℕ} {Q : GenIntRect n} {v : Fin n → ℤ}
    {i : Fin n} {h : ℕ} (hlo : Q.lower i = 0) (hhi : Q.upper i = 0) (hvi : 0 < v i)
    {y : Fin n → ℤ} (hy : y ∈ genParallelopiped Q v i h) : 0 ≤ y i ∧ y i ≤ (h : ℤ) := by
  obtain ⟨t, ht0, hth, hy_rect⟩ := hy
  have hyi := hy_rect i; rw [hlo, hhi, Int.cast_zero] at hyi
  have hvi_r : (0 : ℝ) < (v i : ℝ) := by exact_mod_cast hvi
  have hti : (y i : ℝ) = t * (v i : ℝ) := by linarith
  rw [abs_of_pos hvi_r] at hth
  have h2 : (y i : ℝ) ≤ (h : ℝ) := by
    rw [hti, ← div_mul_cancel₀ (h : ℝ) (ne_of_gt hvi_r)]
    exact mul_le_mul_of_nonneg_right hth (le_of_lt hvi_r)
  exact ⟨by exact_mod_cast (hti ▸ mul_nonneg ht0 (le_of_lt hvi_r)), by exact_mod_cast h2⟩

private lemma slanted_activeDim_ind {n d : ℕ} (hd : 1 ≤ d) {v : Fin n → ℤ}
    (i : Fin n) (hvi : 0 < v i) :
    ∀ (k : ℕ) (Q : GenIntRect n), Q.lower i = 0 → Q.upper i = 0 → activeDim Q i ≤ k →
      ∃ M : Finset (Fin n → ℤ),
        (M : Set (Fin n → ℤ)) ⊆
          genParallelopiped Q v i (slantedBaseHeight d (intLInfNorm v) (v i).natAbs k) ∧
        (∀ x ∈ M, ∀ y ∈ M, x ≠ y → d ≤ intLInfDist x y) ∧
        (∀ x ∈ Q.toSet, ∃ a : ℤ, x + a • v ∈ M)
  | 0, Q, hQlo, hQhi, hdim => by
    refine ⟨{Q.lower}, ?_, ?_, ?_⟩
    · intro x hx; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx; subst hx
      refine ⟨0, le_rfl, div_nonneg (Nat.cast_nonneg _) (abs_nonneg _), fun m ↦ ?_⟩
      simp only [zero_mul, sub_zero]; exact ⟨le_rfl, by exact_mod_cast Q.le m⟩
    · intro x hx y hy hne; simp only [Finset.mem_singleton] at hx hy
      exact (hne (hx.trans hy.symm)).elim
    · intro x hx; refine ⟨0, ?_⟩
      simp only [zero_smul, add_zero, Finset.mem_singleton]; ext m
      have hm_eq : Q.lower m = Q.upper m := by
        by_cases hmi : m = i
        · subst hmi; omega
        · by_contra hne
          have hpos : 1 ≤ activeDim Q i := Finset.card_pos.mpr
            ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmi, lt_of_le_of_ne (Q.le m) hne⟩⟩
          omega
      have := hx m; omega
  | k + 1, Q, hQlo, hQhi, hdim => by
    classical
    by_cases hle_k : activeDim Q i ≤ k
    · obtain ⟨M, hMsub, hMsep, hMcov⟩ := slanted_activeDim_ind hd i hvi k Q hQlo hQhi hle_k
      exact ⟨M, hMsub.trans (genParallelopiped_mono (Nat.le_add_right _ _)), hMsep, hMcov⟩
    · obtain ⟨j, hj_mem⟩ := Finset.card_pos.mp (show 0 < activeDim Q i by omega)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj_mem
      obtain ⟨hji, hjlt⟩ := hj_mem
      let hk : ℕ := slantedBaseHeight d (intLInfNorm v) (v i).natAbs k
      let mk : ℕ := hk * intLInfNorm v + d
      have hmk_pos : (0 : ℤ) < (mk : ℤ) := by dsimp only [mk]; omega
      let Qslice : ℤ → GenIntRect n := fun lam ↦ Q.updateCoord j lam lam le_rfl
      have hIH : ∀ lam : ℤ, ∃ Mlam : Finset (Fin n → ℤ),
          (Mlam : Set (Fin n → ℤ)) ⊆ genParallelopiped (Qslice lam) v i hk ∧
          (∀ x ∈ Mlam, ∀ y ∈ Mlam, x ≠ y → d ≤ intLInfDist x y) ∧
          (∀ x ∈ (Qslice lam).toSet, ∃ a : ℤ, x + a • v ∈ Mlam) := fun lam ↦
        slanted_activeDim_ind hd i hvi k (Qslice lam)
          (by simp [Qslice, hji.symm, hQlo]) (by simp [Qslice, hji.symm, hQhi])
          (by dsimp only [Qslice]; have := activeDim_updateCoord_lt Q i j hji hjlt lam; omega)
      let Mslice := fun lam ↦ (hIH lam).choose
      let shiftIdx : ℤ → ℤ := fun lam ↦ (lam - Q.lower j) % (mk : ℤ)
      let shiftStep : ℤ → ℤ := fun lam ↦ shiftIdx lam * (((hk : ℤ) + 1) * (d : ℤ))
      let M := (Finset.Icc (Q.lower j) (Q.upper j)).biUnion fun lam ↦
        (Mslice lam).image fun y ↦ y + shiftStep lam • v
      have hvi_pos_r : (0 : ℝ) < (v i : ℝ) := by exact_mod_cast hvi
      have hvi_abs : |(v i : ℝ)| = (v i : ℝ) := abs_of_pos hvi_pos_r
      have hvi_nat : ((v i).natAbs : ℤ) = v i := by omega
      have hshift_bounds : ∀ lam, 0 ≤ shiftIdx lam ∧ shiftIdx lam < (mk : ℤ) := fun lam ↦
        ⟨Int.emod_nonneg _ (ne_of_gt hmk_pos), Int.emod_lt_of_pos _ hmk_pos⟩
      refine ⟨M, ?_, ?_, ?_⟩
      · intro z hz
        simp only [Finset.mem_coe, M, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc] at hz
        obtain ⟨lam, ⟨hlo, hhi⟩, y, hyM, rfl⟩ := hz
        obtain ⟨t, ht0, hth, hy_rect⟩ := (hIH lam).choose_spec.1 hyM
        have hs := hshift_bounds lam
        have hs_le : shiftStep lam ≤ (mk : ℤ) * ((hk : ℤ) + 1) * (d : ℤ) :=
          (mul_le_mul_of_nonneg_right (le_of_lt hs.2) (by positivity)).trans_eq (by ring)
        refine ⟨t + (shiftStep lam : ℝ), add_nonneg ht0 (by
            dsimp only [shiftStep]; exact_mod_cast mul_nonneg hs.1 (by positivity)),
          ?_, fun m ↦ ?_⟩
        · rw [hvi_abs] at hth ⊢
          have hvn : ((v i).natAbs : ℝ) = (v i : ℝ) := by
            rw [← Int.cast_natCast (v i).natAbs, hvi_nat]
          have hdiv : (shiftStep lam : ℝ) ≤
              ((mk : ℝ) * ((hk : ℝ) + 1) * (d : ℝ) * ((v i).natAbs : ℝ)) / (v i : ℝ) := by
            rw [hvn, mul_div_cancel_right₀ _ (ne_of_gt hvi_pos_r)]; exact_mod_cast hs_le
          change t + (shiftStep lam : ℝ) ≤
            (((hk + mk * (hk + 1) * d * (v i).natAbs : ℕ) : ℝ)) / (v i : ℝ)
          push_cast; rw [add_div]; exact add_le_add hth hdiv
        · have hym := hy_rect m
          rw [show ((y + shiftStep lam • v) m : ℝ) - (t + (shiftStep lam : ℝ)) * (v m : ℝ) =
              (y m : ℝ) - t * (v m : ℝ) by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul]; ring]
          by_cases hmj : m = j
          · subst hmj; simp only [Qslice, GenIntRect.updateCoord_lower,
              GenIntRect.updateCoord_upper, Function.update_self] at hym
            exact ⟨(by exact_mod_cast hlo : (Q.lower m : ℝ) ≤ lam).trans hym.1,
              hym.2.trans (by exact_mod_cast hhi)⟩
          · simp only [Qslice, GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
              Function.update_of_ne hmj] at hym; exact hym
      · intro z₁ hz₁ z₂ hz₂ hne
        simp only [M, Finset.mem_biUnion, Finset.mem_image] at hz₁ hz₂
        obtain ⟨l₁, _, y₁, hy₁M, rfl⟩ := hz₁; obtain ⟨l₂, _, y₂, hy₂M, rfl⟩ := hz₂
        by_cases hlam : l₁ = l₂
        · subst hlam; rw [intLInfDist_add_right]
          exact (hIH l₁).choose_spec.2.1 y₁ hy₁M y₂ hy₂M (fun h ↦ hne (by rw [h]))
        · by_cases hs : shiftIdx l₁ = shiftIdx l₂
          · rw [show shiftStep l₁ = shiftStep l₂ by dsimp only [shiftStep]; rw [hs],
              intLInfDist_add_right]
            have hdvd : (mk : ℤ) ∣ l₁ - l₂ := Int.dvd_iff_emod_eq_zero.mpr (by
              rw [show l₁ - l₂ = (l₁ - Q.lower j) - (l₂ - Q.lower j) by ring, Int.sub_emod]
              dsimp only [shiftIdx] at hs; rw [hs, sub_self, Int.zero_emod])
            have hdiff_ge : (mk : ℤ) ≤ |l₁ - l₂| := by
              have h1 : (mk : ℤ) ≤ ((l₁ - l₂).natAbs : ℤ) := by
                exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hlam))
                  (Int.natCast_dvd.mp hdvd)
              simpa only [Int.natCast_natAbs] using h1
            obtain ⟨t₁, _, ht₁h, hy₁_rect⟩ := (hIH l₁).choose_spec.1 hy₁M
            obtain ⟨t₂, _, ht₂h, hy₂_rect⟩ := (hIH l₂).choose_spec.1 hy₂M
            rw [hvi_abs] at ht₁h ht₂h
            have hy₁j := hy₁_rect j; have hy₂j := hy₂_rect j
            simp only [Qslice, GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
              Function.update_self] at hy₁j hy₂j
            have hbound_t : |t₁ - t₂| ≤ (hk : ℝ) := by
              have h1 : (hk : ℝ) / (v i : ℝ) ≤ (hk : ℝ) :=
                div_le_self (Nat.cast_nonneg hk) (by exact_mod_cast hvi)
              rw [abs_le]; constructor <;> linarith
            have hbound_prod : |(t₁ - t₂) * (v j : ℝ)| ≤ (hk : ℝ) * (intLInfNorm v : ℝ) := by
              rw [abs_mul]; exact mul_le_mul hbound_t (real_abs_le_intLInfNorm v j)
                (abs_nonneg _) (Nat.cast_nonneg hk)
            have htri : (d : ℝ) ≤ |((y₁ j - y₂ j : ℤ) : ℝ)| := by
              have h4 := abs_add_le ((y₁ j - y₂ j : ℤ) : ℝ) (-((t₁ - t₂) * (v j : ℝ)))
              rw [show ((y₁ j - y₂ j : ℤ) : ℝ) + -((t₁ - t₂) * (v j : ℝ)) =
                ((l₁ - l₂ : ℤ) : ℝ) by push_cast; linarith, abs_neg] at h4
              have hdiff_r : (mk : ℝ) ≤ |((l₁ - l₂ : ℤ) : ℝ)| :=
                (by simpa only [Int.cast_abs] using (by exact_mod_cast hdiff_ge :
                  (mk : ℝ) ≤ ((|l₁ - l₂| : ℤ) : ℝ)))
              have hmk_r : (mk : ℝ) = (hk : ℝ) * (intLInfNorm v : ℝ) + (d : ℝ) := by
                dsimp only [mk]; push_cast; ring
              linarith
            exact (by exact_mod_cast (by rw [Int.natCast_natAbs]; exact_mod_cast htri :
              (d : ℤ) ≤ ((y₁ j - y₂ j).natAbs : ℤ)) : d ≤ (y₁ j - y₂ j).natAbs).trans
              (natAbs_le_intLInfNorm (y₁ - y₂) j)
          · have hy₁i := mem_genParallelopiped_zero_coord
              (by simp [Qslice, hji.symm, hQlo]) (by simp [Qslice, hji.symm, hQhi]) hvi
              ((hIH l₁).choose_spec.1 hy₁M)
            have hy₂i := mem_genParallelopiped_zero_coord
              (by simp [Qslice, hji.symm, hQlo]) (by simp [Qslice, hji.symm, hQhi]) hvi
              ((hIH l₂).choose_spec.1 hy₂M)
            have hmul_pos : (0 : ℤ) < ((hk : ℤ) + 1) * (d : ℤ) * v i := by positivity
            have hshift_diff : ((hk : ℤ) + 1) * (d : ℤ) ≤
                |shiftStep l₁ * v i - shiftStep l₂ * v i| := by
              rw [show shiftStep l₁ * v i - shiftStep l₂ * v i =
                  (shiftIdx l₁ - shiftIdx l₂) * (((hk : ℤ) + 1) * (d : ℤ) * v i) by
                dsimp only [shiftStep]; ring, abs_mul, abs_of_pos hmul_pos]
              exact (le_mul_of_one_le_right (by positivity) hvi).trans
                (le_mul_of_one_le_left (le_of_lt hmul_pos) (one_le_abs_sub hs))
            have hnat := int_dist_reverse_tri (a := y₁ i - y₂ i) (M := (hk : ℤ))
              (b := shiftStep l₁ * v i - shiftStep l₂ * v i)
              (by rw [abs_le]; omega) ((by nlinarith : (hk : ℤ) + d ≤ (hk + 1) * d).trans
                hshift_diff)
            exact ((show (y₁ i - y₂ i) + (shiftStep l₁ * v i - shiftStep l₂ * v i) =
                ((y₁ + shiftStep l₁ • v) - (y₂ + shiftStep l₂ • v)) i by
              simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring) ▸
                hnat).trans (natAbs_le_intLInfNorm _ i)
      · intro x hx
        let lam : ℤ := x j
        obtain ⟨a, ha⟩ := (hIH lam).choose_spec.2.2 x fun m ↦ by
          by_cases hmj : m = j
          · subst hmj; simp [Qslice, lam]
          · simp only [Qslice, GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
              Function.update_of_ne hmj]
            exact hx m
        exact ⟨a + shiftStep lam, Finset.mem_biUnion.mpr ⟨lam, Finset.mem_Icc.mpr (hx j),
          Finset.mem_image.mpr ⟨x + a • v, ha, by
            ext m; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩⟩⟩

private lemma ceil_ediv_le_iff {N z b : ℤ} (hb : 0 < b) : (N + b - 1) / b ≤ z ↔ N ≤ z * b := by
  have hdm := Int.mul_ediv_add_emod (N + b - 1) b
  have hmod_nn := Int.emod_nonneg (N + b - 1) (ne_of_gt hb)
  have hmod_lt := Int.emod_lt_of_pos (N + b - 1) hb
  constructor <;> intro h <;> nlinarith

private lemma lem_1directionslanted_pos_zero {n d : ℕ} (hd : 1 ≤ d) {v : Fin n → ℤ}
    (i : Fin n) (hvi : 0 < v i) (S : GenIntRect n) (hSlo : S.lower i = 0) (hShi : S.upper i = 0) :
    ∃ M : Finset (Fin n → ℤ),
      (M : Set (Fin n → ℤ)) ⊆ genParallelopiped S v i (slantedHeight n d v i) ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → d ≤ intLInfDist x y) ∧
      (∀ x ∈ infGenParallelopiped S v, ∃ a : ℤ, x + a • v ∈ M) := by
  classical
  let V : ℕ := (v i).natAbs
  have hV_cast : (V : ℤ) = v i := by omega
  have hV_pos : 1 ≤ V := by omega
  let h0 : ℕ := slantedBaseHeight d (intLInfNorm v) V (n - 1)
  let Hseq : ℕ → ℕ := fun t ↦ slantedSliceHeight d V h0 t
  let shiftMul : ℕ → ℤ := fun t ↦ if t = 0 then 0 else ((Hseq (t - 1) + d : ℕ) : ℤ)
  let loSlice : ℤ → Fin n → ℤ := fun t k ↦ (S.lower k * v i + t * v k + v i - 1) / v i
  let hiSlice : ℤ → Fin n → ℤ := fun t k ↦ (S.upper k * v i + t * v k) / v i
  let piece : ℕ → Finset (Fin n → ℤ) := fun t ↦
    if hle : ∀ k : Fin n, loSlice (t : ℤ) k ≤ hiSlice (t : ℤ) k then
      let St0 := (⟨loSlice (t : ℤ), hiSlice (t : ℤ), hle⟩ : GenIntRect n).updateCoord i 0 0 le_rfl
      let Mt0 := (slanted_activeDim_ind hd i hvi (n - 1) St0
        (by simp [St0]) (by simp [St0]) (activeDim_le_sub_one St0 i)).choose
      Mt0.image fun y ↦ y + (t : ℤ) • stdBasisVec n i + shiftMul t • v
    else ∅
  have hpiece_prop : ∀ (t : ℕ) (hle : ∀ k : Fin n, loSlice (t : ℤ) k ≤ hiSlice (t : ℤ) k),
      let St0 := (⟨loSlice (t : ℤ), hiSlice (t : ℤ), hle⟩ : GenIntRect n).updateCoord i 0 0 le_rfl
      let Mt0 := (slanted_activeDim_ind hd i hvi (n - 1) St0
        (by simp [St0]) (by simp [St0]) (activeDim_le_sub_one St0 i)).choose
      (Mt0 : Set (Fin n → ℤ)) ⊆ genParallelopiped St0 v i h0 ∧
      (∀ x ∈ Mt0, ∀ y ∈ Mt0, x ≠ y → d ≤ intLInfDist x y) ∧
      (∀ x ∈ St0.toSet, ∃ a : ℤ, x + a • v ∈ Mt0) := fun t hle ↦
    (slanted_activeDim_ind hd i hvi (n - 1) _
      (by simp) (by simp) (activeDim_le_sub_one _ i)).choose_spec
  let M : Finset (Fin n → ℤ) := (Finset.range V).biUnion piece
  have hvi_pos_r : (0 : ℝ) < (v i : ℝ) := by exact_mod_cast hvi
  have hvi_abs : |(v i : ℝ)| = (v i : ℝ) := abs_of_pos hvi_pos_r
  have hpiece_ci : ∀ {t : ℕ}, t < V → ∀ {z : Fin n → ℤ}, z ∈ piece t →
      (t : ℤ) + shiftMul t * v i ≤ z i ∧ z i ≤ (Hseq t : ℤ) := by
    intro t ht z hz; dsimp only [piece] at hz; split_ifs at hz with hle
    · obtain ⟨y, hyM, rfl⟩ := Finset.mem_image.mp hz
      have ⟨hyi_lo, hyi_hi⟩ := mem_genParallelopiped_zero_coord
        (by simp) (by simp) hvi ((hpiece_prop t hle).1 hyM)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasisVec_self, mul_one]
      refine ⟨by omega, ?_⟩
      cases t with
      | zero => simp [shiftMul, Hseq, slantedSliceHeight]; omega
      | succ t' =>
        have hH_def : (Hseq (t' + 1) : ℤ) = ((Hseq t' : ℤ) + (d : ℤ) + 1) * v i + (h0 : ℤ) := by
          dsimp only [Hseq, slantedSliceHeight]; push_cast; rw [hV_cast]
        simp only [shiftMul, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]; rw [hH_def]; push_cast; nlinarith
    · simp at hz
  refine ⟨M, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨t, htV, hz_piece⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hz)
    have hzi_bound := (hpiece_ci (Finset.mem_range.mp htV) hz_piece).2
    dsimp only [piece] at hz_piece; split_ifs at hz_piece with hle
    · obtain ⟨y, hyM, rfl⟩ := Finset.mem_image.mp hz_piece
      obtain ⟨r, hr0, hrh, hy_rect⟩ := (hpiece_prop t hle).1 hyM
      rw [hvi_abs] at hrh
      let u : ℝ := r + (t : ℝ) / (v i : ℝ) + (shiftMul t : ℝ)
      have hsm_nn : (0 : ℤ) ≤ shiftMul t := by cases t <;> simp only [shiftMul] <;> positivity
      have hu_nn : 0 ≤ u := add_nonneg (add_nonneg hr0 (div_nonneg (Nat.cast_nonneg t)
        (le_of_lt hvi_pos_r))) (by exact_mod_cast hsm_nn)
      have hyi := hy_rect i
      simp only [GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
        Function.update_self, Int.cast_zero] at hyi
      have hri : (y i : ℝ) = r * (v i : ℝ) := by linarith
      have hu_le : u ≤ (slantedHeight n d v i : ℝ) / |(v i : ℝ)| := by
        rw [hvi_abs, le_div_iff₀ hvi_pos_r]
        have hH_mono : (Hseq t : ℝ) ≤ (slantedHeight n d v i : ℝ) := by
          dsimp only [slantedHeight, Hseq]
          exact_mod_cast slantedSliceHeight_mono hV_pos
            (Nat.le_sub_one_of_lt (Finset.mem_range.mp htV))
        have hu_mul : u * (v i : ℝ) = (y i : ℝ) + (t : ℝ) + (shiftMul t : ℝ) * (v i : ℝ) := by
          dsimp only [u]; rw [add_mul, add_mul, div_mul_cancel₀ _ (ne_of_gt hvi_pos_r), hri]
        have hzi_r : (y i : ℝ) + (t : ℝ) + (shiftMul t : ℝ) * (v i : ℝ) ≤ (Hseq t : ℝ) := by
          exact_mod_cast (by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            stdBasisVec_self, mul_one] using hzi_bound : y i + (t : ℤ) + shiftMul t * v i ≤ _)
        linarith
      refine ⟨u, hu_nn, hu_le, fun k ↦ ?_⟩
      by_cases hki : k = i
      · subst hki
        rw [show ((y + (t : ℤ) • stdBasisVec n k + shiftMul t • v) k : ℝ) - u * (v k : ℝ) = 0 by
          dsimp only [u]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasisVec_self,
            mul_one, Int.cast_add, Int.cast_mul, Int.cast_natCast]
          rw [add_mul, add_mul, div_mul_cancel₀ _ (ne_of_gt hvi_pos_r), hri]; ring,
          hSlo, hShi, Int.cast_zero]; exact ⟨le_rfl, le_rfl⟩
      · have hyk := hy_rect k
        simp only [GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
          Function.update_of_ne hki] at hyk
        have hdiv_eq : ∀ s : ℝ, (s * (v i : ℝ) + (t : ℝ) * (v k : ℝ)) / (v i : ℝ) =
            s + ((t : ℝ) / (v i : ℝ)) * (v k : ℝ) := fun s ↦ by
          rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hvi_pos_r), div_mul_eq_mul_div]
        have hlo_b : (S.lower k : ℝ) + ((t : ℝ) / (v i : ℝ)) * (v k : ℝ) ≤
            (loSlice (t : ℤ) k : ℝ) := by
          rw [← hdiv_eq, div_le_iff₀ hvi_pos_r]
          exact_mod_cast (ceil_ediv_le_iff hvi).mp (le_rfl : loSlice (t : ℤ) k ≤ _)
        have hhi_b : (hiSlice (t : ℤ) k : ℝ) ≤
            (S.upper k : ℝ) + ((t : ℝ) / (v i : ℝ)) * (v k : ℝ) := by
          rw [← hdiv_eq, le_div_iff₀ hvi_pos_r]
          exact_mod_cast (Int.le_ediv_iff_mul_le hvi).mp (le_rfl : hiSlice (t : ℤ) k ≤ _)
        rw [show ((y + (t : ℤ) • stdBasisVec n i + shiftMul t • v) k : ℝ) - u * (v k : ℝ) =
            ((y k : ℝ) - r * (v k : ℝ)) - ((t : ℝ) / (v i : ℝ)) * (v k : ℝ) by
          dsimp only [u]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            stdBasisVec_ne hki, mul_zero, add_zero, Int.cast_add, Int.cast_mul]; ring]
        exact ⟨by linarith, by linarith⟩
    · simp at hz_piece
  · intro z₁ hz₁ z₂ hz₂ hne
    obtain ⟨t₁, ht₁V, hz₁_p⟩ := Finset.mem_biUnion.mp hz₁
    obtain ⟨t₂, ht₂V, hz₂_p⟩ := Finset.mem_biUnion.mp hz₂
    by_cases ht : t₁ = t₂
    · subst ht; dsimp only [piece] at hz₁_p hz₂_p; split_ifs at hz₁_p hz₂_p with hle
      · obtain ⟨y₁, hy₁M, rfl⟩ := Finset.mem_image.mp hz₁_p
        obtain ⟨y₂, hy₂M, rfl⟩ := Finset.mem_image.mp hz₂_p
        rw [intLInfDist_add_right, intLInfDist_add_right]
        exact (hpiece_prop t₁ hle).2.1 y₁ hy₁M y₂ hy₂M (fun h ↦ hne (by rw [h]))
      · simp at hz₁_p
    · have hsep_lt : ∀ {a b : ℕ} {u w : Fin n → ℤ},
          a < b → a < V → b < V → u ∈ piece a → w ∈ piece b → d ≤ intLInfDist u w := by
        intro a b u w hab haV hbV hu hw
        have hu_hi := (hpiece_ci haV hu).2; have hw_lo := (hpiece_ci hbV hw).1
        have hH_mono : Hseq a ≤ Hseq (b - 1) :=
          slantedSliceHeight_mono (d := d) (h0 := h0) hV_pos (show a ≤ b - 1 by omega)
        rw [show shiftMul b = ((Hseq (b - 1) + d : ℕ) : ℤ) by
          simp [shiftMul, show b ≠ 0 by omega]] at hw_lo
        have hge : (Hseq (b - 1) : ℤ) + (d : ℤ) ≤ ((Hseq (b - 1) + d : ℕ) : ℤ) * v i := by
          push_cast; exact le_mul_of_one_le_right (by positivity) hvi
        exact (show d ≤ (u i - w i).natAbs by omega).trans (natAbs_le_intLInfNorm (u - w) i)
      rcases Nat.lt_or_gt_of_ne ht with h | h
      · exact hsep_lt h (Finset.mem_range.mp ht₁V) (Finset.mem_range.mp ht₂V) hz₁_p hz₂_p
      · rw [intLInfDist_comm]
        exact hsep_lt h (Finset.mem_range.mp ht₂V) (Finset.mem_range.mp ht₁V) hz₂_p hz₁_p
  · intro x ⟨r, hx_rect⟩
    have hxi_r : (x i : ℝ) = r * (v i : ℝ) := by
      have := hx_rect i; rw [hSlo, hShi, Int.cast_zero] at this; linarith
    let q : ℤ := x i / v i; let tℤ : ℤ := x i % v i
    have ht_nn := Int.emod_nonneg (x i) (ne_of_gt hvi)
    have ht_lt := Int.emod_lt_of_pos (x i) hvi
    let t : ℕ := tℤ.toNat; let x' : Fin n → ℤ := x - q • v
    have hdm' : x i = v i * q + (t : ℤ) := by
      have := Int.mul_ediv_add_emod (x i) (v i); dsimp only [q, t, tℤ] at *; omega
    have hx'i : x' i = (t : ℤ) := by
      simp only [x', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith [hdm']
    have h_ineq : ∀ k : Fin n, S.lower k * v i + (t : ℤ) * v k ≤ x' k * v i ∧
        x' k * v i ≤ S.upper k * v i + (t : ℤ) * v k := fun k ↦ by
      have hxk := hx_rect k
      have hsub : ((x k : ℝ) - r * (v k : ℝ)) * (v i : ℝ) =
          (x k : ℝ) * (v i : ℝ) - (x i : ℝ) * (v k : ℝ) := by
        rw [sub_mul, mul_assoc, mul_comm (v k : ℝ) (v i : ℝ), ← mul_assoc, ← hxi_r]
      have hint : S.lower k * v i ≤ x k * v i - x i * v k ∧
          x k * v i - x i * v k ≤ S.upper k * v i :=
        ⟨by exact_mod_cast hsub ▸ mul_le_mul_of_nonneg_right hxk.1 (le_of_lt hvi_pos_r),
          by exact_mod_cast hsub ▸ mul_le_mul_of_nonneg_right hxk.2 (le_of_lt hvi_pos_r)⟩
      have heq_xk : x' k * v i - (t : ℤ) * v k = x k * v i - x i * v k := by
        simp only [x', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rw [hdm']; ring
      omega
    have hle : ∀ k : Fin n, loSlice (t : ℤ) k ≤ hiSlice (t : ℤ) k := fun k ↦
      ((ceil_ediv_le_iff hvi).mpr (h_ineq k).1).trans
        ((Int.le_ediv_iff_mul_le hvi).mpr (h_ineq k).2)
    let x'' : Fin n → ℤ := x' - (t : ℤ) • stdBasisVec n i
    obtain ⟨a', ha'⟩ := (hpiece_prop t hle).2.2 x'' fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp [x'', hx'i]
      · simp only [GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
          Function.update_of_ne hki, x'', Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          stdBasisVec_ne hki, mul_zero, sub_zero]
        exact ⟨(ceil_ediv_le_iff hvi).mpr (h_ineq k).1,
          (Int.le_ediv_iff_mul_le hvi).mpr (h_ineq k).2⟩
    refine ⟨-q + a' + shiftMul t, Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr (by omega), ?_⟩⟩
    rw [show x + (-q + a' + shiftMul t) • v =
        (x'' + a' • v) + (t : ℤ) • stdBasisVec n i + shiftMul t • v by
      ext k; simp only [x'', x', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring]
    dsimp only [piece]; split_ifs
    exact Finset.mem_image.mpr ⟨x'' + a' • v, ha', rfl⟩

/-- Explicit-height form of `Arxiv250200598.lem_1directionslanted`: for $d \ge 1$, a
nonzero-coordinate vector $v \in \mathbb{Z}^n$, and any base rectangle $S$ with
$S.\mathrm{lower}\,i = S.\mathrm{upper}\,i$, there is a $d$-separated finite marker set $M \subseteq
\mathrm{genParallelopiped}\,S\,v\,i\,(\mathrm{slantedHeight}\,n\,d\,v\,i)$ covering every
$v$-line of `infGenParallelopiped S v`. -/
theorem lem_1directionslanted_of_height {n d : ℕ} (hd : 1 ≤ d) {v : Fin n → ℤ}
    (hv : ∀ k : Fin n, v k ≠ 0) (i : Fin n) (S : GenIntRect n) (hS : S.lower i = S.upper i) :
    ∃ M : Finset (Fin n → ℤ),
      (M : Set (Fin n → ℤ)) ⊆ genParallelopiped S v i (slantedHeight n d v i) ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → d ≤ intLInfDist x y) ∧
      (∀ x ∈ infGenParallelopiped S v, ∃ a : ℤ, x + a • v ∈ M) := by
  have lem_pos : ∀ (v' : Fin n → ℤ), 0 < v' i → ∀ (S' : GenIntRect n),
      S'.lower i = S'.upper i → ∃ M : Finset (Fin n → ℤ),
        (M : Set (Fin n → ℤ)) ⊆ genParallelopiped S' v' i (slantedHeight n d v' i) ∧
        (∀ x ∈ M, ∀ y ∈ M, x ≠ y → d ≤ intLInfDist x y) ∧
        (∀ x ∈ infGenParallelopiped S' v', ∃ a : ℤ, x + a • v' ∈ M) := by
    intro v' hv' S' hS'
    let shift : Fin n → ℤ := S'.lower i • stdBasisVec n i
    let S₀ : GenIntRect n := S'.updateCoord i 0 0 le_rfl
    obtain ⟨M₀, hM₀_sub, hM₀_sep, hM₀_cov⟩ :=
      lem_1directionslanted_pos_zero hd i hv' S₀ (by simp [S₀]) (by simp [S₀])
    refine ⟨M₀.image (fun y ↦ y + shift), ?_, ?_, ?_⟩
    · intro x hx; obtain ⟨y, hyM₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨t, ht0, hth, hy_rect⟩ := hM₀_sub hyM₀
      refine ⟨t, ht0, hth, fun k ↦ ?_⟩
      have hyk := hy_rect k
      by_cases hki : k = i
      · subst hki; simp only [S₀, GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
          Function.update_self, Int.cast_zero] at hyk
        simp only [shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasisVec_self, mul_one,
          Int.cast_add]
        constructor <;> linarith [show (S'.lower k : ℝ) = (S'.upper k : ℝ) by exact_mod_cast hS']
      · simp only [S₀, GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
          Function.update_of_ne hki] at hyk; simpa [shift, stdBasisVec_ne hki] using hyk
    · intro x hx y hy hne
      obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
      rw [intLInfDist_add_right]; exact hM₀_sep x₀ hx₀ y₀ hy₀ (fun h ↦ hne (by rw [h]))
    · intro x ⟨t, hx_rect⟩
      obtain ⟨a, ha⟩ := hM₀_cov (x - shift) ⟨t, fun k ↦ by
        have hxk := hx_rect k
        by_cases hki : k = i
        · subst hki; simp only [S₀, GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
            Function.update_self, Int.cast_zero, shift, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, stdBasisVec_self, mul_one, Int.cast_sub]
          constructor <;> linarith [show (S'.lower k : ℝ) = (S'.upper k : ℝ) by exact_mod_cast hS']
        · simpa [S₀, shift, stdBasisVec_ne hki, hki] using hxk⟩
      exact ⟨a, Finset.mem_image.mpr ⟨x - shift + a • v', ha, by
        ext k; simp only [Pi.add_apply, Pi.sub_apply]; ring⟩⟩
  rcases lt_or_gt_of_ne (hv i) with hlt | hgt
  · let v' := flipCoordVec i v; let S' := flipCoordRect i S
    have hH_eq : slantedHeight n d v' i = slantedHeight n d v i := by
      simp only [slantedHeight, v', intLInfNorm_flipCoordVec,
        show (v' i).natAbs = (v i).natAbs by simp [v', flipCoordVec]]
    obtain ⟨M', hM'_sub, hM'_sep, hM'_cov⟩ :=
      lem_pos v' (by simp [v', flipCoordVec]; omega) S' (by simp [S', flipCoordRect, hS])
    refine ⟨M'.image (flipCoordVec i), ?_, ?_, ?_⟩
    · intro x hx; obtain ⟨y, hyM', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      rw [← mem_genParallelopiped_flipCoord i S v (slantedHeight n d v i), flipCoordVec_invol,
        ← hH_eq]; exact hM'_sub hyM'
    · intro x hx y hy hne
      obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
      rw [intLInfDist_flipCoordVec]; exact hM'_sep x₀ hx₀ y₀ hy₀ (fun h ↦ hne (by rw [h]))
    · intro x hx
      obtain ⟨a, ha⟩ := hM'_cov (flipCoordVec i x)
        ((mem_infGenParallelopiped_flipCoord i S v x).mpr hx)
      refine ⟨a, Finset.mem_image.mpr ⟨flipCoordVec i x + a • v', ha, ?_⟩⟩
      rw [flipCoordVec_add, flipCoordVec_smul, flipCoordVec_invol, flipCoordVec_invol]
  · exact lem_pos v hgt S hS

/-- One-direction slanted marker lemma: for $d \ge 1$, a vector $v \in \mathbb{Z}^n$ with all
coordinates nonzero, and any direction $i : \mathrm{Fin}\,n$, there exists $H \ge 1$ such that every
generalized parallelopiped with base $S$ (having $S.\mathrm{lower}\,i = S.\mathrm{upper}\,i$),
direction $v$, and $\mathbf{e}_i$-height $H$ contains a $d$-separated finite marker set $M$ hitting
every $v$-line through `infGenParallelopiped S v`. -/
theorem lem_1directionslanted {n d : ℕ} (hd : 1 ≤ d) {v : Fin n → ℤ} (hv : ∀ k : Fin n, v k ≠ 0)
    (i : Fin n) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ S : GenIntRect n, S.lower i = S.upper i →
      ∃ M : Finset (Fin n → ℤ),
        (M : Set (Fin n → ℤ)) ⊆ genParallelopiped S v i H ∧
        (∀ x ∈ M, ∀ y ∈ M, x ≠ y → d ≤ intLInfDist x y) ∧
        (∀ x ∈ infGenParallelopiped S v, ∃ a : ℤ, x + a • v ∈ M) :=
  ⟨slantedHeight n d v i, one_le_slantedHeight n d v i,
    fun S hS ↦ lem_1directionslanted_of_height hd hv i S hS⟩

/-- Explicit $\delta$-extension radius $\delta(n, d, v) = (n + 1) d \|v\|_\infty +
\sum_{i=0}^{n-1} H(n, d, v, i) \|v\|_\infty$ for `lem_1directionslanted2`. -/
def slantedDelta (n d : ℕ) (v : Fin n → ℤ) : ℕ :=
  (n + 1) * d * intLInfNorm v + ∑ i : Fin n, slantedHeight n d v i * intLInfNorm v

/-- Lower bound `1 ≤ slantedDelta n d v` when $n \ge 1$, $d \ge 1$, and $v$ has all coordinates
nonzero. -/
lemma one_le_slantedDelta {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {v : Fin n → ℤ}
    (hv : ∀ k : Fin n, v k ≠ 0) : 1 ≤ slantedDelta n d v := by
  have hv0 : 1 ≤ intLInfNorm v :=
    (Nat.succ_le_of_lt (Int.natAbs_pos.mpr (hv ⟨0, hn⟩))).trans (natAbs_le_intLInfNorm v ⟨0, hn⟩)
  have h1 : 1 ≤ (n + 1) * d * intLInfNorm v :=
    (show 1 ≤ (n + 1) * d by nlinarith).trans (Nat.le_mul_of_pos_right _ hv0)
  rw [slantedDelta]; omega

private def slantedFaceOffset {n : ℕ} (d : ℕ) (v : Fin n → ℤ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    if hk : k < n then slantedFaceOffset d v k + slantedHeight n d v ⟨k, hk⟩ + d
    else slantedFaceOffset d v k

private lemma one_le_slantedFaceOffset {n : ℕ} (d : ℕ) (v : Fin n → ℤ) :
    ∀ k : ℕ, 1 ≤ slantedFaceOffset d v k
  | 0 => le_rfl
  | k + 1 => by
    dsimp only [slantedFaceOffset]; split_ifs
    · have := one_le_slantedFaceOffset d v k; omega
    · exact one_le_slantedFaceOffset d v k

private lemma slantedFaceOffset_step {n : ℕ} (d : ℕ) (v : Fin n → ℤ) {k : ℕ} (hk : k < n) :
    slantedFaceOffset d v k + slantedHeight n d v ⟨k, hk⟩ + d = slantedFaceOffset d v (k + 1) := by
  dsimp only [slantedFaceOffset]; split_ifs; rfl

private lemma slantedFaceOffset_mono {n : ℕ} (d : ℕ) (v : Fin n → ℤ) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → slantedFaceOffset d v k₁ ≤ slantedFaceOffset d v k₂ := by
  have hstep : ∀ k, slantedFaceOffset d v k ≤ slantedFaceOffset d v (k + 1) := fun k ↦ by
    dsimp only [slantedFaceOffset]; split_ifs <;> omega
  intro k₁ k₂ hle; induction hle with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hstep _)

private lemma slantedFaceOffset_add_height_le {n : ℕ} (d : ℕ) (v : Fin n → ℤ) :
    ∀ (m : ℕ), m ≤ n →
      slantedFaceOffset d v m ≤
        1 + m * d + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < m), slantedHeight n d v i
  | 0, _ => by simp [slantedFaceOffset]
  | m + 1, hm => by
    have ih := slantedFaceOffset_add_height_le d v m (by omega)
    have hstep := slantedFaceOffset_step d v hm
    let S₁ := Finset.univ.filter (fun i : Fin n ↦ i.val < m)
    let S₂ := Finset.univ.filter (fun i : Fin n ↦ i.val < m + 1)
    have hsum : ∑ i ∈ S₂, slantedHeight n d v i =
        slantedHeight n d v ⟨m, hm⟩ + ∑ i ∈ S₁, slantedHeight n d v i := by
      rw [show S₂ = insert (⟨m, hm⟩ : Fin n) S₁ by
        ext i; simp only [Finset.mem_insert, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.ext_iff]; omega, Finset.sum_insert (by simp [S₁])]
    dsimp only [S₁] at hsum; have hmul : (m + 1) * d = m * d + d := by ring
    change slantedFaceOffset d v (m + 1) ≤ 1 + (m + 1) * d + ∑ i ∈ S₂, slantedHeight n d v i
    omega

private def shiftRect {n : ℕ} (S : GenIntRect n) (w : Fin n → ℤ) : GenIntRect n where
  lower := fun k ↦ S.lower k + w k
  upper := fun k ↦ S.upper k + w k
  le := fun k ↦ by have := S.le k; omega

private lemma mem_infGenParallelopiped_shiftRect {n : ℕ} (S : GenIntRect n) (v : Fin n → ℤ)
    (c : ℤ) (x : Fin n → ℤ) :
    x ∈ infGenParallelopiped (shiftRect S (c • v)) v ↔ x ∈ infGenParallelopiped S v := by
  simp only [mem_infGenParallelopiped, shiftRect, Pi.smul_apply, smul_eq_mul, Int.cast_add,
    Int.cast_mul]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t + c, fun k ↦ by have := ht k; constructor <;> linarith⟩,
    fun ⟨t, ht⟩ ↦ ⟨t - c, fun k ↦ by have := ht k; constructor <;> linarith⟩⟩

private lemma mem_iUnion_exitFace_infGenParallelopiped {n : ℕ} (hn : 1 ≤ n) (R₀ : GenIntRect n)
    {v : Fin n → ℤ} (hv : ∀ k : Fin n, v k ≠ 0) {x : Fin n → ℤ} (hx : x ∈ R₀.toSet) :
    let extremePt : Fin n → ℤ := fun k ↦ if 0 < v k then R₀.upper k else R₀.lower k
    let exitFace : Fin n → GenIntRect n :=
      fun i ↦ R₀.updateCoord i (extremePt i) (extremePt i) le_rfl
    ∃ i : Fin n, x ∈ infGenParallelopiped (exitFace i) v := by
  intro extremePt exitFace
  let exitTime : Fin n → ℝ := fun k ↦ ((extremePt k : ℝ) - (x k : ℝ)) / (v k : ℝ)
  have hexit_nn : ∀ k : Fin n, 0 ≤ exitTime k := fun k ↦ by
    have hxk := hx k; dsimp only [exitTime, extremePt]; split_ifs with hvk
    · exact div_nonneg (by exact_mod_cast (show 0 ≤ R₀.upper k - x k by omega))
        (by exact_mod_cast le_of_lt hvk)
    · exact div_nonneg_of_nonpos (by exact_mod_cast (show R₀.lower k - x k ≤ 0 by omega))
        (by exact_mod_cast le_of_lt (lt_of_le_of_ne (not_lt.mp hvk) (hv k)))
  obtain ⟨i, _, hi_min⟩ := Finset.exists_min_image Finset.univ exitTime ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨i, -(exitTime i), fun k ↦ ?_⟩
  have hxk := hx k; have hmin := hi_min k (Finset.mem_univ k); have hti_nn := hexit_nn i
  have hstep : (R₀.lower k : ℝ) ≤ (x k : ℝ) + exitTime i * (v k : ℝ) ∧
      (x k : ℝ) + exitTime i * (v k : ℝ) ≤ (R₀.upper k : ℝ) := by
    by_cases hvk : 0 < v k
    · have hvk_r : (0 : ℝ) < (v k : ℝ) := by exact_mod_cast hvk
      have hm : exitTime i * (v k : ℝ) ≤ (R₀.upper k : ℝ) - (x k : ℝ) :=
        (mul_le_mul_of_nonneg_right hmin (le_of_lt hvk_r)).trans_eq
          (by dsimp only [exitTime, extremePt]; split_ifs; rw [div_mul_cancel₀ _ (ne_of_gt hvk_r)])
      have h0 : 0 ≤ exitTime i * (v k : ℝ) := mul_nonneg hti_nn (le_of_lt hvk_r)
      exact ⟨by linarith [show (R₀.lower k : ℝ) ≤ (x k : ℝ) by exact_mod_cast hxk.1], by linarith⟩
    · have hvk_r : (v k : ℝ) < 0 := by exact_mod_cast lt_of_le_of_ne (not_lt.mp hvk) (hv k)
      have heq : (R₀.lower k : ℝ) - (x k : ℝ) = exitTime k * (v k : ℝ) := by
        dsimp only [exitTime, extremePt]; split_ifs; rw [div_mul_cancel₀ _ (ne_of_lt hvk_r)]
      have hm : (R₀.lower k : ℝ) - (x k : ℝ) ≤ exitTime i * (v k : ℝ) :=
        heq ▸ mul_le_mul_of_nonpos_right hmin (le_of_lt hvk_r)
      have h0 : exitTime i * (v k : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hti_nn (le_of_lt hvk_r)
      exact ⟨by linarith, by linarith [show (x k : ℝ) ≤ (R₀.upper k : ℝ) by exact_mod_cast hxk.2]⟩
  rw [show (x k : ℝ) - (-exitTime i) * (v k : ℝ) = (x k : ℝ) + exitTime i * (v k : ℝ) by ring]
  by_cases hki : k = i
  · subst hki; have hexact : (x k : ℝ) + exitTime k * (v k : ℝ) = (extremePt k : ℝ) := by
      dsimp only [exitTime]; rw [div_mul_cancel₀ _ (by exact_mod_cast hv k)]; ring
    simp [exitFace, hexact]
  · simp [exitFace, hki, hstep]

/-- Explicit-radius form of `Arxiv250200598.lem_1directionslanted2`: for $n, d \ge 1$,
$v \in \mathbb{Z}^n$ with all coordinates nonzero, and any generalized rectangle $R_0$, the
$\delta$-shell $(R_0.\mathrm{deltaExt}\,\delta) \setminus R_0$ (with $\delta = \mathrm{slantedDelta}
\,n\,d\,v$) contains a $d$-separated finite marker set $M$ at distance at least $d$ from
$(R_0.\mathrm{deltaExt}\,\delta)^c$ hitting every $v$-line through $R_0$. -/
theorem lem_1directionslanted2_of_delta {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {v : Fin n → ℤ}
    (hv : ∀ k : Fin n, v k ≠ 0) (R₀ : GenIntRect n) :
    ∃ M : Finset (Fin n → ℤ),
      (M : Set (Fin n → ℤ)) ⊆ (deltaExt R₀ (slantedDelta n d v)).toSet \ R₀.toSet ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → d ≤ intLInfDist x y) ∧
      (∀ x ∈ M, ∀ y ∉ (deltaExt R₀ (slantedDelta n d v)).toSet, d ≤ intLInfDist x y) ∧
      (∀ x ∈ R₀.toSet, ∃ a : ℤ, x + a • v ∈ M) := by
  classical
  let δ : ℕ := slantedDelta n d v
  let extremePt : Fin n → ℤ := fun k ↦ if 0 < v k then R₀.upper k else R₀.lower k
  let exitFace : Fin n → GenIntRect n :=
    fun i ↦ R₀.updateCoord i (extremePt i) (extremePt i) le_rfl
  let offset : Fin n → ℕ := fun i ↦ slantedFaceOffset d v i.val
  let baseFace : Fin n → GenIntRect n := fun i ↦ shiftRect (exitFace i) ((offset i : ℤ) • v)
  have hM_each : ∀ i : Fin n, ∃ Mi : Finset (Fin n → ℤ),
      (Mi : Set (Fin n → ℤ)) ⊆ genParallelopiped (baseFace i) v i (slantedHeight n d v i) ∧
      (∀ x ∈ Mi, ∀ y ∈ Mi, x ≠ y → d ≤ intLInfDist x y) ∧
      (∀ x ∈ infGenParallelopiped (baseFace i) v, ∃ a : ℤ, x + a • v ∈ Mi) :=
    fun i ↦ lem_1directionslanted_of_height hd hv i (baseFace i)
      (by simp [baseFace, shiftRect, exitFace])
  let Mi : Fin n → Finset (Fin n → ℤ) := fun i ↦ (hM_each i).choose
  have hMi_param : ∀ (i : Fin n) {x : Fin n → ℤ}, x ∈ Mi i →
      ∃ t : ℝ, (offset i : ℝ) ≤ t ∧ t ≤ (offset i : ℝ) + (slantedHeight n d v i : ℝ) ∧
        (∀ k : Fin n, (R₀.lower k : ℝ) ≤ (x k : ℝ) - t * (v k : ℝ) ∧
          (x k : ℝ) - t * (v k : ℝ) ≤ (R₀.upper k : ℝ)) ∧
        (x i : ℝ) - t * (v i : ℝ) = (extremePt i : ℝ) := fun i x hx ↦ by
    obtain ⟨u, hu0, huh, hx_rect⟩ := (hM_each i).choose_spec.1 hx
    have hvi_ge1 : (1 : ℝ) ≤ |(v i : ℝ)| := by
      exact_mod_cast (by rw [← Int.natCast_natAbs]; exact_mod_cast Int.natAbs_pos.mpr (hv i) :
        (1 : ℤ) ≤ |(v i)|)
    have huh' := huh.trans (div_le_self (Nat.cast_nonneg _) hvi_ge1)
    refine ⟨u + (offset i : ℝ), by linarith, by linarith, fun k ↦ ?_, ?_⟩
    · have hxk := hx_rect k
      rw [show (x k : ℝ) - (u + (offset i : ℝ)) * (v k : ℝ) =
        (x k : ℝ) - u * (v k : ℝ) - (offset i : ℝ) * (v k : ℝ) by ring]
      by_cases hki : k = i
      · subst hki; simp only [baseFace, shiftRect, exitFace, GenIntRect.updateCoord_lower,
          GenIntRect.updateCoord_upper, Function.update_self, Pi.smul_apply, smul_eq_mul,
          Int.cast_add, Int.cast_mul, Int.cast_natCast] at hxk
        rw [show (x k : ℝ) - u * (v k : ℝ) - (offset k : ℝ) * (v k : ℝ) = (extremePt k : ℝ) by
          linarith]
        dsimp only [extremePt]; have hRk : (R₀.lower k : ℝ) ≤ (R₀.upper k : ℝ) := by
          exact_mod_cast R₀.le k
        split_ifs <;> [exact ⟨hRk, le_rfl⟩; exact ⟨le_rfl, hRk⟩]
      · simp only [baseFace, shiftRect, exitFace, GenIntRect.updateCoord_lower,
          GenIntRect.updateCoord_upper, Function.update_of_ne hki, Pi.smul_apply, smul_eq_mul,
          Int.cast_add, Int.cast_mul, Int.cast_natCast] at hxk; exact ⟨by linarith, by linarith⟩
    · have hxi := hx_rect i; simp only [baseFace, shiftRect, exitFace, GenIntRect.updateCoord_lower,
        GenIntRect.updateCoord_upper, Function.update_self, Pi.smul_apply, smul_eq_mul,
        Int.cast_add, Int.cast_mul, Int.cast_natCast] at hxi; linarith
  have hv_norm_pos : 1 ≤ intLInfNorm v :=
    (Nat.succ_le_of_lt (Int.natAbs_pos.mpr (hv ⟨0, hn⟩))).trans (natAbs_le_intLInfNorm v ⟨0, hn⟩)
  have hdelta_bound : ∀ i : Fin n,
      (offset i + slantedHeight n d v i) * intLInfNorm v + d ≤ δ := fun i ↦ by
    have hstep := slantedFaceOffset_step d v i.isLt; rw [Fin.eta] at hstep
    have hle_n := slantedFaceOffset_add_height_le d v (i.val + 1) i.isLt
    have hsum_le := Finset.sum_le_sum_of_subset (f := slantedHeight n d v)
      (Finset.filter_subset (fun j : Fin n ↦ j.val < i.val + 1) Finset.univ)
    have h1 : offset i + slantedHeight n d v i ≤ n * d + ∑ j : Fin n, slantedHeight n d v j := by
      have : (i.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d i.isLt; dsimp only [offset]; omega
    have h2 : (offset i + slantedHeight n d v i) * intLInfNorm v + d ≤
        (n * d + ∑ j : Fin n, slantedHeight n d v j) * intLInfNorm v + d * intLInfNorm v := by
      have := Nat.mul_le_mul_right (intLInfNorm v) h1
      have := Nat.le_mul_of_pos_right d hv_norm_pos; omega
    exact h2.trans_eq (by dsimp only [δ, slantedDelta]; rw [add_mul, Finset.sum_mul]; ring)
  have hMi_inner : ∀ (i : Fin n) {x : Fin n → ℤ}, x ∈ Mi i →
      ∀ k : Fin n, R₀.lower k - (δ : ℤ) + (d : ℤ) ≤ x k ∧
        x k ≤ R₀.upper k + (δ : ℤ) - (d : ℤ) := fun i x hx k ↦ by
    obtain ⟨t, ht_lo, ht_hi, hx_rect, _⟩ := hMi_param i hx
    have hxk := hx_rect k; have hdd : d ≤ δ := (Nat.le_add_left d _).trans (hdelta_bound i)
    have hprod : |t * (v k : ℝ)| ≤ (δ : ℝ) - (d : ℝ) := by
      rw [abs_mul, abs_of_nonneg ((Nat.cast_nonneg (offset i)).trans ht_lo)]
      have hnat : (offset i + slantedHeight n d v i) * intLInfNorm v ≤ δ - d := by
        have := hdelta_bound i; omega
      have h2 : ((offset i + slantedHeight n d v i : ℕ) : ℝ) * (intLInfNorm v : ℝ) ≤
          (δ : ℝ) - (d : ℝ) :=
        (by push_cast [hdd]; rfl : ((δ - d : ℕ) : ℝ) = (δ : ℝ) - (d : ℝ)) ▸
          (by exact_mod_cast hnat)
      exact (mul_le_mul (by push_cast; exact ht_hi) (real_abs_le_intLInfNorm v k)
        (abs_nonneg _) (Nat.cast_nonneg _)).trans h2
    rw [abs_le] at hprod
    exact ⟨by exact_mod_cast (by linarith : (R₀.lower k : ℝ) - (δ : ℝ) + (d : ℝ) ≤ (x k : ℝ)),
      by exact_mod_cast (by linarith : (x k : ℝ) ≤ (R₀.upper k : ℝ) + (δ : ℝ) - (d : ℝ))⟩
  refine ⟨Finset.univ.biUnion Mi, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
    refine ⟨fun k ↦ by have := hMi_inner i hxi k; simp; omega, fun hxR ↦ ?_⟩
    obtain ⟨t, ht_lo, _, _, hxi_ext⟩ := hMi_param i hxi
    have h1 : (1 : ℝ) ≤ t :=
      (by exact_mod_cast one_le_slantedFaceOffset d v i.val : (1 : ℝ) ≤ (offset i : ℝ)).trans ht_lo
    have hxiR := hxR i; dsimp only [extremePt] at hxi_ext
    by_cases hvi : 0 < v i
    · simp only [hvi, ↓reduceIte] at hxi_ext
      have hvi_r : (0 : ℝ) < (v i : ℝ) := by exact_mod_cast hvi
      have : R₀.upper i < x i := by exact_mod_cast (by nlinarith : (R₀.upper i : ℝ) < (x i : ℝ))
      omega
    · have hvi_r : (v i : ℝ) < 0 := by exact_mod_cast lt_of_le_of_ne (not_lt.mp hvi) (hv i)
      simp only [hvi, ↓reduceIte] at hxi_ext
      have : x i < R₀.lower i := by exact_mod_cast (by nlinarith : (x i : ℝ) < (R₀.lower i : ℝ))
      omega
  · intro x hx y hy hne
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j, _, hyj⟩ := Finset.mem_biUnion.mp hy
    by_cases hij : i = j
    · subst hij; exact (hM_each i).choose_spec.2.1 x hxi y hyj hne
    · have hsep_lt : ∀ {a b : Fin n} {u w : Fin n → ℤ},
          a.val < b.val → u ∈ Mi a → w ∈ Mi b → d ≤ intLInfDist u w := fun {a b u w} hab hu hw ↦ by
        obtain ⟨tu, _, htu_hi, hu_rect, _⟩ := hMi_param a hu
        obtain ⟨tw, htw_lo, _, _, hwb_ext⟩ := hMi_param b hw
        have hstep : offset a + slantedHeight n d v a + d ≤ offset b := by
          have h1 := slantedFaceOffset_step d v a.isLt; rw [Fin.eta] at h1
          have h2 := slantedFaceOffset_mono d v (show a.val + 1 ≤ b.val by omega)
          dsimp only [offset]; omega
        have htdiff : (d : ℝ) ≤ tw - tu := by
          have : (offset a : ℝ) + (slantedHeight n d v a : ℝ) + (d : ℝ) ≤ (offset b : ℝ) := by
            exact_mod_cast hstep
          linarith
        have hub := hu_rect b
        have hnat : d ≤ (u b - w b).natAbs := by
          by_cases hvb : 0 < v b
          · have hvb_ge1 : (1 : ℝ) ≤ (v b : ℝ) := by exact_mod_cast hvb
            have h2 : (w b : ℝ) - tw * (v b : ℝ) = (R₀.upper b : ℝ) := by
              simpa only [extremePt, hvb, ↓reduceIte] using hwb_ext
            have : (d : ℤ) ≤ w b - u b := by exact_mod_cast (by
              have : (tw - tu) * (v b : ℝ) ≤ (w b : ℝ) - (u b : ℝ) := by linarith [hub.2]
              nlinarith : (d : ℝ) ≤ (w b : ℝ) - (u b : ℝ))
            omega
          · have hvb_le1 : (v b : ℝ) ≤ -1 := by
              exact_mod_cast (show v b ≤ -1 by have := hv b; omega)
            have h2 : (w b : ℝ) - tw * (v b : ℝ) = (R₀.lower b : ℝ) := by
              simpa only [extremePt, hvb, ↓reduceIte] using hwb_ext
            have : (d : ℤ) ≤ u b - w b := by exact_mod_cast (by
              have : (tw - tu) * (-(v b : ℝ)) ≤ (u b : ℝ) - (w b : ℝ) := by linarith [hub.1]
              nlinarith : (d : ℝ) ≤ (u b : ℝ) - (w b : ℝ))
            omega
        exact hnat.trans (natAbs_le_intLInfNorm (u - w) b)
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact hsep_lt hlt hxi hyj
      · rw [intLInfDist_comm]; exact hsep_lt hgt hyj hxi
  · intro x hx y hy
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    have hy' : ¬ ∀ k : Fin n, (deltaExt R₀ δ).lower k ≤ y k ∧ y k ≤ (deltaExt R₀ δ).upper k :=
      fun h ↦ hy fun k ↦ h k
    rw [not_forall] at hy'; obtain ⟨k, hyk⟩ := hy'
    simp only [deltaExt_lower, deltaExt_upper, not_and_or, not_le] at hyk
    have hinner := hMi_inner i hxi k
    exact (show d ≤ (x k - y k).natAbs by rcases hyk with _ | _ <;> omega).trans
      (natAbs_le_intLInfNorm (x - y) k)
  · intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion_exitFace_infGenParallelopiped hn R₀ hv hx
    obtain ⟨a, ha⟩ := (hM_each i).choose_spec.2.2 x
      ((mem_infGenParallelopiped_shiftRect (exitFace i) v (offset i : ℤ) x).mpr hxi)
    exact ⟨a, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩⟩

/-- Slanted annular marker lemma: for $n, d \ge 1$ and $v \in \mathbb{Z}^n$ with all coordinates
nonzero, there exists $\delta \ge 1$ such that for any generalized rectangle $R_0$, the
$\delta$-shell $(R_0.\mathrm{deltaExt}\,\delta) \setminus R_0$ contains a $d$-separated finite
marker set $M$ at distance at least $d$ from $(R_0.\mathrm{deltaExt}\,\delta)^c$ hitting every
$v$-line through $R_0$. -/
theorem lem_1directionslanted2 {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {v : Fin n → ℤ}
    (hv : ∀ k : Fin n, v k ≠ 0) :
    ∃ δ : ℕ, 1 ≤ δ ∧ ∀ R₀ : GenIntRect n,
      ∃ M : Finset (Fin n → ℤ),
        (M : Set (Fin n → ℤ)) ⊆ (deltaExt R₀ δ).toSet \ R₀.toSet ∧
        (∀ x ∈ M, ∀ y ∈ M, x ≠ y → d ≤ intLInfDist x y) ∧
        (∀ x ∈ M, ∀ y ∉ (deltaExt R₀ δ).toSet, d ≤ intLInfDist x y) ∧
        (∀ x ∈ R₀.toSet, ∃ a : ℤ, x + a • v ∈ M) :=
  ⟨slantedDelta n d v, one_le_slantedDelta hn hd hv,
    fun R₀ ↦ lem_1directionslanted2_of_delta hn hd hv R₀⟩

end SlantedOneDirection

section Witnesses

private def vec2 (a b : ℤ) : Fin 2 → ℤ := fun i ↦ if i.val = 0 then a else b

private def rect2 (a₀ b₀ a₁ b₁ : ℤ) (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) : GenIntRect 2 :=
  ⟨vec2 a₀ a₁, vec2 b₀ b₁, fun ⟨k, hk⟩ ↦ by dsimp only [vec2]; split_ifs <;> omega⟩

private lemma vec2_mem_rect2 {a₀ b₀ a₁ b₁ t : ℤ} {h₀ : a₀ ≤ b₀} {h₁ : a₁ ≤ b₁}
    (ha : a₀ ≤ 0 ∧ 0 ≤ b₀) (ht : a₁ ≤ t ∧ t ≤ b₁) :
    vec2 0 t ∈ (rect2 a₀ b₀ a₁ b₁ h₀ h₁).toSet := fun ⟨k, hk⟩ ↦ by
  dsimp only [rect2, vec2]; split_ifs <;> omega

private lemma two_le_card_line {w : Fin 2 → ℤ} {M : Finset (Fin 2 → ℤ)} (hw : w 0 ≠ 0)
    {a₀ a₁ : ℤ} (h₀ : vec2 0 0 + a₀ • w ∈ M) (h₁ : vec2 0 1 + a₁ • w ∈ M) : 2 ≤ M.card := by
  have hne : vec2 0 0 + a₀ • w ≠ vec2 0 1 + a₁ • w := fun h ↦ by
    have h0 := congr_fun h 0; have h1 := congr_fun h 1
    simp only [vec2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.val_zero, ↓reduceIte,
      Fin.val_one, one_ne_zero, zero_add] at h0 h1
    have ha : a₀ = a₁ := mul_right_cancel₀ hw h0
    subst ha; omega
  have hsub : ({vec2 0 0 + a₀ • w, vec2 0 1 + a₁ • w} : Finset (Fin 2 → ℤ)) ⊆ M := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_insert_of_notMem (Finset.mem_singleton.not.mpr hne),
    Finset.card_singleton] at hle

/-- Non-vacuity witness for `lem_1directiongen`: on a nondegenerate $2$-dimensional rectangle $R$
with $\alpha = 2$, $d = 2$, and direction $0$, there exists a $2$-separated marker set
$M \subseteq R$ of cardinality at least $2$ hitting every $(2 \mathbf{e}_0)$-line through $R$. -/
theorem exists_witness_lem_1directiongen :
    ∃ (R : GenIntRect 2) (M : Finset (Fin 2 → ℤ)),
      R.IsNondegen ∧ 2 ≤ M.card ∧ (M : Set (Fin 2 → ℤ)) ⊆ R.toSet ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → 2 ≤ intLInfDist x y) ∧
      (∀ x ∈ R.toSet, ∃ a : ℤ, x + a • ((2 : ℤ) • stdBasisVec 2 0) ∈ M) := by
  let R := rect2 0 16 0 1 (by omega) (by omega)
  have hR : genDirHeight 2 2 2 ≤ R.sideCard 0 := by
    rw [genDirHeight_def, GenIntRect.sideCard_def]; norm_num [R, rect2, vec2]
  obtain ⟨M, hsub, hsep, hcov⟩ := lem_1directiongen (d := 2) (by omega) (α := 2) (by omega) 0 R hR
  obtain ⟨a₀, ha₀⟩ := hcov (vec2 0 0) (vec2_mem_rect2 ⟨le_rfl, by omega⟩ ⟨le_rfl, by omega⟩)
  obtain ⟨a₁, ha₁⟩ := hcov (vec2 0 1) (vec2_mem_rect2 ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩)
  exact ⟨R, M, fun ⟨k, hk⟩ ↦ by dsimp only [R, rect2, vec2]; split_ifs <;> omega,
    two_le_card_line (by simp [stdBasisVec_self]) ha₀ ha₁, hsub, hsep, hcov⟩

/-- Non-vacuity witness for `lem_1directiongenmultiple`: on a nondegenerate $2$-dimensional
rectangle $R$ with $d = 2$, direction $0$, and steps $(2, 3)$, there exists a $2$-separated
marker set $M \subseteq R$ of cardinality at least $2$ hitting every $(2 \mathbf{e}_0)$-line and
every $(3 \mathbf{e}_0)$-line through $R$. -/
theorem exists_witness_lem_1directiongenmultiple :
    ∃ (R : GenIntRect 2) (M : Finset (Fin 2 → ℤ)),
      R.IsNondegen ∧ 2 ≤ M.card ∧ (M : Set (Fin 2 → ℤ)) ⊆ R.toSet ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → 2 ≤ intLInfDist x y) ∧
      (∀ j : Fin 2, ∀ x ∈ R.toSet,
        ∃ a : ℤ, x + a • ((fun k : Fin 2 ↦ if k.val = 0 then (2 : ℤ) else 3) j •
          stdBasisVec 2 0) ∈ M) := by
  let α : Fin 2 → ℤ := fun k ↦ if k.val = 0 then 2 else 3
  have hα : ∀ j : Fin 2, α j ≠ 0 := fun ⟨j, hj⟩ ↦ by dsimp only [α]; split_ifs <;> omega
  let D : ℕ := genMultiDirHeight 2 2 α
  have hD : 1 ≤ D := one_le_genMultiDirHeight (by omega) (by omega) hα
  let R := rect2 0 (D : ℤ) 0 1 (by omega) (by omega)
  obtain ⟨M, hsub, hsep, hcov⟩ := lem_1directiongenmultiple_of_sideCard (d := 2) (by omega) α hα 0 R
    (by rw [GenIntRect.sideCard_def]; dsimp only [R, rect2, vec2]; omega)
  obtain ⟨a₀, ha₀⟩ := hcov 0 (vec2 0 0) (vec2_mem_rect2 ⟨le_rfl, by omega⟩ ⟨le_rfl, by omega⟩)
  obtain ⟨a₁, ha₁⟩ := hcov 0 (vec2 0 1) (vec2_mem_rect2 ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩)
  exact ⟨R, M, fun ⟨k, hk⟩ ↦ by dsimp only [R, rect2, vec2]; split_ifs <;> omega,
    two_le_card_line (by simp [α, stdBasisVec_self]) ha₀ ha₁, hsub, hsep, hcov⟩

/-- Non-vacuity witness for `lem_1directionslanted`: for $v = (1, 2)$, $d = 2$, direction $0$, and
base $S = \{0\} \times [0, 2]$, there exists a $2$-separated marker set $M$ of cardinality at least
$2$ inside `genParallelopiped S v 0 (slantedHeight 2 2 v 0)` covering every $v$-line of
`infGenParallelopiped S v`. -/
theorem exists_witness_lem_1directionslanted :
    ∃ (S : GenIntRect 2) (M : Finset (Fin 2 → ℤ)),
      S.lower 0 = S.upper 0 ∧ S.lower 1 < S.upper 1 ∧ 2 ≤ M.card ∧
      (M : Set (Fin 2 → ℤ)) ⊆
        genParallelopiped S (fun k : Fin 2 ↦ if k.val = 0 then 1 else 2) 0
          (slantedHeight 2 2 (fun k : Fin 2 ↦ if k.val = 0 then 1 else 2) 0) ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → 2 ≤ intLInfDist x y) ∧
      (∀ x ∈ infGenParallelopiped S (fun k : Fin 2 ↦ if k.val = 0 then 1 else 2),
        ∃ a : ℤ, x + a • (fun k : Fin 2 ↦ if k.val = 0 then 1 else 2) ∈ M) := by
  let v : Fin 2 → ℤ := fun k ↦ if k.val = 0 then 1 else 2
  have hv : ∀ k : Fin 2, v k ≠ 0 := fun ⟨k, hk⟩ ↦ by dsimp only [v]; split_ifs <;> omega
  let S := rect2 0 0 0 2 le_rfl (by omega)
  obtain ⟨M, hsub, hsep, hcov⟩ :=
    lem_1directionslanted_of_height (d := 2) (by omega) hv 0 S (by dsimp only [S, rect2, vec2]; rfl)
  obtain ⟨a₀, ha₀⟩ := hcov (vec2 0 0) (toSet_subset_infGenParallelopiped S v
    (vec2_mem_rect2 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, by omega⟩))
  obtain ⟨a₁, ha₁⟩ := hcov (vec2 0 1) (toSet_subset_infGenParallelopiped S v
    (vec2_mem_rect2 ⟨le_rfl, le_rfl⟩ ⟨by omega, by omega⟩))
  exact ⟨S, M, rfl, by dsimp only [S, rect2, vec2]; omega,
    two_le_card_line (by simp [v]) ha₀ ha₁, hsub, hsep, hcov⟩

/-- Non-vacuity witness for `lem_1directionslanted2`: for $R_0 = [0, 2] \times [0, 2]$,
$v = (2, 3)$, and $d = 2$, there exists a $2$-separated marker set $M$ of cardinality at least $2$
in $(R_0.\mathrm{deltaExt}\,\delta) \setminus R_0$ at distance at least $2$ from the complement of
the $\delta$-extension covering every $v$-line through $R_0$. -/
theorem exists_witness_lem_1directionslanted2 :
    ∃ (R₀ : GenIntRect 2) (M : Finset (Fin 2 → ℤ)),
      R₀.IsNondegen ∧ 2 ≤ M.card ∧
      (M : Set (Fin 2 → ℤ)) ⊆
        (deltaExt R₀ (slantedDelta 2 2 (fun k : Fin 2 ↦ if k.val = 0 then 2 else 3))).toSet \
          R₀.toSet ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → 2 ≤ intLInfDist x y) ∧
      (∀ x ∈ M, ∀ y ∉ (deltaExt R₀ (slantedDelta 2 2
        (fun k : Fin 2 ↦ if k.val = 0 then 2 else 3))).toSet, 2 ≤ intLInfDist x y) ∧
      (∀ x ∈ R₀.toSet, ∃ a : ℤ,
        x + a • (fun k : Fin 2 ↦ if k.val = 0 then 2 else 3) ∈ M) := by
  let v : Fin 2 → ℤ := fun k ↦ if k.val = 0 then 2 else 3
  have hv : ∀ k : Fin 2, v k ≠ 0 := fun ⟨k, hk⟩ ↦ by dsimp only [v]; split_ifs <;> omega
  let R₀ := rect2 0 2 0 2 (by omega) (by omega)
  obtain ⟨M, hsub, hsep, hcomp, hcov⟩ :=
    lem_1directionslanted2_of_delta (n := 2) (d := 2) (by omega) (by omega) hv R₀
  obtain ⟨a₀, ha₀⟩ := hcov (vec2 0 0) (vec2_mem_rect2 ⟨le_rfl, by omega⟩ ⟨le_rfl, by omega⟩)
  obtain ⟨a₁, ha₁⟩ := hcov (vec2 0 1) (vec2_mem_rect2 ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩)
  exact ⟨R₀, M, fun ⟨k, hk⟩ ↦ by dsimp only [R₀, rect2, vec2]; split_ifs <;> omega,
    two_le_card_line (by simp [v]) ha₀ ha₁, hsub, hsep, hcomp, hcov⟩

end Witnesses

end Papers.arxiv_2502_00598
