module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Yang, Qipeng Zhang, "Limit cycles
   appearing from the perturbation of a cubic isochronous center", arXiv:2503.09014,
   https://arxiv.org/abs/2503.09014. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Vanishing Order, Iterated Rolle Bounds, and Perturbation Zero Stability

Standard-Lean-axioms analytic and algebraic bounds supporting the zero-count estimate in
`main.tex:196–199` of Jihua Yang and Qipeng Zhang, *Limit cycles appearing from the perturbation
of a cubic isochronous center* (`arXiv:2503.09014`):

## Main declarations

1. **Vanishing order `HasVanishingOrderAt`**: definition, `_def`/`_iff` API, Leibniz invariance
   (`hasVanishingOrderAt_mul_left_iff_of_ne_zero`, `hasVanishingOrderAt_mul_right`), and
   polynomial multiplicity divisibility (`Polynomial.dvd_pow_of_hasVanishingOrderAt`,
   `Polynomial.sum_hasVanishingOrderAt_le_natDegree`).
2. **Iterated Rolle theorems**: `iteratedRolle_distinct_zeros` for distinct zeros on compact
   subintervals, and `iteratedRolle_multiplicity_bound` relating total zero multiplicity of `f`
   and `deriv f` on an open interval.
3. **Polynomial-radical zero bound**: `polynomial_radical_sq_eq_zero_imp` and
   `polynomial_radical_vanishing_order_sum_le` bounding the total vanishing order of
   `φ(h) + ψ(h) √(1 - h²)` on `(-1, 1)` by `2 * max φ.natDegree (ψ.natDegree + 1)`.
4. **Perturbation zero-count stability**: `continuousOn_iteratedDeriv_slice` and
   `perturbation_zero_count_le` via compactness and Rolle clustering.

## Source correspondence

- `main.tex:196–199` (polynomial-radical numerator and Rolle zero-count bound).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Finset Set
open scoped ContDiff Topology

namespace Papers.arxiv_2503_09014

/-! ### 1. Vanishing Order `HasVanishingOrderAt` and Polynomial Multiplicity -/

/-- A function `f : ℝ → ℝ` has vanishing order at least `m` at `x` when its iterated
derivatives of orders `0, ..., m - 1` vanish at `x`. -/
def HasVanishingOrderAt (f : ℝ → ℝ) (x : ℝ) (m : ℕ) : Prop :=
  ∀ j < m, iteratedDeriv j f x = 0

/-- Defining equality for `HasVanishingOrderAt`. -/
theorem hasVanishingOrderAt_def (f : ℝ → ℝ) (x : ℝ) (m : ℕ) :
    HasVanishingOrderAt f x m = (∀ j < m, iteratedDeriv j f x = 0) := by rfl

/-- Characterization of `HasVanishingOrderAt`. -/
@[simp, grind =]
theorem hasVanishingOrderAt_iff {f : ℝ → ℝ} {x : ℝ} {m : ℕ} :
    HasVanishingOrderAt f x m ↔ ∀ j < m, iteratedDeriv j f x = 0 := by exact Iff.rfl

/-- Monotonicity of vanishing order in `m`. -/
theorem HasVanishingOrderAt.mono {f : ℝ → ℝ} {x : ℝ} {m n : ℕ}
    (h : HasVanishingOrderAt f x n) (hmn : m ≤ n) : HasVanishingOrderAt f x m :=
  fun j hj ↦ h j (lt_of_lt_of_le hj hmn)

/-- Vanishing order is preserved under negation. -/
theorem HasVanishingOrderAt.neg {f : ℝ → ℝ} {x : ℝ} {m : ℕ} (h : HasVanishingOrderAt f x m) :
    HasVanishingOrderAt (-f) x m := fun j hj ↦ by
  rw [iteratedDeriv_neg, h j hj, neg_zero]

/-- Vanishing order is preserved under pointwise negation. -/
theorem HasVanishingOrderAt.fun_neg {f : ℝ → ℝ} {x : ℝ} {m : ℕ}
    (h : HasVanishingOrderAt f x m) : HasVanishingOrderAt (fun y ↦ -f y) x m :=
  h.neg

/-- Every function has vanishing order at least `0` at any point. -/
theorem HasVanishingOrderAt.zero (f : ℝ → ℝ) (x : ℝ) : HasVanishingOrderAt f x 0 :=
  fun _ hj ↦ (Nat.not_lt_zero _ hj).elim

/-- Vanishing to order `1 ≤ m` implies `f x = 0`. -/
theorem HasVanishingOrderAt.apply_eq_zero {f : ℝ → ℝ} {x : ℝ} {m : ℕ}
    (h : HasVanishingOrderAt f x m) (hm : 1 ≤ m) : f x = 0 := by
  simpa only [iteratedDeriv_zero] using h 0 hm

/-- Inductive characterization of vanishing order `m + 1`. -/
theorem HasVanishingOrderAt.succ_iff {f : ℝ → ℝ} {x : ℝ} {m : ℕ} :
    HasVanishingOrderAt f x (m + 1) ↔ f x = 0 ∧ HasVanishingOrderAt (deriv f) x m := by
  constructor
  · intro h
    refine ⟨h.apply_eq_zero (Nat.succ_pos m), fun j hj ↦ ?_⟩
    rw [← iteratedDeriv_succ']
    exact h (j + 1) (Nat.add_lt_add_right hj 1)
  · rintro ⟨hx, hd⟩ j hj
    cases j with
    | zero => simpa only [iteratedDeriv_zero] using hx
    | succ k =>
      rw [iteratedDeriv_succ']
      exact hd k (Nat.lt_of_add_lt_add_right hj)

/-- Differentiating reduces vanishing order by one. -/
theorem HasVanishingOrderAt.deriv {f : ℝ → ℝ} {x : ℝ} {m : ℕ}
    (h : HasVanishingOrderAt f x m) : HasVanishingOrderAt (deriv f) x (m - 1) := by
  cases m with
  | zero => exact HasVanishingOrderAt.zero _ _
  | succ k => exact (HasVanishingOrderAt.succ_iff.mp h).2

/-- Vanishing order depends only on the germ of `f` at `x`. -/
theorem HasVanishingOrderAt.congr_nhds {f₁ f₂ : ℝ → ℝ} {x : ℝ} {m : ℕ}
    (hfg : f₁ =ᶠ[𝓝 x] f₂) : HasVanishingOrderAt f₁ x m ↔ HasVanishingOrderAt f₂ x m := by
  simp only [hasVanishingOrderAt_iff]
  exact forall₂_congr fun j _ ↦ by rw [hfg.iteratedDeriv_eq j]

/-- Vanishing order is preserved under left multiplication by a smooth factor. -/
theorem hasVanishingOrderAt_mul_right {g f : ℝ → ℝ} {x : ℝ} {N : ℕ∞ω} {m : ℕ}
    (hg : ContDiffAt ℝ N g x) (hf : ContDiffAt ℝ N f x) (hm : (m : ℕ∞ω) ≤ N)
    (hf0 : HasVanishingOrderAt f x m) :
    HasVanishingOrderAt (fun y ↦ g y * f y) x m := by
  intro j hj
  have hjN : (j : ℕ∞ω) ≤ N := le_trans (by exact_mod_cast hj.le) hm
  have hmul : (fun y ↦ g y * f y) = g * f := rfl
  rw [hmul, iteratedDeriv_mul (hg.of_le hjN) (hf.of_le hjN)]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : j - i < m := by omega
  rw [hf0 (j - i) hsub, mul_zero]

/-- Multiplying by a smooth factor that is nonzero at `x` preserves vanishing order up to `m`. -/
theorem hasVanishingOrderAt_mul_left_iff_of_ne_zero {f₁ f₂ w : ℝ → ℝ} {x : ℝ} {N : ℕ∞ω}
    {m : ℕ} (hfg : f₁ =ᶠ[𝓝 x] fun y ↦ w y * f₂ y) (hw : ContDiffAt ℝ N w x)
    (hf₂ : ContDiffAt ℝ N f₂ x) (hwx : w x ≠ 0) (hm : (m : ℕ∞ω) ≤ N) :
    HasVanishingOrderAt f₁ x m ↔ HasVanishingOrderAt f₂ x m := by
  rw [HasVanishingOrderAt.congr_nhds hfg]
  refine ⟨fun hmul j hj ↦ ?_, fun hf0 ↦ hasVanishingOrderAt_mul_right hw hf₂ hm hf0⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hjN : (j : ℕ∞ω) ≤ N := le_trans (by exact_mod_cast hj.le) hm
    have h0 : iteratedDeriv j (w * f₂) x = 0 := hmul j hj
    rw [iteratedDeriv_mul (hw.of_le hjN) (hf₂.of_le hjN)] at h0
    have hsum : ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * iteratedDeriv i w x * iteratedDeriv (j - i) f₂ x =
        w x * iteratedDeriv j f₂ x := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i hi hi0
        have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hlt : j - i < j := by omega
        rw [ih (j - i) hlt (lt_trans hlt hj), mul_zero]
      · simp
    rw [hsum] at h0
    exact (mul_eq_zero.mp h0).resolve_left hwx

/-- If a real polynomial vanishes to order `m` at `x`, then `(X - C x) ^ m` divides it. -/
theorem Polynomial.dvd_pow_of_hasVanishingOrderAt {P : Polynomial ℝ} {x : ℝ} {m : ℕ}
    (hP : HasVanishingOrderAt (fun y ↦ P.eval y) x m) :
    (Polynomial.X - Polynomial.C x) ^ m ∣ P := by
  have h1 : (1 : Polynomial ℝ).eval x ≠ 0 := by simp
  have hdvd := Polynomial.X_sub_C_pow_dvd_sub_sum_iteratedDeriv_mul (P := P) (Q := 1) h1 m
  have hsum : (∑ j ∈ Finset.range m,
      Polynomial.C (iteratedDeriv j (fun y ↦ P.eval y / (1 : Polynomial ℝ).eval y) x /
        (j.factorial : ℝ)) * (Polynomial.X - Polynomial.C x) ^ j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' : j < m := Finset.mem_range.mp hj
    have hfun : (fun y ↦ P.eval y / (1 : Polynomial ℝ).eval y) = fun y ↦ P.eval y := by
      ext y; simp
    rw [hfun, hP j hj', zero_div, map_zero, zero_mul]
  simpa only [hsum, zero_mul, sub_zero] using hdvd

/-- A nonzero real polynomial vanishing to order `m` at `x` has `m ≤ P.rootMultiplicity x`. -/
theorem Polynomial.le_rootMultiplicity_of_hasVanishingOrderAt {P : Polynomial ℝ} (hP0 : P ≠ 0)
    {x : ℝ} {m : ℕ} (hP : HasVanishingOrderAt (fun y ↦ P.eval y) x m) :
    m ≤ P.rootMultiplicity x :=
  (Polynomial.le_rootMultiplicity_iff hP0).mpr (Polynomial.dvd_pow_of_hasVanishingOrderAt hP)

/-- The sum of vanishing orders of a nonzero real polynomial over a `Finset` is at most
`P.natDegree`. -/
theorem Polynomial.sum_hasVanishingOrderAt_le_natDegree {P : Polynomial ℝ} (hP0 : P ≠ 0)
    (S : Finset ℝ) {m : ℝ → ℕ}
    (hS : ∀ x ∈ S, HasVanishingOrderAt (fun y ↦ P.eval y) x (m x)) :
    ∑ x ∈ S, m x ≤ P.natDegree := by
  calc
    ∑ x ∈ S, m x ≤ ∑ x ∈ S, P.rootMultiplicity x :=
      Finset.sum_le_sum fun x hx ↦
        Polynomial.le_rootMultiplicity_of_hasVanishingOrderAt hP0 (hS x hx)
    _ ≤ P.natDegree := Polynomial.sum_rootMultiplicity_le_natDegree P S

/-! ### 2. Iterated Rolle Theorems -/

private lemma rolle_finset_step {U : Set ℝ} {g : ℝ → ℝ} {S : Finset ℝ} {k : ℕ}
    (hcard : S.card = k + 1) (hg0 : ∀ x ∈ S, g x = 0) (hU : IsOpen U)
    (hSU : Icc (S.min' (Finset.card_pos.mp (hcard ▸ Nat.succ_pos k)))
      (S.max' (Finset.card_pos.mp (hcard ▸ Nat.succ_pos k))) ⊆ U)
    (hg : ContDiffOn ℝ 1 g U) :
    ∃ T : Finset ℝ, T.card = k ∧
      (T : Set ℝ) ⊆ Icc (S.min' (Finset.card_pos.mp (hcard ▸ Nat.succ_pos k)))
        (S.max' (Finset.card_pos.mp (hcard ▸ Nat.succ_pos k))) ∧
      ∀ y ∈ T, deriv g y = 0 := by
  classical
  have hSne : S.Nonempty := Finset.card_pos.mp (hcard ▸ Nat.succ_pos k)
  let e : Fin (k + 1) ↪o ℝ := S.orderEmbOfFin hcard
  have he_mem : ∀ i : Fin (k + 1), e i ∈ S := fun i ↦ Finset.orderEmbOfFin_mem S hcard i
  have hstep : ∀ i : Fin k, ∃ c ∈ Ioo (e i.castSucc) (e i.succ), deriv g c = 0 := by
    intro i
    have hlt : e i.castSucc < e i.succ := e.strictMono Fin.castSucc_lt_succ
    have hx0 : e i.castSucc ∈ S := he_mem i.castSucc
    have hx1 : e i.succ ∈ S := he_mem i.succ
    have hIccU : Icc (e i.castSucc) (e i.succ) ⊆ U := by
      refine Subset.trans (Icc_subset_Icc (S.min'_le _ hx0) (S.le_max' _ hx1)) hSU
    have hcont : ContinuousOn g (Icc (e i.castSucc) (e i.succ)) :=
      hg.continuousOn.mono hIccU
    have hderiv : ∀ y ∈ Ioo (e i.castSucc) (e i.succ), HasDerivAt g (deriv g y) y := by
      intro y hy
      have hyU : y ∈ U := hIccU (Ioo_subset_Icc_self hy)
      exact ((hg.differentiableOn one_ne_zero y hyU).differentiableAt
        (hU.mem_nhds hyU)).hasDerivAt
    exact exists_hasDerivAt_eq_zero hlt hcont (by rw [hg0 _ hx0, hg0 _ hx1]) hderiv
  choose c hc_mem hc_deriv using hstep
  have hc_strict : StrictMono c := by
    intro i j hij
    have hle : e i.succ ≤ e j.castSucc := e.monotone (Nat.succ_le_of_lt hij)
    exact lt_of_lt_of_le (hc_mem i).2 (le_trans hle (hc_mem j).1.le)
  refine ⟨Finset.univ.image c, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hc_strict.injective, Finset.card_fin]
  · intro y hy
    rcases Finset.mem_coe.mp hy with hy'
    rcases Finset.mem_image.mp hy' with ⟨i, _, rfl⟩
    exact ⟨le_trans (S.min'_le _ (he_mem i.castSucc)) (hc_mem i).1.le,
      le_trans (hc_mem i).2.le (S.le_max' _ (he_mem i.succ))⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact hc_deriv i

/-- Applying Rolle's theorem `r` times to `n + 1` distinct zeros of `f` produces `n + 1 - r`
distinct zeros of `iteratedDeriv r f` inside `[min S, max S]`. -/
theorem iteratedRolle_distinct_zeros {a b : ℝ} {U : Set ℝ} {f : ℝ → ℝ} {S : Finset ℝ}
    {n r : ℕ} (hcard : S.card = n + 1) (hf0 : ∀ x ∈ S, f x = 0)
    (hSab : (S : Set ℝ) ⊆ Icc a b) (hU : IsOpen U) (habU : Icc a b ⊆ U)
    (hf : ContDiffOn ℝ n f U) (hr : r ≤ n) :
    ∃ T : Finset ℝ, T.card = n + 1 - r ∧
      (T : Set ℝ) ⊆
        Icc (S.min' (Finset.card_pos.mp (hcard ▸ Nat.succ_pos n)))
          (S.max' (Finset.card_pos.mp (hcard ▸ Nat.succ_pos n))) ∧
      ∀ y ∈ T, iteratedDeriv r f y = 0 := by
  have hSne : S.Nonempty := Finset.card_pos.mp (hcard ▸ Nat.succ_pos n)
  have hSU : Icc (S.min' hSne) (S.max' hSne) ⊆ U := by
    refine Subset.trans ?_ habU
    exact Icc_subset_Icc (hSab (S.min'_mem hSne)).1 (hSab (S.max'_mem hSne)).2
  induction r with
  | zero =>
    refine ⟨S, by simp [hcard], fun x hx ↦ ⟨S.min'_le x hx, S.le_max' x hx⟩, fun y hy ↦ ?_⟩
    simpa only [iteratedDeriv_zero] using hf0 y hy
  | succ r ih =>
    obtain ⟨T₀, hT₀_card, hT₀_sub, hT₀_zero⟩ := ih (Nat.le_of_succ_le hr)
    have hT₀_pos : 0 < T₀.card := by omega
    have hT₀_ne : T₀.Nonempty := Finset.card_pos.mp hT₀_pos
    have hT₀_Icc : Icc (T₀.min' hT₀_ne) (T₀.max' hT₀_ne) ⊆ Icc (S.min' hSne) (S.max' hSne) :=
      Icc_subset_Icc (hT₀_sub (T₀.min'_mem hT₀_ne)).1 (hT₀_sub (T₀.max'_mem hT₀_ne)).2
    have hT₀_U : Icc (T₀.min' hT₀_ne) (T₀.max' hT₀_ne) ⊆ U := Subset.trans hT₀_Icc hSU
    have hf_succ : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞ω) f U :=
      hf.of_le (by exact_mod_cast hr)
    have hCD1_within : ContDiffOn ℝ 1 (iteratedDerivWithin r f U) U :=
      ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hU.uniqueDiffOn).mp
        hf_succ).2
    have hCD1 : ContDiffOn ℝ 1 (iteratedDeriv r f) U :=
      (contDiffOn_congr fun x hx ↦ iteratedDerivWithin_of_isOpen hU hx).mp hCD1_within
    have hT₀_card' : T₀.card = (n - r) + 1 := by omega
    obtain ⟨T, hT_card, hT_sub, hT_zero⟩ :=
      rolle_finset_step hT₀_card' hT₀_zero hU hT₀_U hCD1
    refine ⟨T, by omega, Subset.trans hT_sub hT₀_Icc, fun y hy ↦ ?_⟩
    rw [iteratedDeriv_succ]
    exact hT_zero y hy

/-- Rolle's theorem with multiplicity on an open interval `Ioo a b`: the total vanishing order
of `f` on `S ⊆ Ioo a b` is at most `1` plus the total vanishing order of `deriv f` on a finite
subset `T ⊆ Ioo a b`. -/
theorem iteratedRolle_multiplicity_bound {a b : ℝ} {U : Set ℝ} {f : ℝ → ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hU : IsOpen U) (hIooU : Ioo a b ⊆ U) (hf : ContDiffOn ℝ (N + 1) f U)
    {S : Finset ℝ} (hSne : S.Nonempty) (hS : (S : Set ℝ) ⊆ Ioo a b) (m : ℝ → ℕ)
    (hm : ∀ x ∈ S, 1 ≤ m x ∧ m x ≤ N + 1 ∧ HasVanishingOrderAt f x (m x)) :
    ∃ (T : Finset ℝ) (m' : ℝ → ℕ), (T : Set ℝ) ⊆ Ioo a b ∧
      (∀ x ∈ T, 1 ≤ m' x ∧ m' x ≤ N ∧ HasVanishingOrderAt (deriv f) x (m' x)) ∧
      ∑ x ∈ S, m x ≤ 1 + ∑ x ∈ T, m' x := by
  classical
  obtain ⟨k, hcard⟩ := Nat.exists_eq_succ_of_ne_zero hSne.card_ne_zero
  let e : Fin (k + 1) ↪o ℝ := S.orderEmbOfFin hcard
  have he_mem : ∀ i : Fin (k + 1), e i ∈ S := fun i ↦ Finset.orderEmbOfFin_mem S hcard i
  have hstep : ∀ i : Fin k, ∃ c ∈ Ioo (e i.castSucc) (e i.succ), deriv f c = 0 := by
    intro i
    have hlt : e i.castSucc < e i.succ := e.strictMono Fin.castSucc_lt_succ
    have hx0 : e i.castSucc ∈ S := he_mem i.castSucc
    have hx1 : e i.succ ∈ S := he_mem i.succ
    have hIcc_Ioo : Icc (e i.castSucc) (e i.succ) ⊆ Ioo a b :=
      Icc_subset_Ioo (hS hx0).1 (hS hx1).2
    have hIccU : Icc (e i.castSucc) (e i.succ) ⊆ U := Subset.trans hIcc_Ioo hIooU
    have hf1 : ContDiffOn ℝ 1 f U := hf.of_le (by norm_cast; omega)
    have hcont : ContinuousOn f (Icc (e i.castSucc) (e i.succ)) := hf1.continuousOn.mono hIccU
    have hderiv : ∀ y ∈ Ioo (e i.castSucc) (e i.succ), HasDerivAt f (deriv f y) y := by
      intro y hy
      have hyU : y ∈ U := hIccU (Ioo_subset_Icc_self hy)
      exact ((hf1.differentiableOn one_ne_zero y hyU).differentiableAt
        (hU.mem_nhds hyU)).hasDerivAt
    have hf0 : f (e i.castSucc) = 0 := (hm _ hx0).2.2.apply_eq_zero (hm _ hx0).1
    have hf1_eq : f (e i.succ) = 0 := (hm _ hx1).2.2.apply_eq_zero (hm _ hx1).1
    exact exists_hasDerivAt_eq_zero hlt hcont (by rw [hf0, hf1_eq]) hderiv
  choose c hc_mem hc_deriv using hstep
  have hc_strict : StrictMono c := by
    intro i j hij
    have hle : e i.succ ≤ e j.castSucc := e.monotone (Nat.succ_le_of_lt hij)
    exact lt_of_lt_of_le (hc_mem i).2 (le_trans hle (hc_mem j).1.le)
  have hc_notMem : ∀ i : Fin k, c i ∉ S := by
    intro i hi
    have hi' : c i ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin S hcard]
      exact hi
    obtain ⟨j, hj⟩ := hi'
    have hlt1 : e i.castSucc < e j := by rw [hj]; exact (hc_mem i).1
    have hlt2 : e j < e i.succ := by rw [hj]; exact (hc_mem i).2
    have hj1 : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp (e.strictMono.lt_iff_lt.mp hlt1)
    have hj2 : (j : ℕ) < (i : ℕ) + 1 := Fin.lt_def.mp (e.strictMono.lt_iff_lt.mp hlt2)
    omega
  let R : Finset ℝ := Finset.univ.image c
  let S_hi : Finset ℝ := S.filter (fun x ↦ 2 ≤ m x)
  let T : Finset ℝ := S_hi ∪ R
  let m' : ℝ → ℕ := fun x ↦ if x ∈ S then m x - 1 else 1
  have hR_card : R.card = k := by
    rw [Finset.card_image_of_injective _ hc_strict.injective, Finset.card_fin]
  have hR_notMem : ∀ x ∈ R, x ∉ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hc_notMem i
  have hdisj : Disjoint S_hi R := by
    rw [Finset.disjoint_left]
    intro x hxS hxR
    exact hR_notMem x hxR (Finset.mem_filter.mp hxS).1
  refine ⟨T, m', ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxS | hxR
    · exact hS (Finset.mem_filter.mp hxS).1
    · rcases Finset.mem_image.mp hxR with ⟨i, _, rfl⟩
      exact ⟨lt_trans (hS (he_mem i.castSucc)).1 (hc_mem i).1,
        lt_trans (hc_mem i).2 (hS (he_mem i.succ)).2⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hxS | hxR
    · have hxS' : x ∈ S := (Finset.mem_filter.mp hxS).1
      have h2 : 2 ≤ m x := (Finset.mem_filter.mp hxS).2
      have hmx := hm x hxS'
      simp only [m', hxS', ↓reduceIte]
      exact ⟨by omega, by omega, hmx.2.2.deriv⟩
    · have hxnot : x ∉ S := hR_notMem x hxR
      rcases Finset.mem_image.mp hxR with ⟨i, _, rfl⟩
      simp only [m', hxnot, ↓reduceIte]
      refine ⟨le_rfl, hN, ?_⟩
      intro j hj
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      simpa [hj0] using hc_deriv i
  · have hsum_S : ∑ x ∈ S, m x = ∑ x ∈ S, (m x - 1) + S.card := by
      have h1 : ∀ x ∈ S, m x = (m x - 1) + 1 := fun x hx ↦ by
        have := (hm x hx).1; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        mul_one]
    have hsum_hi : ∑ x ∈ S, (m x - 1) = ∑ x ∈ S_hi, m' x := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun x ↦ 2 ≤ m x)]
      have hlo : ∑ x ∈ S.filter (fun x ↦ ¬ 2 ≤ m x), (m x - 1) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hx' := Finset.mem_filter.mp hx
        have := (hm x hx'.1).1
        omega
      rw [hlo, add_zero]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp [m', (Finset.mem_filter.mp hx).1]
    have hsum_R : ∑ x ∈ R, m' x = k := by
      have h1 : ∀ x ∈ R, m' x = 1 := fun x hx ↦ by simp [m', hR_notMem x hx]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, hR_card]
    rw [hsum_S, hcard, hsum_hi, Finset.sum_union hdisj, hsum_R]
    omega

/-! ### 3. Zero Multiplicity Bound for `φ(h) + ψ(h) √(1 - h²)` -/

/-- If `φ² - (1 - X²) ψ² = 0` in `ℝ[X]`, then `φ = 0` and `ψ = 0`. -/
theorem polynomial_radical_sq_eq_zero_imp {φ ψ : Polynomial ℝ}
    (h : φ ^ 2 - (1 - Polynomial.X ^ 2) * ψ ^ 2 = 0) : φ = 0 ∧ ψ = 0 := by
  have heq : φ ^ 2 = (1 - Polynomial.X ^ 2) * ψ ^ 2 := sub_eq_zero.mp h
  by_cases hψ : ψ = 0
  · subst hψ
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      pow_eq_zero_iff] at heq
    exact ⟨heq, rfl⟩
  · exfalso
    have hfac : (1 : Polynomial ℝ) - Polynomial.X ^ 2 =
        (Polynomial.X - Polynomial.C 1) * -(Polynomial.X + 1) := by
      rw [map_one]
      ring
    have h1x_ne : (1 : Polynomial ℝ) - Polynomial.X ^ 2 ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.eval 0) h0
      simp at this
    have hq_ne : -(Polynomial.X + (1 : Polynomial ℝ)) ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.eval 1) h0
      norm_num at this
    have hq_mult : (-(Polynomial.X + (1 : Polynomial ℝ))).rootMultiplicity 1 = 0 := by
      apply Polynomial.rootMultiplicity_eq_zero
      intro hroot
      rw [Polynomial.IsRoot, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one] at hroot
      norm_num at hroot
    have h1x_mult : ((1 : Polynomial ℝ) - Polynomial.X ^ 2).rootMultiplicity 1 = 1 := by
      rw [hfac, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1)
        hq_ne), Polynomial.rootMultiplicity_X_sub_C_self, hq_mult, add_zero]
    have hrhs_ne : (1 - Polynomial.X ^ 2) * ψ ^ 2 ≠ 0 := mul_ne_zero h1x_ne (pow_ne_zero 2 hψ)
    have hφ_ne : φ ≠ 0 := by
      intro hφ0
      rw [hφ0, zero_pow (by norm_num)] at heq
      exact hrhs_ne heq.symm
    have hmult := congrArg (Polynomial.rootMultiplicity 1) heq
    rw [pow_two φ, pow_two ψ, Polynomial.rootMultiplicity_mul (mul_ne_zero hφ_ne hφ_ne),
      Polynomial.rootMultiplicity_mul (mul_ne_zero h1x_ne (mul_ne_zero hψ hψ)),
      Polynomial.rootMultiplicity_mul (mul_ne_zero hψ hψ), h1x_mult] at hmult
    omega

/-- Total vanishing order of `h ↦ φ.eval h + ψ.eval h * √(1 - h²)` on any finite subset of
`(-1, 1)` is at most `2 * max φ.natDegree (ψ.natDegree + 1)`, provided `(φ, ψ) ≠ (0, 0)`. -/
theorem polynomial_radical_vanishing_order_sum_le {φ ψ : Polynomial ℝ} (hne : φ ≠ 0 ∨ ψ ≠ 0)
    (S : Finset ℝ) (hS : (S : Set ℝ) ⊆ Ioo (-1 : ℝ) 1) (m : ℝ → ℕ)
    (hm : ∀ x ∈ S,
      HasVanishingOrderAt (fun h ↦ φ.eval h + ψ.eval h * Real.sqrt (1 - h ^ 2)) x (m x)) :
    ∑ x ∈ S, m x ≤ 2 * max φ.natDegree (ψ.natDegree + 1) := by
  let R : Polynomial ℝ := φ ^ 2 - (1 - Polynomial.X ^ 2) * ψ ^ 2
  have hR0 : R ≠ 0 := by
    intro h0
    rcases polynomial_radical_sq_eq_zero_imp h0 with ⟨rfl, rfl⟩
    exact hne.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
  have hR_van : ∀ x ∈ S, HasVanishingOrderAt (fun h ↦ R.eval h) x (m x) := by
    intro x hx
    have hx_pos : 0 < 1 - x ^ 2 := by
      have hx' := hS hx
      nlinarith [hx'.1, hx'.2]
    let w : ℝ → ℝ := fun h ↦ φ.eval h - ψ.eval h * Real.sqrt (1 - h ^ 2)
    let f₂ : ℝ → ℝ := fun h ↦ φ.eval h + ψ.eval h * Real.sqrt (1 - h ^ 2)
    have hsqrt_cd : ContDiffAt ℝ (m x) (fun h : ℝ ↦ Real.sqrt (1 - h ^ 2)) x :=
      ((contDiff_const.sub (contDiff_id.pow 2)).contDiffAt).sqrt hx_pos.ne'
    have hφ_cd : ContDiffAt ℝ (m x) (fun h : ℝ ↦ φ.eval h) x :=
      (φ.contDiff_aeval (𝕜 := ℝ) (m x)).contDiffAt
    have hψ_cd : ContDiffAt ℝ (m x) (fun h : ℝ ↦ ψ.eval h) x :=
      (ψ.contDiff_aeval (𝕜 := ℝ) (m x)).contDiffAt
    have hw_cd : ContDiffAt ℝ (m x) w x := hφ_cd.sub (hψ_cd.mul hsqrt_cd)
    have hf₂_cd : ContDiffAt ℝ (m x) f₂ x := hφ_cd.add (hψ_cd.mul hsqrt_cd)
    have hprod_van : HasVanishingOrderAt (fun h ↦ w h * f₂ h) x (m x) :=
      hasVanishingOrderAt_mul_right hw_cd hf₂_cd le_rfl (hm x hx)
    have hnhds : (fun h ↦ R.eval h) =ᶠ[𝓝 x] fun h ↦ w h * f₂ h := by
      filter_upwards [isOpen_Ioo.mem_nhds (hS hx)] with h hh
      have hh_pos : 0 < 1 - h ^ 2 := by nlinarith [hh.1, hh.2]
      have hsq : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hh_pos.le
      simp only [R, w, f₂, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_one, Polynomial.eval_X]
      linear_combination (ψ.eval h ^ 2) * hsq
    exact (HasVanishingOrderAt.congr_nhds hnhds).mpr hprod_van
  have hsum_le : ∑ x ∈ S, m x ≤ R.natDegree :=
    Polynomial.sum_hasVanishingOrderAt_le_natDegree hR0 S hR_van
  have hdeg_φ : (φ ^ 2).natDegree ≤ 2 * φ.natDegree := by
    calc (φ ^ 2).natDegree = (φ * φ).natDegree := by rw [pow_two]
      _ ≤ φ.natDegree + φ.natDegree := Polynomial.natDegree_mul_le
      _ = 2 * φ.natDegree := by omega
  have hdeg_one_sub : ((1 : Polynomial ℝ) - Polynomial.X ^ 2).natDegree ≤ 2 := by
    have h1 := Polynomial.natDegree_sub_le (1 : Polynomial ℝ) (Polynomial.X ^ 2)
    simpa only [Polynomial.natDegree_one, Polynomial.natDegree_X_pow, Nat.zero_max] using h1
  have hdeg_ψ : ((1 - Polynomial.X ^ 2) * ψ ^ 2).natDegree ≤ 2 * (ψ.natDegree + 1) := by
    calc ((1 - Polynomial.X ^ 2) * ψ ^ 2).natDegree
        ≤ ((1 : Polynomial ℝ) - Polynomial.X ^ 2).natDegree + (ψ ^ 2).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 2 + (ψ * ψ).natDegree := by rw [pow_two ψ]; exact Nat.add_le_add_right hdeg_one_sub _
      _ ≤ 2 + (ψ.natDegree + ψ.natDegree) :=
          Nat.add_le_add_left Polynomial.natDegree_mul_le 2
      _ = 2 * (ψ.natDegree + 1) := by omega
  have hdeg_R : R.natDegree ≤ 2 * max φ.natDegree (ψ.natDegree + 1) := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    exact max_le (le_trans hdeg_φ (by omega)) (le_trans hdeg_ψ (by omega))
  exact le_trans hsum_le hdeg_R

/-! ### 4. Perturbation Zero-Count Stability -/

/-- Joint continuity on `U ×ˢ V` of the `r`-th slice derivative
`p ↦ iteratedDeriv r (Ψ · p.2) p.1` when `Function.uncurry Ψ` is `C^N` on an open product
`U ×ˢ V` and `r ≤ N`. -/
theorem continuousOn_iteratedDeriv_slice {U V : Set ℝ} {Ψ : ℝ → ℝ → ℝ} {N : ℕ∞ω} {r : ℕ}
    (hU : IsOpen U) (hV : IsOpen V) (hΨ : ContDiffOn ℝ N (Function.uncurry Ψ) (U ×ˢ V))
    (hr : (r : ℕ∞ω) ≤ N) :
    ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv r (fun y ↦ Ψ y p.2) p.1) (U ×ˢ V) := by
  have heq : EqOn (fun p : ℝ × ℝ ↦ iteratedDeriv r (fun y ↦ Ψ y p.2) p.1)
      (fun p : ℝ × ℝ ↦
        iteratedFDerivWithin ℝ r (Function.uncurry Ψ) (U ×ˢ V) p (fun _ ↦ (1, 0)))
      (U ×ˢ V) := by
    rintro ⟨x, v⟩ ⟨hx, hv⟩
    let g : ℝ →ᴬ[ℝ] ℝ × ℝ :=
      (ContinuousAffineMap.id ℝ ℝ).prod (ContinuousAffineMap.const ℝ ℝ v)
    have hg_pre : g ⁻¹' (U ×ˢ V) = U := by
      ext y
      simp [g, hv]
    have hg_comp : Function.uncurry Ψ ∘ g = fun y ↦ Ψ y v := rfl
    have hft : HasFTaylorSeriesUpToOn N (Function.uncurry Ψ)
        (ftaylorSeriesWithin ℝ (Function.uncurry Ψ) (U ×ˢ V)) (U ×ˢ V) :=
      hΨ.ftaylorSeriesWithin (hU.prod hV).uniqueDiffOn
    have hft_slice_pre : HasFTaylorSeriesUpToOn N (Function.uncurry Ψ ∘ g)
        (fun y k ↦ (ftaylorSeriesWithin ℝ (Function.uncurry Ψ) (U ×ˢ V)
          (g y) k).compContinuousLinearMap fun _ ↦ g.contLinear)
        (g ⁻¹' (U ×ˢ V)) :=
      hft.comp_continuousAffineMap g
    have hft_slice : HasFTaylorSeriesUpToOn N (fun y ↦ Ψ y v)
        (fun y k ↦ (ftaylorSeriesWithin ℝ (Function.uncurry Ψ) (U ×ˢ V)
          (g y) k).compContinuousLinearMap fun _ ↦ g.contLinear)
        U := by
      simpa only [hg_pre, hg_comp] using hft_slice_pre
    have hifd : (iteratedFDerivWithin ℝ r (Function.uncurry Ψ) (U ×ˢ V)
          (x, v)).compContinuousLinearMap (fun _ ↦ g.contLinear) =
        iteratedFDerivWithin ℝ r (fun y ↦ Ψ y v) U x := by
      simpa [ftaylorSeriesWithin, g] using
        hft_slice.eq_iteratedFDerivWithin_of_uniqueDiffOn hr hU.uniqueDiffOn hx
    have hg_lin : g.contLinear 1 = ((1 : ℝ), (0 : ℝ)) := by
      rw [show (1 : ℝ) = (1 : ℝ) -ᵥ (0 : ℝ) by simp,
        ContinuousAffineMap.contLinear_apply_vsub]
      simp [g]
    have h1 : iteratedDeriv r (fun y ↦ Ψ y v) x =
        iteratedDerivWithin r (fun y ↦ Ψ y v) U x :=
      (iteratedDerivWithin_of_isOpen hU hx).symm
    dsimp only
    rw [h1, iteratedDerivWithin_eq_iteratedFDerivWithin, ← hifd]
    simp [ContinuousMultilinearMap.compContinuousLinearMap_apply, hg_lin]
  have hcont_ifd : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedFDerivWithin ℝ r (Function.uncurry Ψ) (U ×ˢ V) p) (U ×ˢ V) :=
    hΨ.continuousOn_iteratedFDerivWithin hr (hU.prod hV).uniqueDiffOn
  have hcont_eval : ContinuousOn
      (fun p : ℝ × ℝ ↦
        iteratedFDerivWithin ℝ r (Function.uncurry Ψ) (U ×ˢ V) p (fun _ ↦ (1, 0)))
      (U ×ˢ V) :=
    (continuous_eval_const (fun _ : Fin r ↦ ((1 : ℝ), (0 : ℝ)))).comp_continuousOn
      hcont_ifd
  exact hcont_eval.congr heq

/-- If every zero of `Ψ(·, 0)` in `[a, b]` counted with multiplicity up to `K + 1` sums to at
most `K`, then for all sufficiently small `ε`, `Ψ(·, ε)` has at most `K` distinct zeros in
`[a, b]`. -/
theorem perturbation_zero_count_le {a b δ₀ : ℝ} {U : Set ℝ} {K : ℕ} {Ψ : ℝ → ℝ → ℝ}
    (_hab : a ≤ b) (hU : IsOpen U) (habU : Icc a b ⊆ U) (hδ₀ : 0 < δ₀)
    (hΨ : ContDiffOn ℝ (K + 1) (Function.uncurry Ψ) (U ×ˢ Ioo (-δ₀) δ₀))
    (hbound : ∀ S : Finset ℝ, (S : Set ℝ) ⊆ Icc a b → ∀ m : ℝ → ℕ,
      (∀ x ∈ S, 1 ≤ m x ∧ m x ≤ K + 1 ∧ HasVanishingOrderAt (fun y ↦ Ψ y 0) x (m x)) →
      ∑ x ∈ S, m x ≤ K) :
    ∃ ε₁ ∈ Ioo (0 : ℝ) δ₀, ∀ ε ∈ Ioo (-ε₁) ε₁, ∀ T : Finset ℝ,
      (T : Set ℝ) ⊆ Icc a b → (∀ x ∈ T, Ψ x ε = 0) → T.card ≤ K := by
  classical
  by_contra hcon
  push Not at hcon
  have hseq : ∀ k : ℕ, ∃ ε ∈ Ioo (-(min (δ₀ / 2) (1 / ((k : ℝ) + 1))))
      (min (δ₀ / 2) (1 / ((k : ℝ) + 1))),
      ∃ x : Fin (K + 1) → ℝ, StrictMono x ∧ (∀ j, x j ∈ Icc a b) ∧ ∀ j, Ψ (x j) ε = 0 := by
    intro k
    let ε₁ : ℝ := min (δ₀ / 2) (1 / ((k : ℝ) + 1))
    have hε₁_pos : 0 < ε₁ := lt_min (half_pos hδ₀) (by positivity)
    have hε₁_lt : ε₁ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
    obtain ⟨ε, hε, T, hTab, hT0, hTcard⟩ := hcon ε₁ ⟨hε₁_pos, hε₁_lt⟩
    obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hTcard)
    let e : Fin (K + 1) ↪o ℝ := T'.orderEmbOfFin hT'card
    refine ⟨ε, hε, e, e.strictMono, ?_, ?_⟩
    · intro j
      exact hTab (hT'sub (Finset.orderEmbOfFin_mem T' hT'card j))
    · intro j
      exact hT0 _ (hT'sub (Finset.orderEmbOfFin_mem T' hT'card j))
  choose ε hε x hx_mono hx_mem hx_zero using hseq
  have hε_Ioo : ∀ k, ε k ∈ Ioo (-δ₀) δ₀ := by
    intro k
    have hlt : min (δ₀ / 2) (1 / ((k : ℝ) + 1)) < δ₀ :=
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
    exact ⟨lt_trans (neg_lt_neg hlt) (hε k).1, lt_trans (hε k).2 hlt⟩
  have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin (K + 1) ↦ Icc a b) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hx_pi : ∀ k, x k ∈ Set.pi Set.univ fun _ : Fin (K + 1) ↦ Icc a b :=
    fun k j _ ↦ hx_mem k j
  obtain ⟨y, hy_pi, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hx_pi
  have hy_mem : ∀ j, y j ∈ Icc a b := fun j ↦ hy_pi j (Set.mem_univ j)
  have hε_lim : Tendsto (fun k ↦ ε (φ k)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    refine ⟨N, fun k hk ↦ ?_⟩
    have hbd : |ε (φ k)| < 1 / ((φ k : ℝ) + 1) := by
      have h1 := (hε (φ k)).1
      have h2 := (hε (φ k)).2
      exact abs_lt.mpr ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) h1,
        lt_of_lt_of_le h2 (min_le_right _ _)⟩
    have hle : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      have hφ_ge : N ≤ φ k := le_trans hk (hφ_mono.id_le k)
      gcongr
    rw [Real.dist_eq, sub_zero]
    exact lt_trans (lt_of_lt_of_le hbd hle) hN
  let S : Finset ℝ := Finset.univ.image y
  let C : ℝ → Finset (Fin (K + 1)) := fun z ↦ Finset.univ.filter (fun j ↦ y j = z)
  have hS_sub : (S : Set ℝ) ⊆ Icc a b := by
    intro z hz
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨j, _, rfl⟩
    exact hy_mem j
  have hC_van : ∀ z ∈ S, HasVanishingOrderAt (fun t ↦ Ψ t 0) z (C z).card := by
    intro z hz
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨j₀, _, rfl⟩
    have hC_ne : (C (y j₀)).Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, rfl⟩⟩
    have hC_le : (C (y j₀)).card ≤ K + 1 := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (C (y j₀))
    intro r hr
    obtain ⟨m₀, hm₀⟩ := Nat.exists_eq_succ_of_ne_zero hC_ne.card_ne_zero
    have hr_le : r ≤ m₀ := by omega
    have hm₀_le : m₀ ≤ K := by omega
    have hc_seq : ∀ k : ℕ, ∃ c ∈ Icc a b,
        (∀ j ∈ C (y j₀), ∃ j₁ ∈ C (y j₀), ∃ j₂ ∈ C (y j₀),
          x (φ k) j₁ ≤ c ∧ c ≤ x (φ k) j₂) ∧
        iteratedDeriv r (fun t ↦ Ψ t (ε (φ k))) c = 0 := by
      intro k
      let Xk : Finset ℝ := (C (y j₀)).image (fun j ↦ x (φ k) j)
      have hXk_card : Xk.card = m₀ + 1 := by
        rw [Finset.card_image_of_injective _ (hx_mono (φ k)).injective, hm₀]
      have hXk_sub : (Xk : Set ℝ) ⊆ Icc a b := by
        intro w hw
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hw) with ⟨j, _, rfl⟩
        exact hx_mem (φ k) j
      have hXk_zero : ∀ w ∈ Xk, Ψ w (ε (φ k)) = 0 := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
        exact hx_zero (φ k) j
      have hslice_cd : ContDiffOn ℝ m₀ (fun t ↦ Ψ t (ε (φ k))) U := by
        have hcomp_map : MapsTo (fun t : ℝ ↦ (t, ε (φ k))) U (U ×ˢ Ioo (-δ₀) δ₀) :=
          fun t ht ↦ ⟨ht, hε_Ioo (φ k)⟩
        have hcd_all : ContDiffOn ℝ (K + 1) (fun t ↦ Ψ t (ε (φ k))) U :=
          hΨ.comp (contDiff_id.prodMk contDiff_const).contDiffOn hcomp_map
        exact hcd_all.of_le (by exact_mod_cast (by omega : m₀ ≤ K + 1))
      obtain ⟨Tk, hTk_card, hTk_sub, hTk_zero⟩ :=
        iteratedRolle_distinct_zeros hXk_card hXk_zero hXk_sub hU habU hslice_cd hr_le
      have hTk_ne : Tk.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨c, hcTk⟩ := hTk_ne
      have hXk_ne : Xk.Nonempty := Finset.card_pos.mp (by omega)
      have hcIcc := hTk_sub (Finset.mem_coe.mpr hcTk)
      have hmin_mem : Xk.min' hXk_ne ∈ Xk := Xk.min'_mem hXk_ne
      have hmax_mem : Xk.max' hXk_ne ∈ Xk := Xk.max'_mem hXk_ne
      rcases Finset.mem_image.mp hmin_mem with ⟨j₁, hj₁C, hj₁_eq⟩
      rcases Finset.mem_image.mp hmax_mem with ⟨j₂, hj₂C, hj₂_eq⟩
      refine ⟨c, ?_, ?_, hTk_zero c hcTk⟩
      · exact ⟨le_trans (hXk_sub hmin_mem).1 hcIcc.1, le_trans hcIcc.2 (hXk_sub hmax_mem).2⟩
      · intro _ _
        exact ⟨j₁, hj₁C, j₂, hj₂C, hj₁_eq ▸ hcIcc.1, hj₂_eq ▸ hcIcc.2⟩
    choose c hc_mem hc_bd hc_deriv using hc_seq
    have hc_lim : Tendsto c atTop (𝓝 (y j₀)) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      have hj_lim : ∀ j ∈ C (y j₀), ∃ N_j, ∀ k ≥ N_j, dist (x (φ k) j) (y j₀) < η := by
        intro j hj
        have hyj : y j = y j₀ := (Finset.mem_filter.mp hj).2
        have hlim_j : Tendsto (fun k ↦ x (φ k) j) atTop (𝓝 (y j₀)) := by
          simpa only [hyj, Function.comp_apply] using (tendsto_pi_nhds.mp hφ_lim) j
        exact Metric.tendsto_atTop.mp hlim_j η hη
      choose N_j hN_j using hj_lim
      let N : ℕ := (C (y j₀)).sup' hC_ne fun j ↦
        if hj : j ∈ C (y j₀) then N_j j hj else 0
      refine ⟨N, fun k hk ↦ ?_⟩
      obtain ⟨j₁, hj₁C, j₂, hj₂C, hle₁, hle₂⟩ :=
        hc_bd k j₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      have hk₁ : N_j j₁ hj₁C ≤ k := by
        have hleN : N_j j₁ hj₁C ≤ N := by
          have := Finset.le_sup' (fun j ↦ if hj : j ∈ C (y j₀) then N_j j hj else 0) hj₁C
          simpa [hj₁C] using this
        exact le_trans hleN hk
      have hk₂ : N_j j₂ hj₂C ≤ k := by
        have hleN : N_j j₂ hj₂C ≤ N := by
          have := Finset.le_sup' (fun j ↦ if hj : j ∈ C (y j₀) then N_j j hj else 0) hj₂C
          simpa [hj₂C] using this
        exact le_trans hleN hk
      have hd₁ := hN_j j₁ hj₁C k hk₁
      have hd₂ := hN_j j₂ hj₂C k hk₂
      rw [Real.dist_eq, abs_lt] at hd₁ hd₂ ⊢
      constructor <;> linarith
    have hcont_slice : ContinuousOn
        (fun p : ℝ × ℝ ↦ iteratedDeriv r (fun t ↦ Ψ t p.2) p.1) (U ×ˢ Ioo (-δ₀) δ₀) :=
      continuousOn_iteratedDeriv_slice hU isOpen_Ioo hΨ (by exact_mod_cast (by omega : r ≤ K + 1))
    have hpt_in : (y j₀, (0 : ℝ)) ∈ U ×ˢ Ioo (-δ₀) δ₀ :=
      ⟨habU (hy_mem j₀), neg_lt_zero.mpr hδ₀, hδ₀⟩
    have hcont_at : ContinuousAt
        (fun p : ℝ × ℝ ↦ iteratedDeriv r (fun t ↦ Ψ t p.2) p.1) (y j₀, (0 : ℝ)) :=
      hcont_slice.continuousAt ((hU.prod isOpen_Ioo).mem_nhds hpt_in)
    have hlim_deriv : Tendsto (fun k ↦ iteratedDeriv r (fun t ↦ Ψ t (ε (φ k))) (c k))
        atTop (𝓝 (iteratedDeriv r (fun t ↦ Ψ t 0) (y j₀))) :=
      hcont_at.tendsto.comp (hc_lim.prodMk_nhds hε_lim)
    have hzero_lim : Tendsto (fun k ↦ iteratedDeriv r (fun t ↦ Ψ t (ε (φ k))) (c k))
        atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.congr fun k ↦ (hc_deriv k).symm
    exact tendsto_nhds_unique hlim_deriv hzero_lim
  have hsum_card : ∑ z ∈ S, (C z).card = K + 1 := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := y) (s := Finset.univ) (t := S)
      (fun j _ ↦ Finset.mem_image_of_mem y (Finset.mem_univ j))
    simpa only [Finset.card_fin, C] using hpart.symm
  have hle_K : ∑ z ∈ S, (C z).card ≤ K := by
    refine hbound S hS_sub (fun z ↦ (C z).card) fun z hz ↦ ?_
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    refine ⟨Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩, ?_,
      hC_van (y j) hz⟩
    simpa only [Fintype.card_fin] using Finset.card_le_univ (C (y j))
  omega

end Papers.arxiv_2503_09014

end
