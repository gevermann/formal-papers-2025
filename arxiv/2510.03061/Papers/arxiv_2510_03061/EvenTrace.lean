module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Jeff Xu, "Smooth
   Trade-off for Tensor PCA via Sharp Bounds for Kikuchi Matrices", arXiv:2510.03061,
   https://arxiv.org/abs/2510.03061. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03061.Defs
public import Papers.arxiv_2510_03061.Spectral
public import Papers.arxiv_2510_03061.EvenWalks

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Trace.Pow
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Sharp Spectral Norm Bound for Even-`r` Kikuchi Matrices

This module proves the main sharp spectral norm bound for even-`r` Kikuchi matrices
(`Theorem 1.3` / `thm:main-thm-even`, `main.tex:361-366`, proved in
`assignmentscheme.tex:1-563`) and its exponential-tail strengthening (`Remark`,
`main.tex:375-377`).

## Main results

* `sharpEvenWeight_sum_le`: step-bound lemma for even-`r` (`Lemma 3.15`,
  `assignmentscheme.tex:516-563`).
* `even_sharp_trace_moment_bound`: explicit-constant sharp trace-moment bound
  `E[Tr(M_ℓ(G)^{2q})] ≤ choose n ℓ · ((2^{r/2} + r/2 + 2) · (√(n · ℓ))^{r/2} · √ℓ)^{2q}`
  for `2 * q * r ≤ √n` (covering both standard Gaussian and Rademacher tensors).
* `thm_main_even_exp_tail`: exponential tail bound
  `P[‖M_ℓ(G)‖_{sp} > C_r · (√(n · ℓ))^{r/2} · √ℓ] ≤ exp(-n^{1/8})` (`Remark`,
  `main.tex:375-377`).
* `thm_main_even`: **Theorem 1.3** (`thm:main-thm-even`, `main.tex:361-366`), proving that for
  every even `r > 2` there exist `δ > 0` and `C_r > 0` such that for all `ℓ ≤ n^δ`,
  `‖M_ℓ(G)‖_{sp} ≤ C_r · (√(n · ℓ))^{r/2} · √ℓ` with probability `1 - o_n(1)`.
-/

public section

namespace Papers.arxiv_2510_03061

open MeasureTheory ProbabilityTheory
open scoped symmDiff

section SharpEvenTraceBound

/-- Step-code type for the sharp vertex-based factor assignment scheme for even `r = 2 * h`
(`assignmentscheme.tex:138-563`). -/
inductive SharpEvenCode (n h ℓ q : ℕ)
  | first (u : Fin (ℓ.choose h)) (c : Fin h → Fin n ⊕ Fin (2 * q * h))
  | middle (k : Fin (2 * q))
  | lastIdeal (b : Fin h) (j : Fin ℓ)
  | lastNonideal (k : Fin (2 * q))
  deriving DecidableEq

/-- Canonical `Fintype` instance on `SharpEvenCode`. -/
instance instFintypeSharpEvenCode (n h ℓ q : ℕ) :
    Fintype (SharpEvenCode n h ℓ q) :=
  Fintype.ofEquiv
    ((Fin (ℓ.choose h) × (Fin h → Fin n ⊕ Fin (2 * q * h))) ⊕
      Fin (2 * q) ⊕ (Fin h × Fin ℓ) ⊕ Fin (2 * q))
    { toFun := fun s ↦ match s with
        | .inl ⟨u, c⟩ => .first u c
        | .inr (.inl k) => .middle k
        | .inr (.inr (.inl ⟨b, j⟩)) => .lastIdeal b j
        | .inr (.inr (.inr k)) => .lastNonideal k
      invFun := fun d ↦ match d with
        | .first u c => .inl (u, c)
        | .middle k => .inr (.inl k)
        | .lastIdeal b j => .inr (.inr (.inl (b, j)))
        | .lastNonideal k => .inr (.inr (.inr k))
      left_inv := fun s ↦ by rcases s with ⟨_, _⟩ | _ | ⟨_, _⟩ | _ <;> rfl
      right_inv := fun d ↦ by rcases d with _ | _ | _ | _ <;> rfl }

/-- Helper: count of `Sum.inl` (`new` vertex) entries in `c : Fin h → Fin n ⊕ Fin m`. -/
private def countNew {n m h : ℕ} (c : Fin h → Fin n ⊕ Fin m) : ℕ :=
  (Finset.univ.filter fun i : Fin h ↦ (c i).isLeft).card

/-- Local weight function `ψ` for the sharp even-`r` factor assignment scheme. -/
noncomputable def sharpEvenWeight {n h ℓ q : ℕ} : SharpEvenCode n h ℓ q → ℝ
  | .first _ c =>
      Real.sqrt (ℓ : ℝ) * ((Real.sqrt (ℓ : ℝ))⁻¹) ^ h *
        ((Real.sqrt (n : ℝ))⁻¹) ^ (countNew c)
  | .middle _ => (4 * q : ℝ)
  | .lastIdeal b _ =>
      (Real.sqrt (ℓ : ℝ))⁻¹ * (Real.sqrt (ℓ : ℝ)) ^ h * (Real.sqrt (n : ℝ)) ^ (b.val + 1)
  | .lastNonideal _ => (Real.sqrt (ℓ : ℝ)) ^ h

/-- **Step Bound for Even-`r`** (`Lemma 3.15`, `assignmentscheme.tex:516-563`):
for `h = r / 2 ≥ 2`, `ℓ ≥ 1`, `n ≥ 1`, and `2 * q * r ≤ √n`, the total local weight across all
step codes is bounded by `(2 ^ h + h + 2) · (√(n · ℓ))^h · √ℓ`. -/
theorem sharpEvenWeight_sum_le {n h ℓ q : ℕ} (hh : 2 ≤ h) (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n)
    (hq : 1 ≤ q) (hqr : 2 * q * (2 * h) ≤ Real.sqrt (n : ℝ)) :
    ∑ d : SharpEvenCode n h ℓ q, sharpEvenWeight d ≤
      ((2 ^ h + h + 2 : ℕ) : ℝ) * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h *
        Real.sqrt (ℓ : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsℓ_pos : 0 < Real.sqrt (ℓ : ℝ) := Real.sqrt_pos.mpr hℓ_pos
  have hsn_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simpa using Real.sqrt_le_sqrt h1
  have hsℓ_ge1 : (1 : ℝ) ≤ Real.sqrt (ℓ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    simpa using Real.sqrt_le_sqrt h1
  have hsplit : ∑ d : SharpEvenCode n h ℓ q, sharpEvenWeight d =
      (∑ u : Fin (ℓ.choose h), ∑ c : Fin h → Fin n ⊕ Fin (2 * q * h),
        sharpEvenWeight (n := n) (h := h) (ℓ := ℓ) (q := q) (.first u c)) +
      (∑ k : Fin (2 * q), sharpEvenWeight (n := n) (h := h) (ℓ := ℓ) (q := q) (.middle k)) +
      (∑ b : Fin h, ∑ j : Fin ℓ,
        sharpEvenWeight (n := n) (h := h) (ℓ := ℓ) (q := q) (.lastIdeal b j)) +
      (∑ k : Fin (2 * q),
        sharpEvenWeight (n := n) (h := h) (ℓ := ℓ) (q := q) (.lastNonideal k)) := by
    let e : (Fin (ℓ.choose h) × (Fin h → Fin n ⊕ Fin (2 * q * h))) ⊕
        Fin (2 * q) ⊕ (Fin h × Fin ℓ) ⊕ Fin (2 * q) ≃ SharpEvenCode n h ℓ q :=
      { toFun := fun s ↦ match s with
          | .inl ⟨u, c⟩ => .first u c
          | .inr (.inl k) => .middle k
          | .inr (.inr (.inl ⟨b, j⟩)) => .lastIdeal b j
          | .inr (.inr (.inr k)) => .lastNonideal k
        invFun := fun d ↦ match d with
          | .first u c => .inl (u, c)
          | .middle k => .inr (.inl k)
          | .lastIdeal b j => .inr (.inr (.inl (b, j)))
          | .lastNonideal k => .inr (.inr (.inr k))
        left_inv := fun s ↦ by rcases s with ⟨_, _⟩ | _ | ⟨_, _⟩ | _ <;> rfl
        right_inv := fun d ↦ by rcases d with _ | _ | _ | _ <;> rfl }
    rw [← Fintype.sum_equiv e _ sharpEvenWeight (fun _ ↦ rfl)]
    simp only [e, Equiv.coe_fn_mk]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_prod_type]
    ring
  rw [hsplit]
  have hF_sum : (∑ u : Fin (ℓ.choose h), ∑ c : Fin h → Fin n ⊕ Fin (2 * q * h),
      sharpEvenWeight (n := n) (h := h) (ℓ := ℓ) (q := q) (.first u c)) ≤
      ((2 ^ h : ℕ) : ℝ) * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ) := by
    have hsum_c : (∑ c : Fin h → Fin n ⊕ Fin (2 * q * h),
        ((Real.sqrt (n : ℝ))⁻¹) ^ (countNew c)) =
        (Real.sqrt (n : ℝ) + (2 * q * h : ℕ)) ^ h := by
      have hprod : ∀ c : Fin h → Fin n ⊕ Fin (2 * q * h),
          ((Real.sqrt (n : ℝ))⁻¹) ^ (countNew c) =
            ∏ i : Fin h, if (c i).isLeft then (Real.sqrt (n : ℝ))⁻¹ else 1 := by
        intro c
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, countNew]
      simp_rw [hprod]
      rw [← Fintype.prod_sum (fun (_ : Fin h) (y : Fin n ⊕ Fin (2 * q * h)) ↦
        if y.isLeft then (Real.sqrt (n : ℝ))⁻¹ else 1),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [Fintype.sum_sum_type]
      simp only [Sum.isLeft_inl, Sum.isLeft_inr, ↓reduceIte, Bool.false_eq_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hn_eq : (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ = Real.sqrt (n : ℝ) := by
        field_simp [hsn_pos.ne']
        exact (Real.sq_sqrt hn_pos.le).symm
      rw [hn_eq]
    have h1 : (∑ u : Fin (ℓ.choose h), ∑ c : Fin h → Fin n ⊕ Fin (2 * q * h),
        sharpEvenWeight (n := n) (h := h) (ℓ := ℓ) (q := q) (.first u c)) =
        (ℓ.choose h : ℝ) * Real.sqrt (ℓ : ℝ) * ((Real.sqrt (ℓ : ℝ))⁻¹) ^ h *
          (Real.sqrt (n : ℝ) + (2 * q * h : ℕ)) ^ h := by
      simp only [sharpEvenWeight, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hsum_c]
      ring
    rw [h1]
    have hch : (ℓ.choose h : ℝ) ≤ (ℓ : ℝ) ^ h := by
      exact_mod_cast Nat.choose_le_pow ℓ h
    have hℓ_sq : (ℓ : ℝ) ^ h * ((Real.sqrt (ℓ : ℝ))⁻¹) ^ h = (Real.sqrt (ℓ : ℝ)) ^ h := by
      rw [← mul_pow]
      congr 1
      field_simp [hsℓ_pos.ne']
      exact (Real.sq_sqrt hℓ_pos.le).symm
    have h2qh : ((2 * q * h : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have : ((2 * q * h : ℕ) : ℝ) ≤ 2 * q * (2 * h) := by
        push_cast; nlinarith
      linarith
    have hsum_n : (Real.sqrt (n : ℝ) + ((2 * q * h : ℕ) : ℝ)) ^ h ≤
        (2 * Real.sqrt (n : ℝ)) ^ h :=
      pow_le_pow_left₀ (by positivity) (by linarith) h
    calc (ℓ.choose h : ℝ) * Real.sqrt (ℓ : ℝ) * ((Real.sqrt (ℓ : ℝ))⁻¹) ^ h *
          (Real.sqrt (n : ℝ) + ((2 * q * h : ℕ) : ℝ)) ^ h
        ≤ (ℓ : ℝ) ^ h * Real.sqrt (ℓ : ℝ) * ((Real.sqrt (ℓ : ℝ))⁻¹) ^ h *
          (2 * Real.sqrt (n : ℝ)) ^ h := by gcongr
      _ = ((2 ^ h : ℕ) : ℝ) * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ) := by
          rw [mul_pow, Real.sqrt_mul hn_pos.le, mul_pow]
          have : (ℓ : ℝ) ^ h * Real.sqrt (ℓ : ℝ) * ((Real.sqrt (ℓ : ℝ))⁻¹) ^ h =
              (Real.sqrt (ℓ : ℝ)) ^ h * Real.sqrt (ℓ : ℝ) := by
            rw [mul_right_comm, hℓ_sq]
          rw [this]; push_cast; ring
  have hH_sum : (∑ k : Fin (2 * q),
      sharpEvenWeight (n := n) (h := h) (ℓ := ℓ) (q := q) (.middle k)) ≤
      (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ) := by
    simp only [sharpEvenWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h8 : ((2 * q : ℕ) : ℝ) * (4 * (q : ℝ)) ≤ (2 * (q : ℝ) * (2 * (h : ℝ))) ^ 2 := by
      have hh2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      have h4 : (8 : ℝ) ≤ 16 * (h : ℝ) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right h4 (sq_nonneg (q : ℝ))
      push_cast; linarith
    have hsq_n : (2 * (q : ℝ) * (2 * (h : ℝ))) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hqr
    have hpow_n : (Real.sqrt (n : ℝ)) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ h :=
      pow_le_pow_right₀ hsn_ge1 hh
    have hpow_nl : (Real.sqrt (n : ℝ)) ^ h ≤ (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h := by
      rw [Real.sqrt_mul hn_pos.le, mul_pow]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hsℓ_ge1)
    have hmul1 : (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h ≤
        (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ) :=
      le_mul_of_one_le_right (by positivity) hsℓ_ge1
    linarith
  have hLI_sum : (∑ b : Fin h, ∑ j : Fin ℓ,
      sharpEvenWeight (n := n) (h := h) (ℓ := ℓ) (q := q) (.lastIdeal b j)) ≤
      (h : ℝ) * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ) := by
    simp only [sharpEvenWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hℓ_cancel : (ℓ : ℝ) * ((Real.sqrt (ℓ : ℝ))⁻¹ * (Real.sqrt (ℓ : ℝ)) ^ h) =
        Real.sqrt (ℓ : ℝ) * (Real.sqrt (ℓ : ℝ)) ^ h := by
      field_simp [hsℓ_pos.ne']
      rw [Real.sq_sqrt hℓ_pos.le]
    have hsum_b : (∑ b : Fin h, (Real.sqrt (n : ℝ)) ^ (b.val + 1)) ≤
        (h : ℝ) * (Real.sqrt (n : ℝ)) ^ h := by
      calc ∑ b : Fin h, (Real.sqrt (n : ℝ)) ^ (b.val + 1)
          ≤ ∑ _b : Fin h, (Real.sqrt (n : ℝ)) ^ h := by
            refine Finset.sum_le_sum fun b _ ↦ pow_le_pow_right₀ hsn_ge1 b.isLt
        _ = (h : ℝ) * (Real.sqrt (n : ℝ)) ^ h := by simp
    have hrew : (∑ b : Fin h, (ℓ : ℝ) *
        ((Real.sqrt (ℓ : ℝ))⁻¹ * (Real.sqrt (ℓ : ℝ)) ^ h * (Real.sqrt (n : ℝ)) ^ (b.val + 1))) =
        Real.sqrt (ℓ : ℝ) * (Real.sqrt (ℓ : ℝ)) ^ h *
          ∑ b : Fin h, (Real.sqrt (n : ℝ)) ^ (b.val + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← mul_assoc, hℓ_cancel]
    rw [hrew]
    calc Real.sqrt (ℓ : ℝ) * (Real.sqrt (ℓ : ℝ)) ^ h *
          ∑ b : Fin h, (Real.sqrt (n : ℝ)) ^ (b.val + 1)
        ≤ Real.sqrt (ℓ : ℝ) * (Real.sqrt (ℓ : ℝ)) ^ h * ((h : ℝ) * (Real.sqrt (n : ℝ)) ^ h) :=
          mul_le_mul_of_nonneg_left hsum_b (by positivity)
      _ = (h : ℝ) * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ) := by
          rw [Real.sqrt_mul hn_pos.le, mul_pow]; ring
  have hLN_sum : (∑ k : Fin (2 * q),
      sharpEvenWeight (n := n) (h := h) (ℓ := ℓ) (q := q) (.lastNonideal k)) ≤
      (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ) := by
    simp only [sharpEvenWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2q : ((2 * q : ℕ) : ℝ) ≤ (Real.sqrt (n : ℝ)) ^ h := by
      have h1 : ((2 * q : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
        have : ((2 * q : ℕ) : ℝ) ≤ 2 * q * (2 * h) := by
          have hh2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
          push_cast; nlinarith
        linarith
      exact h1.trans (by
        calc Real.sqrt (n : ℝ) = (Real.sqrt (n : ℝ)) ^ 1 := (pow_one _).symm
          _ ≤ (Real.sqrt (n : ℝ)) ^ h := pow_le_pow_right₀ hsn_ge1 (by omega))
    calc ((2 * q : ℕ) : ℝ) * (Real.sqrt (ℓ : ℝ)) ^ h
        ≤ (Real.sqrt (n : ℝ)) ^ h * (Real.sqrt (ℓ : ℝ)) ^ h :=
          mul_le_mul_of_nonneg_right h2q (by positivity)
      _ = (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h := by rw [Real.sqrt_mul hn_pos.le, mul_pow]
      _ ≤ (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ) :=
          le_mul_of_one_le_right (by positivity) hsℓ_ge1
  push_cast at hF_sum ⊢
  linarith

private def SharpEvenCode.statusTag {n h ℓ q : ℕ} : SharpEvenCode n h ℓ q → EdgeAppearance
  | .first _ _ => .first
  | .middle _ => .middle
  | .lastIdeal _ _ => .last
  | .lastNonideal _ => .last

private noncomputable def evenOutEquiv {n ℓ h : ℕ} (I : SubsetIdx n ℓ) :
    {A : Finset (Fin n) // A ∈ I.1.powersetCard h} ≃ Fin (ℓ.choose h) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.card_powersetCard, I.2])

private noncomputable def evenDepartedList {n r ℓ q : ℕ} (P : EvenTraceWalk n r ℓ q)
    (t : Fin (2 * q)) : List (Fin n) :=
  ((List.finRange (2 * q)).filter (· < t)).flatMap fun t' ↦
    ((P.boundary t').1 \ (P.boundary (finRotate (2 * q) t')).1).sort (· ≤ ·)

private noncomputable def evenOpenEdgesList {n r ℓ q : ℕ} (P : EvenTraceWalk n r ℓ q)
    (t : Fin (2 * q)) : List (SubsetIdx n r) := by
  classical
  exact (List.finRange (2 * q)).filterMap fun t' ↦
    if t' < t ∧ evenStepStatus P t' = .first ∧
        ∀ s < t, P.edge s = P.edge t' → evenStepStatus P s ≠ .last
    then some (P.edge t') else none

private theorem evenDepartedList_length_le {n r ℓ q : ℕ} (hr : Even r)
    (P : EvenTraceWalk n r ℓ q) (t : Fin (2 * q)) :
    (evenDepartedList P t).length ≤ 2 * q * (r / 2) := by
  have hr2 : 2 * (r / 2) = r := by rcases hr with ⟨k, rfl⟩; omega
  simp only [evenDepartedList, List.length_flatMap]
  have hle : ∀ t' ∈ (List.finRange (2 * q)).filter (· < t),
      (((P.boundary t').1 \ (P.boundary (finRotate (2 * q) t')).1).sort (· ≤ ·)).length ≤
        r / 2 := by
    intro t' _
    rw [Finset.length_sort]
    have := card_symmDiff_eq_two_mul_card_sdiff
      ((P.boundary t').2.trans (P.boundary (finRotate (2 * q) t')).2.symm)
    have hc := P.step_card t'
    omega
  have hsum_le : ∀ (l : List (Fin (2 * q))),
      (∀ t' ∈ l,
        (((P.boundary t').1 \ (P.boundary (finRotate (2 * q) t')).1).sort (· ≤ ·)).length ≤
          r / 2) →
      (l.map fun t' ↦
        (((P.boundary t').1 \ (P.boundary (finRotate (2 * q) t')).1).sort (· ≤ ·)).length).sum
        ≤ l.length * (r / 2) := by
    intro l; induction l with
    | nil => simp
    | cons a tl ih =>
      intro hl
      have ha := hl a (by simp)
      have htl := ih (fun t' ht' ↦ hl t' (by simp [ht']))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  calc (((List.finRange (2 * q)).filter (· < t)).map fun t' ↦
          (((P.boundary t').1 \ (P.boundary (finRotate (2 * q) t')).1).sort (· ≤ ·)).length).sum
      ≤ ((List.finRange (2 * q)).filter (· < t)).length * (r / 2) := hsum_le _ hle
    _ ≤ (List.finRange (2 * q)).length * (r / 2) :=
        Nat.mul_le_mul_right (r / 2) (List.length_filter_le _ _)
    _ = 2 * q * (r / 2) := by simp [List.length_finRange]

private theorem mem_evenDepartedList_of_not_first {n r ℓ q : ℕ} (hq : 1 ≤ q)
    (P : EvenTraceWalk n r ℓ q) (t : Fin (2 * q)) (v : Fin n)
    (hv : v ∈ (P.boundary (finRotate (2 * q) t)).1 \ (P.boundary t).1)
    (hnotF : ¬ isFirstVertexEven P t v) : v ∈ evenDepartedList P t := by
  classical
  have hv_not_St : v ∉ (P.boundary t).1 := (Finset.mem_sdiff.mp hv).2
  have hex : ∃ t₁ : Fin (2 * q), t₁ < t ∧ v ∈ (P.boundary t₁).1 := by
    by_cases hv0 : v ∈ (P.boundary ⟨0, by omega⟩).1
    · have ht0 : (⟨0, by omega⟩ : Fin (2 * q)) < t := by
        rcases Nat.eq_zero_or_pos t.val with h0 | hpos
        · exfalso; exact hv_not_St ((Fin.ext h0 : t = ⟨0, by omega⟩) ▸ hv0)
        · exact hpos
      exact ⟨⟨0, by omega⟩, ht0, hv0⟩
    · have hprev : ∃ t' < t,
          v ∈ (P.boundary t').1 ∪ (P.boundary (finRotate (2 * q) t')).1 := by
        by_contra hall; push Not at hall
        exact hnotF ⟨hv0, hv, hall⟩
      rcases hprev with ⟨t', ht'lt, ht'mem⟩
      rcases Finset.mem_union.mp ht'mem with h1 | h2
      · exact ⟨t', ht'lt, h1⟩
      · have hlt_next : t'.val + 1 < 2 * q := by
          have := t.isLt; change t'.val < t.val at ht'lt; omega
        have hrot : finRotate (2 * q) t' = ⟨t'.val + 1, hlt_next⟩ := by
          apply Fin.ext; rw [finRotate_val_of_lt hlt_next]
        rw [hrot] at h2
        by_cases heq : t'.val + 1 = t.val
        · exfalso
          exact hv_not_St ((Fin.ext heq : (⟨t'.val + 1, hlt_next⟩ : Fin (2 * q)) = t) ▸ h2)
        · exact ⟨⟨t'.val + 1, hlt_next⟩, show t'.val + 1 < t.val by
            change t'.val < t.val at ht'lt; omega, h2⟩
  let S := Finset.univ.filter fun t₁ : Fin (2 * q) ↦ t₁ < t ∧ v ∈ (P.boundary t₁).1
  have hSne : S.Nonempty := by
    rcases hex with ⟨t₁, h1, h2⟩
    exact ⟨t₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
  let tMax := S.max' hSne
  have htMax := Finset.mem_filter.mp (Finset.max'_mem S hSne)
  have htMax_lt : tMax.val < t.val := htMax.2.1
  have hv_not_next : v ∉ (P.boundary (finRotate (2 * q) tMax)).1 := by
    have hlt_next : tMax.val + 1 < 2 * q := by have := t.isLt; omega
    have hrot : finRotate (2 * q) tMax = ⟨tMax.val + 1, hlt_next⟩ := by
      apply Fin.ext; rw [finRotate_val_of_lt hlt_next]
    rw [hrot]
    intro hmem
    by_cases heq : tMax.val + 1 = t.val
    · exact hv_not_St ((Fin.ext heq : (⟨tMax.val + 1, hlt_next⟩ : Fin (2 * q)) = t) ▸ hmem)
    · have hlt' : (⟨tMax.val + 1, hlt_next⟩ : Fin (2 * q)) < t := by
        change tMax.val + 1 < t.val; omega
      have hmemS : (⟨tMax.val + 1, hlt_next⟩ : Fin (2 * q)) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', hmem⟩
      exact not_lt_of_ge (Finset.le_max' S _ hmemS) (show tMax.val < tMax.val + 1 by omega)
  simp only [evenDepartedList, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
    Finset.mem_sort, Finset.mem_sdiff]
  exact ⟨tMax, decide_eq_true htMax.2.1, htMax.2.2, hv_not_next⟩

private theorem evenOpenEdgesList_length_le {n r ℓ q : ℕ}
    (P : EvenTraceWalk n r ℓ q) (t : Fin (2 * q)) :
    (evenOpenEdgesList P t).length ≤ 2 * q := by
  refine (List.length_filterMap_le _ _).trans_eq ?_
  simp [List.length_finRange]

private theorem mem_evenOpenEdgesList_of_ne_first {n r ℓ q : ℕ}
    (P : EvenTraceWalk n r ℓ q) (t : Fin (2 * q)) (hne : evenStepStatus P t ≠ .first) :
    P.edge t ∈ evenOpenEdgesList P t := by
  classical
  have hnotF : ¬ ∀ t' < t, P.edge t' ≠ P.edge t := by
    intro hall; exact hne ((evenStepStatus_eq_first_iff P t).mpr hall)
  push Not at hnotF
  let F := Finset.univ.filter fun t' : Fin (2 * q) ↦ P.edge t' = P.edge t
  have hFne : F.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let tMin := F.min' hFne
  have htMin_eq : P.edge tMin = P.edge t :=
    (Finset.mem_filter.mp (Finset.min'_mem F hFne)).2
  have htMin_lt : tMin < t := by
    rcases hnotF with ⟨t', ht'lt, ht'eq⟩
    exact lt_of_le_of_lt
      (Finset.min'_le F t' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'eq⟩)) ht'lt
  have htMin_first : evenStepStatus P tMin = .first := by
    rw [evenStepStatus_eq_first_iff]
    intro s hs he'
    exact not_lt_of_ge (Finset.min'_le F s
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.trans htMin_eq⟩)) hs
  have hnot_last : ∀ s < t, P.edge s = P.edge tMin → evenStepStatus P s ≠ .last := by
    intro s hs he' hlast
    exact ((evenStepStatus_eq_last_iff P s).mp hlast).2 t hs (he'.trans htMin_eq).symm
  simp only [evenOpenEdgesList, List.mem_filterMap, List.mem_finRange, true_and]
  refine ⟨tMin, ?_⟩
  rw [ite_eq_left ⟨htMin_lt, htMin_first, hnot_last⟩]
  exact congrArg some htMin_eq

private theorem even_step_out_card {n r ℓ q : ℕ} (hr : Even r) (P : EvenTraceWalk n r ℓ q)
    (t : Fin (2 * q)) : ((P.boundary t).1 \ (P.boundary (finRotate (2 * q) t)).1).card = r / 2 := by
  have hr2 : 2 * (r / 2) = r := by rcases hr with ⟨k, rfl⟩; omega
  have := card_symmDiff_eq_two_mul_card_sdiff
    ((P.boundary t).2.trans (P.boundary (finRotate (2 * q) t)).2.symm)
  have hc := P.step_card t; omega

private theorem even_step_in_card {n r ℓ q : ℕ} (hr : Even r) (P : EvenTraceWalk n r ℓ q)
    (t : Fin (2 * q)) : ((P.boundary (finRotate (2 * q) t)).1 \ (P.boundary t).1).card = r / 2 := by
  have hr2 : 2 * (r / 2) = r := by rcases hr with ⟨k, rfl⟩; omega
  have := card_symmDiff_eq_two_mul_card_sdiff
    ((P.boundary (finRotate (2 * q) t)).2.trans (P.boundary t).2.symm)
  rw [symmDiff_comm] at this
  have hc := P.step_card t; omega

private noncomputable def encodeEvenSharp {n r ℓ q : ℕ} (hr : Even r) (hr4 : 4 ≤ r) (hq : 1 ≤ q)
    (P : EvenTraceWalk n r ℓ q) : SubsetIdx n ℓ × (Fin (2 * q) → SharpEvenCode n (r / 2) ℓ q) := by
  classical
  exact (P.boundary ⟨0, by omega⟩, fun t ↦
    match evenStepStatus P t with
    | .first =>
        let Uout := (P.boundary t).1 \ (P.boundary (finRotate (2 * q) t)).1
        let u := evenOutEquiv (h := r / 2) (P.boundary t)
          ⟨Uout, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, even_step_out_card hr P t⟩⟩
        let Vin := (P.boundary (finRotate (2 * q) t)).1 \ (P.boundary t).1
        let Vsort := Vin.sort (· ≤ ·)
        let c : Fin (r / 2) → Fin n ⊕ Fin (2 * q * (r / 2)) := fun i ↦
          let v := Vsort.get ⟨i.val, by
            rw [Finset.length_sort, even_step_in_card hr P t]; exact i.isLt⟩
          if isFirstVertexEven P t v then .inl v
          else
            let idx := (evenDepartedList P t).idxOf v
            if hlt : idx < 2 * q * (r / 2) then .inr ⟨idx, hlt⟩
            else .inr ⟨0, Nat.mul_pos (by omega) (by omega)⟩
        .first u c
    | .middle =>
        let idx := (evenOpenEdgesList P t).idxOf (P.edge t)
        if hlt : idx < 2 * q then .middle ⟨idx, hlt⟩ else .middle ⟨0, by omega⟩
    | .last =>
        let lastSet := Finset.univ.filter fun v : Fin n ↦ isLastVertexEven P t v
        if hne : lastSet.Nonempty then
          let v0 := lastSet.min' hne
          let Ssort := (P.boundary t).1.sort (· ≤ ·)
          let jIdx := Ssort.idxOf v0
          .lastIdeal ⟨lastSet.card - 1, by
              have hb_pos : 0 < lastSet.card := Finset.card_pos.mpr hne
              have hb_le : lastSet.card ≤ r / 2 :=
                (Finset.card_le_card fun v hv ↦ (Finset.mem_filter.mp hv).2.2.1).trans_eq
                  (even_step_out_card hr P t)
              omega⟩
            ⟨jIdx, by
              have hv0_in_S : v0 ∈ (P.boundary t).1 :=
                (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.min'_mem lastSet hne)).2.2.1).1
              have hSlen : Ssort.length = ℓ := by rw [Finset.length_sort, (P.boundary t).2]
              exact hSlen ▸ List.idxOf_lt_length_of_mem ((Finset.mem_sort _).mpr hv0_in_S)⟩
        else
          let idx := (evenOpenEdgesList P t).idxOf (P.edge t)
          if hlt : idx < 2 * q then .lastNonideal ⟨idx, hlt⟩ else .lastNonideal ⟨0, by omega⟩)

private theorem encodeEvenSharp_statusTag {n r ℓ q : ℕ} (hr : Even r) (hr4 : 4 ≤ r) (hq : 1 ≤ q)
    (P : EvenTraceWalk n r ℓ q) (t : Fin (2 * q)) :
    ((encodeEvenSharp hr hr4 hq P).2 t).statusTag = evenStepStatus P t := by
  classical
  dsimp only [encodeEvenSharp]
  cases evenStepStatus P t <;> simp only [SharpEvenCode.statusTag]
  · split_ifs <;> rfl
  · split_ifs <;> rfl

private theorem encodeEvenSharp_injective {n r ℓ q : ℕ} (hr : Even r) (hr4 : 4 ≤ r) (hq : 1 ≤ q) :
    Function.Injective (encodeEvenSharp (n := n) (ℓ := ℓ) hr hr4 hq) := by
  classical
  let h := r / 2
  have hh : 2 ≤ h := by omega
  have hr2 : 2 * h = r := by rcases hr with ⟨k, rfl⟩; omega
  intro P₁ P₂ henc
  have hS0 : P₁.boundary ⟨0, by omega⟩ = P₂.boundary ⟨0, by omega⟩ :=
    congrArg Prod.fst henc
  have hcode : ∀ t, (encodeEvenSharp hr hr4 hq P₁).2 t = (encodeEvenSharp hr hr4 hq P₂).2 t :=
    fun t ↦ congrFun (congrArg Prod.snd henc) t
  have hind : ∀ k : ℕ, k ≤ 2 * q →
      (∀ t : Fin (2 * q), t.val < k →
        P₁.boundary t = P₂.boundary t ∧
        P₁.boundary (finRotate (2 * q) t) = P₂.boundary (finRotate (2 * q) t) ∧
        P₁.edge t = P₂.edge t ∧
        evenStepStatus P₁ t = evenStepStatus P₂ t) ∧
      (∀ hlt : k < 2 * q, P₁.boundary ⟨k, hlt⟩ = P₂.boundary ⟨k, hlt⟩) := by
    intro k hk
    induction k with
    | zero => exact ⟨fun t ht ↦ (Nat.not_lt_zero _ ht).elim, fun _ ↦ hS0⟩
    | succ m ih =>
      obtain ⟨ih_prev, ih_cur⟩ := ih (by omega)
      have hltm : m < 2 * q := by omega
      let tm : Fin (2 * q) := ⟨m, hltm⟩
      have hSm : P₁.boundary tm = P₂.boundary tm := ih_cur hltm
      have hdep_eq : evenDepartedList P₁ tm = evenDepartedList P₂ tm := by
        simp only [evenDepartedList]
        refine List.flatMap_congr fun t' ht' ↦ ?_
        have hlt' : t' < tm := of_decide_eq_true (List.mem_filter.mp ht').2
        have hp := ih_prev t' hlt'
        rw [hp.1, hp.2.1]
      have hopen_eq : evenOpenEdgesList P₁ tm = evenOpenEdgesList P₂ tm := by
        simp only [evenOpenEdgesList]
        refine List.filterMap_congr fun t' _ ↦ ?_
        by_cases hlt : t' < tm
        · have hp := ih_prev t' hlt
          have hall_eq : (∀ s < tm, P₁.edge s = P₁.edge t' → evenStepStatus P₁ s ≠ .last) ↔
              (∀ s < tm, P₂.edge s = P₂.edge t' → evenStepStatus P₂ s ≠ .last) := by
            constructor <;> intro ha s hs hse
            · rw [← (ih_prev s hs).2.2.2]
              exact ha s hs (by rw [(ih_prev s hs).2.2.1, hp.2.2.1]; exact hse)
            · rw [(ih_prev s hs).2.2.2]
              exact ha s hs (by rw [← (ih_prev s hs).2.2.1, ← hp.2.2.1]; exact hse)
          have hcond_eq : (t' < tm ∧ evenStepStatus P₁ t' = .first ∧
              ∀ s < tm, P₁.edge s = P₁.edge t' → evenStepStatus P₁ s ≠ .last) ↔
              (t' < tm ∧ evenStepStatus P₂ t' = .first ∧
              ∀ s < tm, P₂.edge s = P₂.edge t' → evenStepStatus P₂ s ≠ .last) :=
            and_congr Iff.rfl (and_congr (by rw [hp.2.2.2]) hall_eq)
          by_cases hc : t' < tm ∧ evenStepStatus P₁ t' = .first ∧
              ∀ s < tm, P₁.edge s = P₁.edge t' → evenStepStatus P₁ s ≠ .last
          · rw [ite_eq_left hc, ite_eq_left (hcond_eq.mp hc), hp.2.2.1]
          · rw [ite_eq_right hc, ite_eq_right (mt hcond_eq.mpr hc)]
        · simp [hlt]
      have hcm := hcode tm
      have hstat : evenStepStatus P₁ tm = evenStepStatus P₂ tm := by
        have ht := congrArg SharpEvenCode.statusTag hcm
        rwa [encodeEvenSharp_statusTag, encodeEvenSharp_statusTag] at ht
      have hedge : P₁.edge tm = P₂.edge tm := by
        have hcases : evenStepStatus P₁ tm = .first ∨ evenStepStatus P₁ tm = .middle ∨
            evenStepStatus P₁ tm = .last := by cases evenStepStatus P₁ tm <;> simp
        rcases hcases with h1 | h1 | h1
        · have h2 : evenStepStatus P₂ tm = .first := hstat.symm.trans h1
          dsimp only [encodeEvenSharp] at hcm; simp only [h1, h2] at hcm
          rcases SharpEvenCode.first.inj hcm with ⟨hu, hc⟩
          have hU_inj : ∀ {I₁ I₂ : SubsetIdx n ℓ} (_hI : I₁ = I₂)
              {A₁ : {A // A ∈ I₁.1.powersetCard h}} {A₂ : {A // A ∈ I₂.1.powersetCard h}},
              evenOutEquiv I₁ A₁ = evenOutEquiv I₂ A₂ → A₁.1 = A₂.1 := by
            rintro I₁ _ rfl A₁ A₂ h; exact congrArg Subtype.val ((evenOutEquiv I₁).injective h)
          have hUeq : (P₁.boundary tm).1 \ (P₁.boundary (finRotate (2 * q) tm)).1 =
              (P₂.boundary tm).1 \ (P₂.boundary (finRotate (2 * q) tm)).1 := hU_inj hSm hu
          have hVin_eq : (P₁.boundary (finRotate (2 * q) tm)).1 \ (P₁.boundary tm).1 =
              (P₂.boundary (finRotate (2 * q) tm)).1 \ (P₂.boundary tm).1 := by
            let V1 :=
              ((P₁.boundary (finRotate (2 * q) tm)).1 \ (P₁.boundary tm).1).sort (· ≤ ·)
            let V2 :=
              ((P₂.boundary (finRotate (2 * q) tm)).1 \ (P₂.boundary tm).1).sort (· ≤ ·)
            have hV1c : ((P₁.boundary (finRotate (2 * q) tm)).1 \ (P₁.boundary tm).1).card =
                h := by
              have := card_symmDiff_eq_two_mul_card_sdiff
                ((P₁.boundary (finRotate (2 * q) tm)).2.trans (P₁.boundary tm).2.symm)
              rw [symmDiff_comm] at this; have := P₁.step_card tm; omega
            have hV2c : ((P₂.boundary (finRotate (2 * q) tm)).1 \ (P₂.boundary tm).1).card =
                h := by
              have := card_symmDiff_eq_two_mul_card_sdiff
                ((P₂.boundary (finRotate (2 * q) tm)).2.trans (P₂.boundary tm).2.symm)
              rw [symmDiff_comm] at this; have := P₂.step_card tm; omega
            have hV1len : V1.length = h := by rw [Finset.length_sort, hV1c]
            have hV2len : V2.length = h := by rw [Finset.length_sort, hV2c]
            have hget_eq : ∀ i : Fin h,
                V1.get ⟨i.val, hV1len.symm ▸ i.isLt⟩ = V2.get ⟨i.val, hV2len.symm ▸ i.isLt⟩ := by
              intro i
              have hci := congrFun hc i
              set v1 := V1.get ⟨i.val, hV1len.symm ▸ i.isLt⟩
              set v2 := V2.get ⟨i.val, hV2len.symm ▸ i.isLt⟩
              have hv1_in : v1 ∈ (P₁.boundary (finRotate (2 * q) tm)).1 \ (P₁.boundary tm).1 :=
                (Finset.mem_sort _).mp (List.get_mem _ _)
              have hv2_in : v2 ∈ (P₂.boundary (finRotate (2 * q) tm)).1 \ (P₂.boundary tm).1 :=
                (Finset.mem_sort _).mp (List.get_mem _ _)
              by_cases hf1 : isFirstVertexEven P₁ tm v1
              · by_cases hf2 : isFirstVertexEven P₂ tm v2
                · rw [ite_eq_left hf1, ite_eq_left hf2] at hci
                  exact Sum.inl.inj hci
                · rw [ite_eq_left hf1, ite_eq_right hf2] at hci
                  exfalso; split_ifs at hci
              · by_cases hf2 : isFirstVertexEven P₂ tm v2
                · rw [ite_eq_right hf1, ite_eq_left hf2] at hci
                  exfalso; split_ifs at hci
                · rw [ite_eq_right hf1, ite_eq_right hf2] at hci
                  have hm1 : v1 ∈ evenDepartedList P₁ tm :=
                    mem_evenDepartedList_of_not_first hq P₁ tm v1 hv1_in hf1
                  have hm2 : v2 ∈ evenDepartedList P₂ tm :=
                    mem_evenDepartedList_of_not_first hq P₂ tm v2 hv2_in hf2
                  have hi1 : (evenDepartedList P₁ tm).idxOf v1 < 2 * q * h :=
                    lt_of_lt_of_le (List.idxOf_lt_length_of_mem hm1)
                      (evenDepartedList_length_le hr P₁ tm)
                  have hi2 : (evenDepartedList P₂ tm).idxOf v2 < 2 * q * h :=
                    lt_of_lt_of_le (List.idxOf_lt_length_of_mem hm2)
                      (evenDepartedList_length_le hr P₂ tm)
                  rw [dite_eq_left hi1, dite_eq_left hi2] at hci
                  have hidx := congrArg Fin.val (Sum.inr.inj hci)
                  dsimp only at hidx
                  rw [hdep_eq] at hidx hm1
                  exact (List.idxOf_inj hm1).mp hidx
            have hlist_eq : V1 = V2 :=
              List.ext_get (hV1len.trans hV2len.symm) fun idx h1' _ ↦ hget_eq ⟨idx, hV1len ▸ h1'⟩
            ext x
            rw [← Finset.mem_sort (r := (· ≤ ·)), ← Finset.mem_sort (r := (· ≤ ·))]
            change x ∈ V1 ↔ x ∈ V2
            rw [hlist_eq]
          apply Subtype.ext
          change (P₁.boundary tm).1 ∆ (P₁.boundary (finRotate (2 * q) tm)).1 =
            (P₂.boundary tm).1 ∆ (P₂.boundary (finRotate (2 * q) tm)).1
          rw [symmDiff_def, symmDiff_def, hUeq, hVin_eq]
        · have h2 : evenStepStatus P₂ tm = .middle := hstat.symm.trans h1
          dsimp only [encodeEvenSharp] at hcm; simp only [h1, h2] at hcm
          have hm1 := mem_evenOpenEdgesList_of_ne_first P₁ tm (by simp [h1])
          have hm2 := mem_evenOpenEdgesList_of_ne_first P₂ tm (by simp [h2])
          have hl1 := lt_of_lt_of_le (List.idxOf_lt_length_of_mem hm1)
            (evenOpenEdgesList_length_le P₁ tm)
          have hl2 := lt_of_lt_of_le (List.idxOf_lt_length_of_mem hm2)
            (evenOpenEdgesList_length_le P₂ tm)
          rw [dite_eq_left hl1, dite_eq_left hl2] at hcm
          have hidx : (evenOpenEdgesList P₁ tm).idxOf (P₁.edge tm) =
              (evenOpenEdgesList P₂ tm).idxOf (P₂.edge tm) :=
            congrArg Fin.val (SharpEvenCode.middle.inj hcm)
          rw [hopen_eq] at hidx hm1
          exact (List.idxOf_inj hm1).mp hidx
        · have h2 : evenStepStatus P₂ tm = .last := hstat.symm.trans h1
          dsimp only [encodeEvenSharp] at hcm; simp only [h1, h2] at hcm
          by_cases hne1 : (Finset.univ.filter fun v : Fin n ↦ isLastVertexEven P₁ tm v).Nonempty
          · by_cases hne2 :
                (Finset.univ.filter fun v : Fin n ↦ isLastVertexEven P₂ tm v).Nonempty
            · rw [dite_eq_left hne1, dite_eq_left hne2] at hcm
              rcases SharpEvenCode.lastIdeal.inj hcm with ⟨_, hj⟩
              have hjval : ((P₁.boundary tm).1.sort (· ≤ ·)).idxOf
                    ((Finset.univ.filter fun v : Fin n ↦ isLastVertexEven P₁ tm v).min' hne1) =
                  ((P₂.boundary tm).1.sort (· ≤ ·)).idxOf
                    ((Finset.univ.filter fun v : Fin n ↦ isLastVertexEven P₂ tm v).min' hne2) :=
                congrArg Fin.val hj
              let S1 := (P₁.boundary tm).1.sort (· ≤ ·)
              let S2 := (P₂.boundary tm).1.sort (· ≤ ·)
              have hS12 : S1 = S2 := by simp [S1, S2, hSm]
              let v1 := (Finset.univ.filter fun v : Fin n ↦ isLastVertexEven P₁ tm v).min' hne1
              let v2 := (Finset.univ.filter fun v : Fin n ↦ isLastVertexEven P₂ tm v).min' hne2
              have hv1_last : isLastVertexEven P₁ tm v1 :=
                (Finset.mem_filter.mp (Finset.min'_mem _ hne1)).2
              have hv2_last : isLastVertexEven P₂ tm v2 :=
                (Finset.mem_filter.mp (Finset.min'_mem _ hne2)).2
              have hv1_mem : v1 ∈ S1 :=
                (Finset.mem_sort _).mpr (Finset.mem_sdiff.mp hv1_last.2.1).1
              change S1.idxOf v1 = S2.idxOf v2 at hjval
              rw [hS12] at hv1_mem hjval
              have hv_eq : v1 = v2 := (List.idxOf_inj hv1_mem).mp hjval
              have he1_mem : P₁.edge tm ∈ evenOpenEdgesList P₁ tm :=
                mem_evenOpenEdgesList_of_ne_first P₁ tm (by simp [h1])
              rw [hopen_eq] at he1_mem
              simp only [evenOpenEdgesList, List.mem_filterMap, List.mem_finRange,
                true_and] at he1_mem
              rcases he1_mem with ⟨t', ht'⟩
              split_ifs at ht' with hcond
              rcases Option.some.inj ht' with heq_edge
              have he1_prev : ∃ s < tm, P₂.edge s = P₁.edge tm := ⟨t', hcond.1, heq_edge⟩
              have he1_open : ∀ s < tm, P₂.edge s = P₁.edge tm →
                  evenStepStatus P₂ s ≠ .last :=
                fun s hs hse ↦ hcond.2.2 s hs (hse.trans heq_edge.symm)
              have hv2_in_e1 : v2 ∈ (P₁.edge tm).1 :=
                hv_eq ▸ Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hv1_last.2.1))
              exact even_ideal_last_step_unique P₂ tm hv2_last he1_prev he1_open hv2_in_e1
            · rw [dite_eq_left hne1, dite_eq_right hne2] at hcm
              split_ifs at hcm
          · by_cases hne2 :
                (Finset.univ.filter fun v : Fin n ↦ isLastVertexEven P₂ tm v).Nonempty
            · rw [dite_eq_right hne1, dite_eq_left hne2] at hcm
              split_ifs at hcm
            · rw [dite_eq_right hne1, dite_eq_right hne2] at hcm
              have hm1 := mem_evenOpenEdgesList_of_ne_first P₁ tm (by simp [h1])
              have hm2 := mem_evenOpenEdgesList_of_ne_first P₂ tm (by simp [h2])
              have hl1 := lt_of_lt_of_le (List.idxOf_lt_length_of_mem hm1)
                (evenOpenEdgesList_length_le P₁ tm)
              have hl2 := lt_of_lt_of_le (List.idxOf_lt_length_of_mem hm2)
                (evenOpenEdgesList_length_le P₂ tm)
              rw [dite_eq_left hl1, dite_eq_left hl2] at hcm
              have hidx : (evenOpenEdgesList P₁ tm).idxOf (P₁.edge tm) =
                  (evenOpenEdgesList P₂ tm).idxOf (P₂.edge tm) :=
                congrArg Fin.val (SharpEvenCode.lastNonideal.inj hcm)
              rw [hopen_eq] at hidx hm1
              exact (List.idxOf_inj hm1).mp hidx
      have hnext : P₁.boundary (finRotate (2 * q) tm) = P₂.boundary (finRotate (2 * q) tm) := by
        apply Subtype.ext
        have h1 : (P₁.boundary (finRotate (2 * q) tm)).1 =
            (P₁.boundary tm).1 ∆ (P₁.edge tm).1 := by
          change (P₁.boundary (finRotate (2 * q) tm)).1 =
            (P₁.boundary tm).1 ∆ ((P₁.boundary tm).1 ∆ (P₁.boundary (finRotate (2 * q) tm)).1)
          rw [symmDiff_symmDiff_cancel_left]
        have h2 : (P₂.boundary (finRotate (2 * q) tm)).1 =
            (P₂.boundary tm).1 ∆ (P₂.edge tm).1 := by
          change (P₂.boundary (finRotate (2 * q) tm)).1 =
            (P₂.boundary tm).1 ∆ ((P₂.boundary tm).1 ∆ (P₂.boundary (finRotate (2 * q) tm)).1)
          rw [symmDiff_symmDiff_cancel_left]
        rw [h1, h2, hSm, hedge]
      refine ⟨fun t ht ↦ ?_, fun hlt ↦ ?_⟩
      · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt' | heq'
        · exact ih_prev t hlt'
        · have hteq : t = tm := Fin.ext heq'
          rw [hteq]; exact ⟨hSm, hnext, hedge, hstat⟩
      · have hrot : finRotate (2 * q) tm = ⟨m + 1, hlt⟩ := by
          apply Fin.ext; rw [finRotate_val_of_lt (by change m + 1 < 2 * q; omega)]
        rw [← hrot]; exact hnext
  apply EvenTraceWalk.ext
  funext t
  exact ((hind (2 * q) le_rfl).1 t t.isLt).1

private theorem encodeEvenSharp_dom {n r ℓ q : ℕ} (hr : Even r) (hr4 : 4 ≤ r)
    (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) (hq : 1 ≤ q)
    {μ : SubsetIdx n r → Measure ℝ} [∀ e, IsProbabilityMeasure (μ e)]
    (hmom2 : ∀ e, ∫ y : ℝ, y ^ 2 ∂(μ e) ≤ 1)
    (hmom : ∀ e (t : ℕ), Even t → 0 ≤ ∫ y : ℝ, y ^ t ∂(μ e) ∧
      ∫ y : ℝ, y ^ t ∂(μ e) ≤ ((2 * t : ℝ)) ^ ((t : ℝ) / 2))
    (P : EvenTraceWalk n r ℓ q) :
    (∏ e : SubsetIdx n r, ∫ y : ℝ, y ^ P.edgeMul e ∂(μ e)) ≤
      ∏ t : Fin (2 * q), sharpEvenWeight ((encodeEvenSharp hr hr4 hq P).2 t) := by
  classical
  let h := r / 2
  have hh : 2 ≤ h := by omega
  have hr2 : 2 * h = r := by rcases hr with ⟨k, rfl⟩; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsℓ_pos : 0 < Real.sqrt (ℓ : ℝ) := Real.sqrt_pos.mpr hℓ_pos
  have hsℓ_ge1 : (1 : ℝ) ≤ Real.sqrt (ℓ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    simpa using Real.sqrt_le_sqrt h1
  have hval_le : (∏ e : SubsetIdx n r, ∫ y : ℝ, y ^ P.edgeMul e ∂(μ e)) ≤
      ∏ t : Fin (2 * q), if evenStepStatus P t = .middle then (4 * q : ℝ) else 1 := by
    have hmid_eq : ∀ t : Fin (2 * q),
        evenStepStatus P t = .middle ↔
          (∃ t' < t, P.edge t' = P.edge t) ∧ (∃ t' > t, P.edge t' = P.edge t) :=
      evenStepStatus_eq_middle_iff P
    have hrew : (∏ t : Fin (2 * q), if evenStepStatus P t = .middle then (4 * q : ℝ) else 1) =
        ∏ e : SubsetIdx n r, (4 * q : ℝ) ^ (P.edgeMul e - 2) := by
      refine (Finset.prod_congr rfl fun t _ ↦ ?_).trans
        ((prod_middle_slots_eq_prod_edge_sub_two P.edge (4 * q : ℝ) (fun e he1 ↦ by
          have hev := P.even_edgeMul e
          rw [EvenTraceWalk.edgeMul_eq_card_filter] at hev
          rcases hev with ⟨k, hk⟩; omega)).trans ?_)
      · by_cases hm : evenStepStatus P t = .middle
        · rw [ite_eq_left hm, ite_eq_left ((hmid_eq t).mp hm)]
        · rw [ite_eq_right hm, ite_eq_right (mt (hmid_eq t).mpr hm)]
      · refine Finset.prod_congr rfl fun e _ ↦ ?_
        congr 2
    rw [hrew]
    refine Finset.prod_le_prod₀ (fun e _ ↦ ?_) (fun e _ ↦ ?_)
    · exact (hmom e _ (P.even_edgeMul e)).1
    · have hev : Even (P.edgeMul e) := P.even_edgeMul e
      by_cases h0 : P.edgeMul e = 0
      · rw [h0]; simp
      · have h2 : 2 ≤ P.edgeMul e := by rcases hev with ⟨k, hk⟩; omega
        rcases eq_or_lt_of_le h2 with h_eq2 | hgt2
        · rw [← h_eq2]; simpa using hmom2 e
        · have h4 : 4 ≤ P.edgeMul e := by rcases hev with ⟨k, hk⟩; omega
          have hle2q : P.edgeMul e ≤ 2 * q :=
            (Finset.card_le_univ _).trans_eq (Fintype.card_fin (2 * q))
          exact (hmom e _ hev).2.trans
            (by simpa [Nat.cast_mul, Nat.cast_ofNat] using
              edgeValue_assignment_complete h4 hle2q hev)
  have hweight_ge :
      (∏ t : Fin (2 * q), if evenStepStatus P t = .middle then (4 * q : ℝ) else 1) ≤
        ∏ t : Fin (2 * q), sharpEvenWeight ((encodeEvenSharp hr hr4 hq P).2 t) := by
    let a : Fin (2 * q) → ℕ := fun t ↦
      (Finset.univ.filter fun v : Fin n ↦ isFirstVertexEven P t v).card
    let b : Fin (2 * q) → ℕ := fun t ↦
      (Finset.univ.filter fun v : Fin n ↦ isLastVertexEven P t v).card
    let isLIdeal : Fin (2 * q) → Prop := fun t ↦
      evenStepStatus P t = .last ∧
        (Finset.univ.filter fun v : Fin n ↦ isLastVertexEven P t v).Nonempty
    have hterm : ∀ t : Fin (2 * q), sharpEvenWeight ((encodeEvenSharp hr hr4 hq P).2 t) =
        (if evenStepStatus P t = .middle then (4 * q : ℝ) else 1) *
        (if evenStepStatus P t = .first then ((Real.sqrt (ℓ : ℝ))⁻¹) ^ h else 1) *
        (if evenStepStatus P t = .last then (Real.sqrt (ℓ : ℝ)) ^ h else 1) *
        (if evenStepStatus P t = .first then Real.sqrt (ℓ : ℝ) else 1) *
        (if isLIdeal t then (Real.sqrt (ℓ : ℝ))⁻¹ else 1) *
        ((Real.sqrt (n : ℝ))⁻¹) ^ (a t) *
        (Real.sqrt (n : ℝ)) ^ (b t) := by
      intro t
      have ha0 : evenStepStatus P t ≠ .first → a t = 0 := by
        intro hne
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _ hv; exact hne (isFirstVertexEven_step_first P t hv)
      have hb0 : evenStepStatus P t ≠ .last → b t = 0 := by
        intro hne
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _ hv; exact hne (isLastVertexEven_step_last P t hv)
      have hcases : evenStepStatus P t = .first ∨ evenStepStatus P t = .middle ∨
          evenStepStatus P t = .last := by cases evenStepStatus P t <;> simp
      rcases hcases with hst | hst | hst
      · dsimp only [encodeEvenSharp]; simp only [hst]
        have hbt : b t = 0 := hb0 (by simp [hst])
        have hcount : countNew (fun i : Fin h ↦
            let Vin := (P.boundary (finRotate (2 * q) t)).1 \ (P.boundary t).1
            have hVcard : Vin.card = h := by
              have := card_symmDiff_eq_two_mul_card_sdiff
                ((P.boundary (finRotate (2 * q) t)).2.trans (P.boundary t).2.symm)
              rw [symmDiff_comm] at this; have := P.step_card t; dsimp only [Vin]; omega
            let v := (Vin.sort (· ≤ ·)).get
              ⟨i.val, by rw [Finset.length_sort, hVcard]; exact i.isLt⟩
            if isFirstVertexEven P t v then Sum.inl v
            else if hlt : (evenDepartedList P t).idxOf v < 2 * q * h then
              Sum.inr ⟨(evenDepartedList P t).idxOf v, hlt⟩
            else Sum.inr ⟨0, Nat.mul_pos (by omega) (by omega)⟩) = a t := by
          let Vin := (P.boundary (finRotate (2 * q) t)).1 \ (P.boundary t).1
          have hVcard : Vin.card = h := by
            have := card_symmDiff_eq_two_mul_card_sdiff
              ((P.boundary (finRotate (2 * q) t)).2.trans (P.boundary t).2.symm)
            rw [symmDiff_comm] at this; have := P.step_card t; dsimp only [Vin]; omega
          have hVlen : (Vin.sort (· ≤ ·)).length = h := by rw [Finset.length_sort, hVcard]
          simp only [countNew]
          refine Finset.card_bij
            (fun i _ ↦ (Vin.sort (· ≤ ·)).get ⟨i.val, hVlen.symm ▸ i.isLt⟩)
            (fun i hi ↦ ?_) (fun i₁ _ i₂ _ heq ↦ ?_) (fun v hv ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            by_contra hnf
            rw [ite_eq_right hnf] at hi
            split_ifs at hi <;> simp at hi
          · have hnd := Vin.sort_nodup (· ≤ ·)
            have := (List.Nodup.get_inj_iff hnd).mp heq
            simpa [Fin.ext_iff] using this
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            have hv_mem : v ∈ Vin.sort (· ≤ ·) := (Finset.mem_sort _).mpr hv.2.1
            let idx := (Vin.sort (· ≤ ·)).idxOf v
            have hidx_lt : idx < h := hVlen ▸ List.idxOf_lt_length_of_mem hv_mem
            have hget : (Vin.sort (· ≤ ·)).get ⟨idx, hVlen.symm ▸ hidx_lt⟩ = v :=
              List.getElem_idxOf (List.idxOf_lt_length_of_mem hv_mem)
            refine ⟨⟨idx, hidx_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hget⟩
            dsimp only
            rw [hget, ite_eq_left hv]
            rfl
        simp only [sharpEvenWeight, hst, hbt, isLIdeal, reduceCtorEq, false_and, ↓reduceIte,
          pow_zero, mul_one, one_mul]
        dsimp only [h] at hcount ⊢
        rw [hcount]
        ring
      · dsimp only [encodeEvenSharp]; simp only [hst]
        have hat : a t = 0 := ha0 (by simp [hst])
        have hbt : b t = 0 := hb0 (by simp [hst])
        simp only [hat, hbt, isLIdeal, hst, reduceCtorEq, false_and, ↓reduceIte, pow_zero, mul_one]
        split_ifs <;> simp only [sharpEvenWeight]
      · dsimp only [encodeEvenSharp]; simp only [hst]
        have hat : a t = 0 := ha0 (by simp [hst])
        by_cases hne : (Finset.univ.filter fun v : Fin n ↦ isLastVertexEven P t v).Nonempty
        · rw [dite_eq_left hne]
          have hbt_pos : 0 < b t := Finset.card_pos.mpr hne
          simp [sharpEvenWeight, hst, hat, isLIdeal, hne, h]
          ring
        · rw [dite_eq_right hne]
          have hbt : b t = 0 :=
            Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
          simp only [hst, hat, hbt, isLIdeal, hne, reduceCtorEq, and_false, ↓reduceIte, pow_zero,
            mul_one, one_mul]
          split_ifs <;> simp only [sharpEvenWeight, h]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    have hFL := evenTraceWalk_card_first_eq_card_last P
    have hab := sum_firstVertex_eq_sum_lastVertex hq P
    have hLI_le : (Finset.univ.filter isLIdeal).card ≤
        (Finset.univ.filter fun t : Fin (2 * q) ↦ evenStepStatus P t = .first).card := by
      rw [hFL]
      exact Finset.card_le_card fun t ht ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.1⟩
    have hc1 : (((Real.sqrt (ℓ : ℝ))⁻¹) ^ h) ^
          (Finset.univ.filter fun t : Fin (2 * q) ↦ evenStepStatus P t = .first).card *
        ((Real.sqrt (ℓ : ℝ)) ^ h) ^
          (Finset.univ.filter fun t : Fin (2 * q) ↦ evenStepStatus P t = .last).card = 1 := by
      rw [← hFL, ← mul_pow, ← mul_pow, inv_mul_cancel₀ hsℓ_pos.ne', one_pow, one_pow]
    have hc2 : (Real.sqrt (n : ℝ))⁻¹ ^ (∑ t : Fin (2 * q), a t) *
        (Real.sqrt (n : ℝ)) ^ (∑ t : Fin (2 * q), b t) = 1 := by
      rw [← hab, ← mul_pow, inv_mul_cancel₀ hsn_pos.ne', one_pow]
    have hc3 : (1 : ℝ) ≤ Real.sqrt (ℓ : ℝ) ^
          (Finset.univ.filter fun t : Fin (2 * q) ↦ evenStepStatus P t = .first).card *
        (Real.sqrt (ℓ : ℝ))⁻¹ ^ (Finset.univ.filter isLIdeal).card := by
      have hsplit_pow : Real.sqrt (ℓ : ℝ) ^
            (Finset.univ.filter fun t : Fin (2 * q) ↦ evenStepStatus P t = .first).card =
          Real.sqrt (ℓ : ℝ) ^ ((Finset.univ.filter fun t : Fin (2 * q) ↦
              evenStepStatus P t = .first).card - (Finset.univ.filter isLIdeal).card) *
          Real.sqrt (ℓ : ℝ) ^ (Finset.univ.filter isLIdeal).card := by
        rw [← pow_add, Nat.sub_add_cancel hLI_le]
      rw [hsplit_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ hsℓ_pos.ne', one_pow, mul_one]
      exact one_le_pow₀ hsℓ_ge1
    have hmid_nn : 0 ≤ (4 * (q : ℝ)) ^
        (Finset.univ.filter fun t : Fin (2 * q) ↦ evenStepStatus P t = .middle).card := by
      positivity
    calc (4 * (q : ℝ)) ^
          (Finset.univ.filter fun t : Fin (2 * q) ↦ evenStepStatus P t = .middle).card
        = (4 * (q : ℝ)) ^
            (Finset.univ.filter fun t : Fin (2 * q) ↦ evenStepStatus P t = .middle).card *
          1 * 1 * 1 := by ring
      _ ≤ (4 * (q : ℝ)) ^
            (Finset.univ.filter fun t : Fin (2 * q) ↦ evenStepStatus P t = .middle).card *
          1 * (Real.sqrt (ℓ : ℝ) ^
            (Finset.univ.filter fun t : Fin (2 * q) ↦ evenStepStatus P t = .first).card *
          (Real.sqrt (ℓ : ℝ))⁻¹ ^ (Finset.univ.filter isLIdeal).card) * 1 := by gcongr
      _ = (4 * (q : ℝ)) ^
            (Finset.univ.filter fun t : Fin (2 * q) ↦ evenStepStatus P t = .middle).card *
          ((((Real.sqrt (ℓ : ℝ))⁻¹) ^ h) ^
            (Finset.univ.filter fun t : Fin (2 * q) ↦ evenStepStatus P t = .first).card *
          ((Real.sqrt (ℓ : ℝ)) ^ h) ^
            (Finset.univ.filter fun t : Fin (2 * q) ↦ evenStepStatus P t = .last).card) *
          (Real.sqrt (ℓ : ℝ) ^
            (Finset.univ.filter fun t : Fin (2 * q) ↦ evenStepStatus P t = .first).card *
          (Real.sqrt (ℓ : ℝ))⁻¹ ^ (Finset.univ.filter isLIdeal).card) *
          ((Real.sqrt (n : ℝ))⁻¹ ^ (∑ t : Fin (2 * q), a t) *
          (Real.sqrt (n : ℝ)) ^ (∑ t : Fin (2 * q), b t)) := by rw [hc1, hc2]
      _ = _ := by ring
  exact hval_le.trans hweight_ge

/-- **Sharp Even-`r` Expected Trace-Moment Bound** (`assignmentscheme.tex:598-604`):
for any even `r ≥ 4`, `ℓ ≥ 1`, `n ≥ 1`, `q ≥ 1` with `2 * q * r ≤ √n`, and any symmetric product
measure `Measure.pi μ` whose odd moments vanish and even moments satisfy
`0 ≤ E[g^t] ≤ (2t)^{t/2}`,
`E[Tr(M_ℓ(G)^{2q})] ≤ choose n ℓ · ((2^{r/2} + r/2 + 2) · (√(n · ℓ))^{r/2} · √ℓ)^{2q}`. -/
theorem even_sharp_trace_moment_bound {n r ℓ q : ℕ} (hr : Even r) (hr4 : 4 ≤ r)
    (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hqr : 2 * q * r ≤ Real.sqrt (n : ℝ))
    {μ : SubsetIdx n r → Measure ℝ} [∀ e, IsProbabilityMeasure (μ e)]
    (hodd : ∀ e k, ∫ y : ℝ, y ^ (2 * k + 1) ∂(μ e) = 0)
    (hmom2 : ∀ e, ∫ y : ℝ, y ^ 2 ∂(μ e) ≤ 1)
    (hmom : ∀ e (t : ℕ), Even t → 0 ≤ ∫ y : ℝ, y ^ t ∂(μ e) ∧
      ∫ y : ℝ, y ^ t ∂(μ e) ≤ ((2 * t : ℝ)) ^ ((t : ℝ) / 2))
    (hint : ∀ e m, m ≤ 2 * q → Integrable (fun y : ℝ ↦ y ^ m) (μ e)) :
    (∫ G : SymTensor n r, (kikuchiMatrixEven n r ℓ G ^ (2 * q)).trace ∂(Measure.pi μ)) ≤
      (n.choose ℓ : ℝ) *
        (((2 ^ (r / 2) + r / 2 + 2 : ℕ) : ℝ) *
          (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ (r / 2) * Real.sqrt (ℓ : ℝ)) ^ (2 * q) := by
  classical
  let h := r / 2
  have hh : 2 ≤ h := by omega
  have hr2 : 2 * h = r := by rcases hr with ⟨k, rfl⟩; omega
  have hqr' : 2 * q * (2 * h) ≤ Real.sqrt (n : ℝ) := by
    have : (2 * q * (2 * h) : ℝ) = (2 * q * r : ℝ) := by exact_mod_cast congrArg (2 * q * ·) hr2
    linarith
  rw [integral_trace_pow_kikuchiEven_eq_sum_walks hq hodd hint]
  have hinj := encodeEvenSharp_injective (n := n) (ℓ := ℓ) hr hr4 hq
  have hdom : ∀ P : EvenTraceWalk n r ℓ q,
      (∏ e : SubsetIdx n r, ∫ y : ℝ, y ^ P.edgeMul e ∂(μ e)) ≤
        ∏ t : Fin (2 * q), sharpEvenWeight ((encodeEvenSharp hr hr4 hq P).2 t) :=
    encodeEvenSharp_dom hr hr4 hℓ hn hq hmom2 hmom
  have hψ_nn : ∀ d : SharpEvenCode n h ℓ q, 0 ≤ sharpEvenWeight d := by
    rintro (_ | _ | _ | _) <;> dsimp only [sharpEvenWeight] <;> positivity
  calc ∑ P : EvenTraceWalk n r ℓ q,
        ∏ e : SubsetIdx n r, ∫ y : ℝ, y ^ P.edgeMul e ∂(μ e)
      ≤ ∑ P : EvenTraceWalk n r ℓ q,
        ∏ t : Fin (2 * q), sharpEvenWeight ((encodeEvenSharp hr hr4 hq P).2 t) :=
        Finset.sum_le_sum fun P _ ↦ hdom P
    _ ≤ ∑ x : SubsetIdx n ℓ × (Fin (2 * q) → SharpEvenCode n h ℓ q),
        ∏ t : Fin (2 * q), sharpEvenWeight (x.2 t) := by
        rw [← Finset.sum_image (f := fun x ↦ ∏ t : Fin (2 * q), sharpEvenWeight (x.2 t))
          (g := encodeEvenSharp hr hr4 hq) (fun _ _ _ _ h ↦ hinj h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ ↦ Finset.prod_nonneg fun t _ ↦ hψ_nn _)
    _ = (n.choose ℓ : ℝ) * (∑ d : SharpEvenCode n h ℓ q, sharpEvenWeight d) ^ (2 * q) := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, card_subsetIdx, nsmul_eq_mul,
          ← Fintype.prod_sum, Finset.prod_const, Fintype.card_fin]
    _ ≤ (n.choose ℓ : ℝ) *
        (((2 ^ h + h + 2 : ℕ) : ℝ) *
          (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ)) ^ (2 * q) := by
        gcongr
        · exact Finset.sum_nonneg fun d _ ↦ hψ_nn d
        · exact sharpEvenWeight_sum_le hh hℓ hn hq hqr'

/-- **Exponential-tail strengthening of Theorem 1.3** (`Remark`, `main.tex:375-377`):
for any even `r ≥ 4`, with `δ = 1 / 4` and `C_r = 2 · (2^{r/2} + r/2 + 2)`, for sufficiently
large `n` and all `1 ≤ ℓ ≤ n^{1/4}`,
`P[‖M_ℓ(G)‖_{sp} > C_r · (√(n · ℓ))^{r/2} · √ℓ] ≤ exp(-n^{1/8})`. -/
theorem thm_main_even_exp_tail {r : ℕ} (hr : Even r) (hr2 : 2 < r) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) →
      (gaussianTensorMeasure n r).real
        {G | 2 * ((2 ^ (r / 2) + r / 2 + 2 : ℕ) : ℝ) *
            (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ (r / 2) * Real.sqrt (ℓ : ℝ) <
          matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)} ≤
        Real.exp (-((n : ℝ) ^ (1 / 8 : ℝ))) := by
  have hr4 : 4 ≤ r := by rcases hr with ⟨k, rfl⟩; omega
  have hlog_bound : ∀ m : ℕ, (m : ℝ) ≤ 16 * (2 : ℝ) ^ ((m : ℝ) / 8) := by
    intro m
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have h1 := Real.add_one_le_exp ((m : ℝ) / 8 * Real.log 2)
    have h2 : Real.exp ((m : ℝ) / 8 * Real.log 2) = (2 : ℝ) ^ ((m : ℝ) / 8) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [h2] at h1
    nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
  let M : ℝ := 40 * (r : ℝ)
  let N₀ : ℕ := max 16 (Nat.ceil (M ^ 8) + 1)
  refine ⟨N₀, fun n hn ℓ hℓ1 hℓ_le ↦ ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let q : ℕ := ℓ * (Nat.log 2 n + 1) + Nat.ceil ((n : ℝ) ^ (1 / 8 : ℝ)) + 1
  have hq1 : 1 ≤ q := by omega
  have hlog_n : (Nat.log 2 n : ℝ) ≤ 16 * (n : ℝ) ^ (1 / 8 : ℝ) := by
    have hpow : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have h1 : (2 : ℝ) ^ ((Nat.log 2 n : ℝ) / 8) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
      have hpow' : (2 : ℝ) ^ (Nat.log 2 n : ℝ) ≤ (n : ℝ) := by
        simpa [Real.rpow_natCast] using hpow
      calc (2 : ℝ) ^ ((Nat.log 2 n : ℝ) / 8)
          = ((2 : ℝ) ^ (Nat.log 2 n : ℝ)) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
        _ ≤ (n : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hpow' (by norm_num)
    linarith [hlog_bound (Nat.log 2 n)]
  have hn_eighth_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
  have hn_eighth_geM : M ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    have hM_nn : 0 ≤ M := by positivity
    have hN : M ^ 8 ≤ (n : ℝ) := by
      have h1 : M ^ 8 ≤ (Nat.ceil (M ^ 8) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (M ^ 8) : ℝ) ≤ (n : ℝ) := by
        have : Nat.ceil (M ^ 8) ≤ n := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
        exact_mod_cast this
      linarith
    calc M = (M ^ 8) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hM_nn]; norm_num
      _ ≤ (n : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hN (by norm_num)
  have hqr : (2 * q * r : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hceil : (Nat.ceil ((n : ℝ) ^ (1 / 8 : ℝ)) : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h38_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 8 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
    have h18_le38 : (n : ℝ) ^ (1 / 8 : ℝ) ≤ (n : ℝ) ^ (3 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
    have hq_le : (q : ℝ) ≤ 20 * (n : ℝ) ^ (3 / 8 : ℝ) := by
      have h1 : (q : ℝ) = (ℓ : ℝ) * ((Nat.log 2 n : ℝ) + 1) +
          (Nat.ceil ((n : ℝ) ^ (1 / 8 : ℝ)) : ℝ) + 1 := by
        dsimp only [q]; push_cast; ring
      have h2 : (Nat.log 2 n : ℝ) + 1 ≤ 17 * (n : ℝ) ^ (1 / 8 : ℝ) := by linarith
      have h3 : (ℓ : ℝ) * ((Nat.log 2 n : ℝ) + 1) ≤
          (n : ℝ) ^ (1 / 4 : ℝ) * (17 * (n : ℝ) ^ (1 / 8 : ℝ)) :=
        mul_le_mul hℓ_le h2 (by positivity) (by positivity)
      have h4 : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) = (n : ℝ) ^ (3 / 8 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      linarith
    have h38 : (n : ℝ) ^ (3 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) = Real.sqrt (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow]; norm_num
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := by positivity
    calc (2 * q * r : ℝ) ≤ 2 * (20 * (n : ℝ) ^ (3 / 8 : ℝ)) * (r : ℝ) := by nlinarith
      _ = M * (n : ℝ) ^ (3 / 8 : ℝ) := by dsimp only [M]; ring
      _ ≤ (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right hn_eighth_geM (by positivity)
      _ = Real.sqrt (n : ℝ) := by rw [mul_comm, h38]
  let B₀ := ((2 ^ (r / 2) + r / 2 + 2 : ℕ) : ℝ) *
    (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ (r / 2) * Real.sqrt (ℓ : ℝ)
  have hB₀_pos : 0 < B₀ := by positivity
  have hint : Integrable (fun G : SymTensor n r ↦ (kikuchiMatrixEven n r ℓ G ^ (2 * q)).trace)
      (gaussianTensorMeasure n r) := by
    have h2q : 2 * q ≠ 0 := by omega
    simp_rw [Matrix.trace_pow_eq_sum_prod _ h2q]
    refine MeasureTheory.integrable_finsetSum _ fun w _ ↦ ?_
    by_cases hw : ∀ t : Fin (2 * q), ((w t).1 ∆ (w (finRotate (2 * q) t)).1).card = r
    · have hfun : (fun G : SymTensor n r ↦
          ∏ t : Fin (2 * q), kikuchiMatrixEven n r ℓ G (w t) (w (finRotate (2 * q) t))) =
          fun G : SymTensor n r ↦
            ∏ t : Fin (2 * q), G ⟨(w t).1 ∆ (w (finRotate (2 * q) t)).1, hw t⟩ := by
        ext G; refine Finset.prod_congr rfl fun t _ ↦ by
          rw [kikuchiMatrixEven_apply, dite_eq_left (hw t)]
      rw [hfun]
      exact integrable_prod_pi (fun _ m _ ↦ integrable_pow_gaussianReal_std m) _
    · have hfun : (fun G : SymTensor n r ↦
          ∏ t : Fin (2 * q), kikuchiMatrixEven n r ℓ G (w t) (w (finRotate (2 * q) t))) = 0 := by
        ext G; push Not at hw; rcases hw with ⟨t, ht⟩
        exact Finset.prod_eq_zero (Finset.mem_univ t) (by
          rw [kikuchiMatrixEven_apply, dite_eq_right ht])
      rw [hfun]; exact integrable_zero _ _ _
  have htrace := even_sharp_trace_moment_bound hr hr4 hℓ1 hn1 hq1
    (by simpa [Nat.cast_mul, Nat.cast_ofNat] using hqr)
    (μ := fun _ ↦ ProbabilityTheory.gaussianReal 0 1)
    (fun _ k ↦ gaussian_moment_odd_eq_zero k)
    (fun _ ↦ gaussian_moment_two.le)
    (fun _ t ht ↦ by
      rcases ht with ⟨k, rfl⟩
      rw [← two_mul]
      refine ⟨by rw [gaussian_moment_eq_doubleFactorial]; positivity, ?_⟩
      exact (le_abs_self _).trans (abs_gaussian_moment_le (2 * k)))
    (fun _ m _ ↦ integrable_pow_gaussianReal_std m)
  have hmarkov := measureReal_spectralNorm_ge_le_of_trace_bound
    (kikuchiMatrixEven_isHermitian n r ℓ) hq1 hint (show 0 < 2 * B₀ by positivity)
  have hfinal : (gaussianTensorMeasure n r).real
      {G | 2 * B₀ < matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)} ≤
      (n.choose ℓ : ℝ) / (2 : ℝ) ^ (2 * q) := by
    calc (gaussianTensorMeasure n r).real
          {G | 2 * B₀ < matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)}
        ≤ (gaussianTensorMeasure n r).real
            {G | 2 * B₀ ≤ matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)} :=
          measureReal_mono fun _ (h : 2 * B₀ < _) ↦ le_of_lt h
      _ ≤ (∫ G, (kikuchiMatrixEven n r ℓ G ^ (2 * q)).trace ∂(gaussianTensorMeasure n r)) /
            (2 * B₀) ^ (2 * q) := hmarkov
      _ ≤ ((n.choose ℓ : ℝ) * B₀ ^ (2 * q)) / (2 * B₀) ^ (2 * q) := by
          rw [gaussianTensorMeasure_eq_pi]; gcongr
      _ = (n.choose ℓ : ℝ) / (2 : ℝ) ^ (2 * q) := by
          rw [show (2 * B₀) ^ (2 * q) = (2 : ℝ) ^ (2 * q) * B₀ ^ (2 * q) from mul_pow _ _ _,
            mul_div_mul_right _ _ (by positivity)]
  have htail : (n.choose ℓ : ℝ) / (2 : ℝ) ^ (2 * q) ≤ Real.exp (-((n : ℝ) ^ (1 / 8 : ℝ))) := by
    have hch : (n.choose ℓ : ℝ) ≤ (n : ℝ) ^ ℓ := by exact_mod_cast Nat.choose_le_pow n ℓ
    have hpow2 : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le
    have hpow_ℓ : (n : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) := by
      rw [mul_comm ℓ, pow_mul]
      exact pow_le_pow_left₀ hn_pos.le hpow2 ℓ
    let K := Nat.ceil ((n : ℝ) ^ (1 / 8 : ℝ))
    have hden : (2 : ℝ) ^ (2 * q) =
        (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) * (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) *
          (4 : ℝ) ^ (K + 1) := by
      have h4 : (4 : ℝ) ^ (K + 1) = (2 : ℝ) ^ (2 * (K + 1)) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      rw [h4, ← pow_add, ← pow_add]
      congr 1; dsimp only [q, K]; omega
    have hexp_le : Real.exp ((n : ℝ) ^ (1 / 8 : ℝ)) ≤ (4 : ℝ) ^ K := by
      have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
        have h2 := Real.log_two_gt_d9
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
        linarith
      have hKge : (n : ℝ) ^ (1 / 8 : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
      calc Real.exp ((n : ℝ) ^ (1 / 8 : ℝ))
          ≤ Real.exp ((K : ℝ) * Real.log 4) := Real.exp_le_exp.mpr (by nlinarith)
        _ = (4 : ℝ) ^ K := by
            rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), Real.rpow_natCast]
    calc (n.choose ℓ : ℝ) / (2 : ℝ) ^ (2 * q)
        ≤ (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) / (2 : ℝ) ^ (2 * q) := by
          gcongr; exact hch.trans hpow_ℓ
      _ = 1 / ((2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) * (4 : ℝ) ^ (K + 1)) := by
          rw [hden]
          have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) := by positivity
          field_simp [hpos1.ne']
      _ ≤ 1 / (4 : ℝ) ^ K := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) := one_le_pow₀ (by norm_num)
          have h2 : (4 : ℝ) ^ K ≤ (4 : ℝ) ^ (K + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have h3 : (4 : ℝ) ^ K ≤ (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) * (4 : ℝ) ^ (K + 1) :=
            calc (4 : ℝ) ^ K = 1 * (4 : ℝ) ^ K := (one_mul _).symm
              _ ≤ (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) * (4 : ℝ) ^ (K + 1) :=
                  mul_le_mul h1 h2 (by positivity) (by positivity)
          exact one_div_le_one_div_of_le (by positivity) h3
      _ ≤ 1 / Real.exp ((n : ℝ) ^ (1 / 8 : ℝ)) :=
          one_div_le_one_div_of_le (Real.exp_pos _) hexp_le
      _ = Real.exp (-((n : ℝ) ^ (1 / 8 : ℝ))) := by rw [Real.exp_neg, one_div]
  have hEq : 2 * ((2 ^ (r / 2) + r / 2 + 2 : ℕ) : ℝ) *
      (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ (r / 2) * Real.sqrt (ℓ : ℝ) = 2 * B₀ := by
    dsimp only [B₀]; ring
  rw [hEq]
  exact hfinal.trans htail

/-- **Theorem 1.3 (`thm:main-thm-even`, `main.tex:361-366`) — Improved Spectral Norm Bound for
Kikuchi Matrix for Even-`r`**: for any even `r > 2` (i.e. `r ≥ 4`), there exist `δ > 0`
(specifically `δ = 1 / 4`) and `C_r > 0` (specifically `C_r = 2 · (2^{r/2} + r/2 + 2)`) such
that for every `ℓ ≤ n^δ`, with probability at least `1 - o_n(1)` (with exponential tail bound
`≤ exp(-n^{1/8})` for `ℓ ≥ 1`), the level-`ℓ` Kikuchi matrix `M_ℓ(G)` of an i.i.d. standard
Gaussian order-`r` symmetric tensor satisfies `‖M_ℓ(G)‖_{sp} ≤ C_r · (√(n · ℓ))^{r/2} · √ℓ`. -/
theorem thm_main_even {r : ℕ} (hr : Even r) (hr2 : 2 < r) :
    ∃ (δ C : ℝ), 0 < δ ∧ 0 < C ∧
      ∀ (ε : ℝ), 0 < ε →
        ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ ℓ : ℕ, (ℓ : ℝ) ≤ (n : ℝ) ^ δ →
          (gaussianTensorMeasure n r).real
            {G | C * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ (r / 2) * Real.sqrt (ℓ : ℝ) <
              matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)} ≤ ε := by
  refine ⟨1 / 4, 2 * ((2 ^ (r / 2) + r / 2 + 2 : ℕ) : ℝ), by norm_num, by positivity, ?_⟩
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := thm_main_even_exp_tail hr hr2
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, 1 ≤ N₂ ∧ Real.exp (-((N₂ : ℝ) ^ (1 / 8 : ℝ))) ≤ ε := by
    let T := max (0 : ℝ) (Real.log (1 / ε))
    let N₂ := max 1 (Nat.ceil (T ^ 8) + 1)
    refine ⟨N₂, le_max_left _ _, ?_⟩
    have hT_nn : 0 ≤ T := le_max_left _ _
    have hT8 : T ^ 8 ≤ (N₂ : ℝ) := by
      have h1 : T ^ 8 ≤ (Nat.ceil (T ^ 8) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (T ^ 8) : ℝ) ≤ (N₂ : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) (le_max_right 1 _)
      linarith
    have hT_le : T ≤ (N₂ : ℝ) ^ (1 / 8 : ℝ) := by
      calc T = (T ^ 8) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hT_nn]; norm_num
        _ ≤ (N₂ : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hT8 (by norm_num)
    have hlog_le : Real.log (1 / ε) ≤ (N₂ : ℝ) ^ (1 / 8 : ℝ) :=
      (le_max_right _ _).trans hT_le
    calc Real.exp (-((N₂ : ℝ) ^ (1 / 8 : ℝ)))
        ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.mpr (by linarith)
      _ = ε := by rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hε), one_div, inv_inv]
  refine ⟨max N₁ N₂, fun n hn ℓ hℓ_le ↦ ?_⟩
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0
    have hzero : ∀ G : SymTensor n r, kikuchiMatrixEven n r 0 G = 0 := by
      intro G; ext I J
      simp only [kikuchiMatrixEven_apply, Matrix.zero_apply]
      have hsd : (I.1 ∆ J.1).card = 0 := by
        have hI0 : I.1 = ∅ := Finset.card_eq_zero.mp I.2
        have hJ0 : J.1 = ∅ := Finset.card_eq_zero.mp J.2
        simp [hI0, hJ0]
      have hr4 : 4 ≤ r := by rcases hr with ⟨k, rfl⟩; omega
      rw [dite_eq_right (by omega)]
    have hempty : {G : SymTensor n r |
        2 * ((2 ^ (r / 2) + r / 2 + 2 : ℕ) : ℝ) *
          (Real.sqrt ((n : ℝ) * (0 : ℕ))) ^ (r / 2) * Real.sqrt ((0 : ℕ) : ℝ) <
          matrixSpectralNorm (kikuchiMatrixEven n r 0 G)} = ∅ := by
      ext G
      simp [hzero G, matrixSpectralNorm_zero]
    rw [hempty, measureReal_empty]
    exact hε.le
  · have hℓ1 : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ0
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn) ℓ hℓ1 hℓ_le
    have h2 : Real.exp (-((n : ℝ) ^ (1 / 8 : ℝ))) ≤ Real.exp (-((N₂ : ℝ) ^ (1 / 8 : ℝ))) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      exact Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast le_trans (le_max_right _ _) hn) (by norm_num)
    exact h1.trans (h2.trans hN₂.2)

end SharpEvenTraceBound

end Papers.arxiv_2510_03061
