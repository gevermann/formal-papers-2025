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
public import Papers.arxiv_2510_03061.OddWalks

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Sharp Spectral Norm Bound for Odd-`r` Kikuchi Matrices

This module proves the main sharp spectral norm bound for odd-`r` Kikuchi matrices
(`Theorem 1.4` / `thm:main-thm-odd`, `main.tex:370-373`, proved in
`assignmentscheme.tex:565-614`) and its exponential-tail strengthening (`Remark`,
`main.tex:375-377`).

## Main results

* `sharpOddWeight_sum_le`: step-bound lemma for odd-`r` (`Lemma 3.16`,
  `assignmentscheme.tex:565-594`), bounding the total local weight across all ten step-code
  branches by `(2^r + 4 · 2^{(r-1)/2} + r + 4) · (√(n · ℓ))^r` whenever `16 * r^2 * q^2 ≤ √n`.
* `odd_sharp_trace_moment_bound`: explicit-constant sharp trace-moment bound
  `E[Tr(M_ℓ(G)^{2q})] ≤ choose n ℓ · (C_r · (√(n · ℓ))^r)^{2q}` for `16 * r^2 * q^2 ≤ √n`
  (covering both standard Gaussian and Rademacher tensors).
* `thm_main_odd_exp_tail`: exponential tail bound
  `P[‖M_ℓ(G)‖_{sp} > 2 C_r · (√(n · ℓ))^r] ≤ exp(-n^{1/16})` (`Remark`, `main.tex:375-377`).
* `thm_main_odd`: **Theorem 1.4** (`thm:main-thm-odd`, `main.tex:370-373`), proving that for
  every odd `r ≥ 3` there exist `δ > 0` and `C_r > 0` such that for all `ℓ ≤ n^δ`,
  `‖M_ℓ(G)‖_{sp} ≤ C_r · (√(n · ℓ))^r` with probability `1 - o_n(1)`.
-/

public section

namespace Papers.arxiv_2510_03061

open MeasureTheory ProbabilityTheory
open scoped symmDiff

section SharpOddTraceBound

/-- Step-code type for the sharp vertex-based factor assignment scheme for odd `r = 2 * h + 1`
(`assignmentscheme.tex:138-594`), covering all nine step-status pairs with `(L, L)` split into
full-last (`b_t = 2h + 1`) and partial-last (`b_t ≤ 2h`). -/
inductive SharpOddCode (n h ℓ q : ℕ)
  | ff (uA uB : Fin (ℓ.choose h))
      (cA cB : Fin h → Fin n ⊕ Fin (2 * q * (2 * h + 1)))
      (cw : Fin n ⊕ Fin (2 * q * (2 * h + 1)))
  | llFull (j : Fin ℓ) (pos : Fin (2 * h + 1))
  | llPartial (b : Fin (2 * h + 1)) (kA kB : Fin (4 * q))
  | fl (b : Fin (h + 1)) (uA : Fin (ℓ.choose h))
      (cA : Fin h → Fin n ⊕ Fin (2 * q * (2 * h + 1)))
      (kB : Fin (4 * q)) (pos : Fin (2 * h + 1))
  | lf (b : Fin (h + 1)) (kA : Fin (4 * q)) (pos : Fin (2 * h + 1))
      (uB : Fin (ℓ.choose h)) (cB : Fin h → Fin n ⊕ Fin (2 * q * (2 * h + 1)))
  | fh (uA : Fin (ℓ.choose h))
      (cA : Fin h → Fin n ⊕ Fin (2 * q * (2 * h + 1)))
      (kB : Fin (4 * q)) (pos : Fin (2 * h + 1))
  | hf (kA : Fin (4 * q)) (pos : Fin (2 * h + 1))
      (uB : Fin (ℓ.choose h)) (cB : Fin h → Fin n ⊕ Fin (2 * q * (2 * h + 1)))
  | lh (b : Fin (h + 1)) (kA kB : Fin (4 * q))
  | hl (b : Fin (h + 1)) (kA kB : Fin (4 * q))
  | hh (kA kB : Fin (4 * q))
  deriving DecidableEq

/-- Equivalence between `SharpOddCode n h ℓ q` and its 10-branch sum-of-products representation. -/
def sharpOddCodeEquiv (n h ℓ q : ℕ) :
    ((Fin (ℓ.choose h) × Fin (ℓ.choose h) ×
        (Fin h → Fin n ⊕ Fin (2 * q * (2 * h + 1))) ×
        (Fin h → Fin n ⊕ Fin (2 * q * (2 * h + 1))) ×
        (Fin n ⊕ Fin (2 * q * (2 * h + 1)))) ⊕
      (Fin ℓ × Fin (2 * h + 1)) ⊕
      (Fin (2 * h + 1) × Fin (4 * q) × Fin (4 * q)) ⊕
      (Fin (h + 1) × Fin (ℓ.choose h) ×
        (Fin h → Fin n ⊕ Fin (2 * q * (2 * h + 1))) × Fin (4 * q) × Fin (2 * h + 1)) ⊕
      (Fin (h + 1) × Fin (4 * q) × Fin (2 * h + 1) ×
        Fin (ℓ.choose h) × (Fin h → Fin n ⊕ Fin (2 * q * (2 * h + 1)))) ⊕
      (Fin (ℓ.choose h) × (Fin h → Fin n ⊕ Fin (2 * q * (2 * h + 1))) ×
        Fin (4 * q) × Fin (2 * h + 1)) ⊕
      (Fin (4 * q) × Fin (2 * h + 1) × Fin (ℓ.choose h) ×
        (Fin h → Fin n ⊕ Fin (2 * q * (2 * h + 1)))) ⊕
      (Fin (h + 1) × Fin (4 * q) × Fin (4 * q)) ⊕
      (Fin (h + 1) × Fin (4 * q) × Fin (4 * q)) ⊕
      (Fin (4 * q) × Fin (4 * q))) ≃ SharpOddCode n h ℓ q where
  toFun s := match s with
    | .inl ⟨uA, uB, cA, cB, cw⟩ => .ff uA uB cA cB cw
    | .inr (.inl ⟨j, pos⟩) => .llFull j pos
    | .inr (.inr (.inl ⟨b, kA, kB⟩)) => .llPartial b kA kB
    | .inr (.inr (.inr (.inl ⟨b, uA, cA, kB, pos⟩))) => .fl b uA cA kB pos
    | .inr (.inr (.inr (.inr (.inl ⟨b, kA, pos, uB, cB⟩)))) => .lf b kA pos uB cB
    | .inr (.inr (.inr (.inr (.inr (.inl ⟨uA, cA, kB, pos⟩))))) => .fh uA cA kB pos
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨kA, pos, uB, cB⟩)))))) => .hf kA pos uB cB
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, kA, kB⟩))))))) => .lh b kA kB
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, kA, kB⟩)))))))) => .hl b kA kB
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨kA, kB⟩)))))))) => .hh kA kB
  invFun d := match d with
    | .ff uA uB cA cB cw => .inl (uA, uB, cA, cB, cw)
    | .llFull j pos => .inr (.inl (j, pos))
    | .llPartial b kA kB => .inr (.inr (.inl (b, kA, kB)))
    | .fl b uA cA kB pos => .inr (.inr (.inr (.inl (b, uA, cA, kB, pos))))
    | .lf b kA pos uB cB => .inr (.inr (.inr (.inr (.inl (b, kA, pos, uB, cB)))))
    | .fh uA cA kB pos => .inr (.inr (.inr (.inr (.inr (.inl (uA, cA, kB, pos))))))
    | .hf kA pos uB cB => .inr (.inr (.inr (.inr (.inr (.inr (.inl (kA, pos, uB, cB)))))))
    | .lh b kA kB => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (b, kA, kB))))))))
    | .hl b kA kB => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (b, kA, kB)))))))))
    | .hh kA kB => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (kA, kB)))))))))
  left_inv s := by
    rcases s with ⟨_, _, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
      ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> rfl
  right_inv d := by cases d <;> rfl

instance instFintypeSharpOddCode (n h ℓ q : ℕ) : Fintype (SharpOddCode n h ℓ q) :=
  Fintype.ofEquiv _ (sharpOddCodeEquiv n h ℓ q)

/-- Count of `Sum.inl` (first-appearance vertex) entries in `c : Fin h → Fin n ⊕ Fin m`. -/
@[expose] def countNewOdd {n m h : ℕ} (c : Fin h → Fin n ⊕ Fin m) : ℕ :=
  (Finset.univ.filter fun i : Fin h ↦ (c i).isLeft).card

/-- Filter-cardinality formula for `countNewOdd`. -/
theorem countNewOdd_eq_card {n m h : ℕ} (c : Fin h → Fin n ⊕ Fin m) :
    countNewOdd c = (Finset.univ.filter fun i : Fin h ↦ (c i).isLeft).card := rfl

/-- Local weight function `ψ` for the sharp odd-`r` factor assignment scheme, using pure
natural-number powers of `√n`, `√ℓ`, and `ℓ^{1/4} = √(√ℓ)`. -/
@[expose] noncomputable def sharpOddWeight {n h ℓ q : ℕ} : SharpOddCode n h ℓ q → ℝ
  | .ff _ _ cA cB cw =>
      let s := Real.sqrt (ℓ : ℝ)
      let sn := Real.sqrt (n : ℝ)
      s * (s⁻¹) ^ (2 * h) * (sn⁻¹) ^ (countNewOdd cA + countNewOdd cB + if cw.isLeft then 1 else 0)
  | .llFull _ _ =>
      let s := Real.sqrt (ℓ : ℝ)
      let sn := Real.sqrt (n : ℝ)
      s⁻¹ * s ^ (2 * h) * sn ^ (2 * h + 1)
  | .llPartial b _ _ =>
      let s := Real.sqrt (ℓ : ℝ)
      let sn := Real.sqrt (n : ℝ)
      s ^ (2 * h) * sn ^ b.val
  | .fl b _ cA _ _ =>
      let s := Real.sqrt (ℓ : ℝ)
      let q4 := Real.sqrt s
      let sn := Real.sqrt (n : ℝ)
      q4 * (sn⁻¹) ^ (countNewOdd cA) * sn ^ b.val
  | .lf b _ _ _ cB =>
      let s := Real.sqrt (ℓ : ℝ)
      let q4 := Real.sqrt s
      let sn := Real.sqrt (n : ℝ)
      q4 * (sn⁻¹) ^ (countNewOdd cB) * sn ^ b.val
  | .fh _ cA _ _ =>
      let s := Real.sqrt (ℓ : ℝ)
      let q4 := Real.sqrt s
      let sn := Real.sqrt (n : ℝ)
      (8 * q : ℝ) * q4 * (s⁻¹) ^ h * (sn⁻¹) ^ (countNewOdd cA)
  | .hf _ _ _ cB =>
      let s := Real.sqrt (ℓ : ℝ)
      let q4 := Real.sqrt s
      let sn := Real.sqrt (n : ℝ)
      (8 * q : ℝ) * q4 * (s⁻¹) ^ h * (sn⁻¹) ^ (countNewOdd cB)
  | .lh b _ _ =>
      let s := Real.sqrt (ℓ : ℝ)
      let sn := Real.sqrt (n : ℝ)
      (8 * q : ℝ) * s ^ h * sn ^ b.val
  | .hl b _ _ =>
      let s := Real.sqrt (ℓ : ℝ)
      let sn := Real.sqrt (n : ℝ)
      (8 * q : ℝ) * s ^ h * sn ^ b.val
  | .hh _ _ =>
      (8 * q : ℝ) ^ 2

/-- `sharpOddWeight` is always nonnegative. -/
theorem sharpOddWeight_nonneg {n h ℓ q : ℕ} (d : SharpOddCode n h ℓ q) :
    0 ≤ sharpOddWeight d := by
  cases d <;> dsimp only [sharpOddWeight] <;> positivity

/-- Value of `sharpOddWeight` on `.ff`. -/
theorem sharpOddWeight_ff {n h ℓ q : ℕ} (uA uB : Fin (ℓ.choose h))
    (cA cB : Fin h → Fin n ⊕ Fin (2 * q * (2 * h + 1))) (cw : Fin n ⊕ Fin (2 * q * (2 * h + 1))) :
    sharpOddWeight (.ff uA uB cA cB cw : SharpOddCode n h ℓ q) =
      Real.sqrt (ℓ : ℝ) * (Real.sqrt (ℓ : ℝ))⁻¹ ^ (2 * h) *
        (Real.sqrt (n : ℝ))⁻¹ ^ (countNewOdd cA + countNewOdd cB + if cw.isLeft then 1 else 0) :=
  rfl

/-- Value of `sharpOddWeight` on `.llFull`. -/
theorem sharpOddWeight_llFull {n h ℓ q : ℕ} (j : Fin ℓ) (pos : Fin (2 * h + 1)) :
    sharpOddWeight (.llFull j pos : SharpOddCode n h ℓ q) =
      (Real.sqrt (ℓ : ℝ))⁻¹ * Real.sqrt (ℓ : ℝ) ^ (2 * h) * Real.sqrt (n : ℝ) ^ (2 * h + 1) :=
  rfl

/-- Value of `sharpOddWeight` on `.llPartial`. -/
theorem sharpOddWeight_llPartial {n h ℓ q : ℕ} (b : Fin (2 * h + 1)) (kA kB : Fin (4 * q)) :
    sharpOddWeight (.llPartial b kA kB : SharpOddCode n h ℓ q) =
      Real.sqrt (ℓ : ℝ) ^ (2 * h) * Real.sqrt (n : ℝ) ^ b.val := rfl

/-- Value of `sharpOddWeight` on `.fl`. -/
theorem sharpOddWeight_fl {n h ℓ q : ℕ} (b : Fin (h + 1)) (uA : Fin (ℓ.choose h))
    (cA : Fin h → Fin n ⊕ Fin (2 * q * (2 * h + 1))) (kB : Fin (4 * q)) (pos : Fin (2 * h + 1)) :
    sharpOddWeight (.fl b uA cA kB pos : SharpOddCode n h ℓ q) =
      Real.sqrt (Real.sqrt (ℓ : ℝ)) * (Real.sqrt (n : ℝ))⁻¹ ^ countNewOdd cA *
        Real.sqrt (n : ℝ) ^ b.val := rfl

/-- Value of `sharpOddWeight` on `.lf`. -/
theorem sharpOddWeight_lf {n h ℓ q : ℕ} (b : Fin (h + 1)) (kA : Fin (4 * q))
    (pos : Fin (2 * h + 1)) (uB : Fin (ℓ.choose h))
    (cB : Fin h → Fin n ⊕ Fin (2 * q * (2 * h + 1))) :
    sharpOddWeight (.lf b kA pos uB cB : SharpOddCode n h ℓ q) =
      Real.sqrt (Real.sqrt (ℓ : ℝ)) * (Real.sqrt (n : ℝ))⁻¹ ^ countNewOdd cB *
        Real.sqrt (n : ℝ) ^ b.val := rfl

/-- Value of `sharpOddWeight` on `.fh`. -/
theorem sharpOddWeight_fh {n h ℓ q : ℕ} (uA : Fin (ℓ.choose h))
    (cA : Fin h → Fin n ⊕ Fin (2 * q * (2 * h + 1))) (kB : Fin (4 * q)) (pos : Fin (2 * h + 1)) :
    sharpOddWeight (.fh uA cA kB pos : SharpOddCode n h ℓ q) =
      (8 * q : ℝ) * Real.sqrt (Real.sqrt (ℓ : ℝ)) * (Real.sqrt (ℓ : ℝ))⁻¹ ^ h *
        (Real.sqrt (n : ℝ))⁻¹ ^ countNewOdd cA := rfl

/-- Value of `sharpOddWeight` on `.hf`. -/
theorem sharpOddWeight_hf {n h ℓ q : ℕ} (kA : Fin (4 * q)) (pos : Fin (2 * h + 1))
    (uB : Fin (ℓ.choose h)) (cB : Fin h → Fin n ⊕ Fin (2 * q * (2 * h + 1))) :
    sharpOddWeight (.hf kA pos uB cB : SharpOddCode n h ℓ q) =
      (8 * q : ℝ) * Real.sqrt (Real.sqrt (ℓ : ℝ)) * (Real.sqrt (ℓ : ℝ))⁻¹ ^ h *
        (Real.sqrt (n : ℝ))⁻¹ ^ countNewOdd cB := rfl

/-- Value of `sharpOddWeight` on `.lh`. -/
theorem sharpOddWeight_lh {n h ℓ q : ℕ} (b : Fin (h + 1)) (kA kB : Fin (4 * q)) :
    sharpOddWeight (.lh b kA kB : SharpOddCode n h ℓ q) =
      (8 * q : ℝ) * Real.sqrt (ℓ : ℝ) ^ h * Real.sqrt (n : ℝ) ^ b.val := rfl

/-- Value of `sharpOddWeight` on `.hl`. -/
theorem sharpOddWeight_hl {n h ℓ q : ℕ} (b : Fin (h + 1)) (kA kB : Fin (4 * q)) :
    sharpOddWeight (.hl b kA kB : SharpOddCode n h ℓ q) =
      (8 * q : ℝ) * Real.sqrt (ℓ : ℝ) ^ h * Real.sqrt (n : ℝ) ^ b.val := rfl

/-- Value of `sharpOddWeight` on `.hh`. -/
theorem sharpOddWeight_hh {n h ℓ q : ℕ} (kA kB : Fin (4 * q)) :
    sharpOddWeight (.hh kA kB : SharpOddCode n h ℓ q) = (8 * q : ℝ) ^ 2 := rfl

private theorem odd_sqrt_scale_aux {n h ℓ q : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hqr : 16 * ((2 * h + 1 : ℕ) : ℝ) ^ 2 * (q : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ)) :
    1 ≤ Real.sqrt (ℓ : ℝ) ∧ Real.sqrt (Real.sqrt (ℓ : ℝ)) ≤ Real.sqrt (ℓ : ℝ) ∧
    1 ≤ Real.sqrt (n : ℝ) ∧ ((2 * q * (2 * h + 1) : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) ∧
    (ℓ.choose h : ℝ) ≤ Real.sqrt (ℓ : ℝ) ^ (2 * h) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hs_ge1 : (1 : ℝ) ≤ Real.sqrt (ℓ : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ)
  have hq4_le_s : Real.sqrt (Real.sqrt (ℓ : ℝ)) ≤ Real.sqrt (ℓ : ℝ) := by
    have := Real.sq_sqrt (Real.sqrt_pos.mpr hℓ_pos).le; nlinarith
  have hsn_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)
  have h2qr_le_sn : ((2 * q * (2 * h + 1) : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hr1 : (1 : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * h + 1 by omega)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hr2 : ((2 * h + 1 : ℕ) : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hq2 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    have : ((2 * q * (2 * h + 1) : ℕ) : ℝ) ≤
        16 * ((2 * h + 1 : ℕ) : ℝ) ^ 2 * (q : ℝ) ^ 2 := by push_cast at hr1 hr2 ⊢; nlinarith
    exact this.trans hqr
  have hch_le : (ℓ.choose h : ℝ) ≤ Real.sqrt (ℓ : ℝ) ^ (2 * h) := by
    have h1 : (ℓ.choose h : ℝ) ≤ (ℓ : ℝ) ^ h := by exact_mod_cast Nat.choose_le_pow ℓ h
    have h2 : (ℓ : ℝ) ^ h = Real.sqrt (ℓ : ℝ) ^ (2 * h) := by rw [pow_mul, Real.sq_sqrt hℓ_pos.le]
    linarith
  exact ⟨hs_ge1, hq4_le_s, hsn_ge1, h2qr_le_sn, hch_le⟩

private theorem oddSumVec_eq (n h q : ℕ) (hn : 1 ≤ n) :
    (∑ c : Fin h → Fin n ⊕ Fin (2 * q * (2 * h + 1)),
      ((Real.sqrt (n : ℝ))⁻¹) ^ (countNewOdd c)) =
      (Real.sqrt (n : ℝ) + ((2 * q * (2 * h + 1) : ℕ) : ℝ)) ^ h := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hprod : ∀ c : Fin h → Fin n ⊕ Fin (2 * q * (2 * h + 1)),
      ((Real.sqrt (n : ℝ))⁻¹) ^ (countNewOdd c) =
        ∏ i : Fin h, if (c i).isLeft then (Real.sqrt (n : ℝ))⁻¹ else 1 := by
    intro c; rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, countNewOdd]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin h) (y : Fin n ⊕ Fin (2 * q * (2 * h + 1))) ↦
    if y.isLeft then (Real.sqrt (n : ℝ))⁻¹ else 1), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  rw [Fintype.sum_sum_type]
  simp only [Sum.isLeft_inl, Sum.isLeft_inr, ↓reduceIte, Bool.false_eq_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hn_eq : (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ = Real.sqrt (n : ℝ) := by
    field_simp [hsn_pos.ne']
    exact (Real.sq_sqrt hn_pos.le).symm
  rw [hn_eq]

private theorem oddSumSingle_eq (n h q : ℕ) (hn : 1 ≤ n) :
    (∑ cw : Fin n ⊕ Fin (2 * q * (2 * h + 1)),
      ((Real.sqrt (n : ℝ))⁻¹) ^ (if cw.isLeft then 1 else 0)) =
      Real.sqrt (n : ℝ) + ((2 * q * (2 * h + 1) : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [Fintype.sum_sum_type]
  simp only [Sum.isLeft_inl, Sum.isLeft_inr, ↓reduceIte, Bool.false_eq_true, pow_one, pow_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hn_eq : (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ = Real.sqrt (n : ℝ) := by
    field_simp [hsn_pos.ne']
    exact (Real.sq_sqrt hn_pos.le).symm
  rw [hn_eq]

private theorem sharpOddWeight_fl_le {n h ℓ q : ℕ} (hh : 1 ≤ h) (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n)
    (hq : 1 ≤ q) (hqr : 16 * ((2 * h + 1 : ℕ) : ℝ) ^ 2 * (q : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ)) :
    (∑ b : Fin (h + 1), ∑ uA : Fin (ℓ.choose h),
      ∑ cA : Fin h → Fin n ⊕ Fin (2 * q * (2 * h + 1)), ∑ kB : Fin (4 * q),
      ∑ pos : Fin (2 * h + 1), sharpOddWeight (.fl b uA cA kB pos)) ≤
      ((2 ^ h : ℕ) : ℝ) * (Real.sqrt (n : ℝ) ^ (2 * h + 1) * Real.sqrt (ℓ : ℝ) ^ (2 * h + 1)) := by
  let r := 2 * h + 1
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let s := Real.sqrt (ℓ : ℝ)
  let q4 := Real.sqrt s
  let sn := Real.sqrt (n : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hℓ_pos
  obtain ⟨hs_ge1, hq4_le_s, hsn_ge1, h2qr_le_sn, hch_le⟩ := odd_sqrt_scale_aux hℓ hn hq hqr
  have hsum_vec := oddSumVec_eq n h q hn
  have hrew : (∑ b : Fin (h + 1), ∑ uA : Fin (ℓ.choose h),
      ∑ cA : Fin h → Fin n ⊕ Fin (2 * q * r), ∑ kB : Fin (4 * q), ∑ pos : Fin r,
        sharpOddWeight (.fl b uA cA kB pos)) =
      (ℓ.choose h : ℝ) * (sn + ((2 * q * r : ℕ) : ℝ)) ^ h * ((4 * q : ℕ) : ℝ) * (r : ℝ) * q4 *
        ∑ b : Fin (h + 1), sn ^ b.val := by
    simp only [sharpOddWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hinner : ∀ b : Fin (h + 1),
        (∑ cA : Fin h → Fin n ⊕ Fin (2 * q * r),
          ((4 * q : ℕ) : ℝ) * ((r : ℝ) * (q4 * (sn⁻¹) ^ countNewOdd cA * sn ^ b.val))) =
        ((4 * q : ℕ) : ℝ) * (r : ℝ) * q4 * sn ^ b.val *
          (sn + ((2 * q * r : ℕ) : ℝ)) ^ h := by
      intro b
      rw [← hsum_vec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun cA _ ↦ by ring
    dsimp only [q4, s, sn] at hinner ⊢
    simp_rw [hinner]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hrew]
  have hsum_b : ∑ b : Fin (h + 1), sn ^ b.val ≤ (r : ℝ) * sn ^ h := by
    calc ∑ b : Fin (h + 1), sn ^ b.val
        ≤ ∑ _b : Fin (h + 1), sn ^ h :=
          Finset.sum_le_sum fun b _ ↦ pow_le_pow_right₀ hsn_ge1 (Nat.lt_succ_iff.mp b.isLt)
      _ = ((h + 1 : ℕ) : ℝ) * sn ^ h := by simp
      _ ≤ (r : ℝ) * sn ^ h := by gcongr; exact_mod_cast (show h + 1 ≤ r by omega)
  have hsn_pow : (sn + ((2 * q * r : ℕ) : ℝ)) ^ h ≤ (2 * sn) ^ h :=
    pow_le_pow_left₀ (by positivity) (by linarith) h
  have hcoeff : ((4 * q : ℕ) : ℝ) * (r : ℝ) * (r : ℝ) ≤ sn := by
    have : ((4 * q : ℕ) : ℝ) * (r : ℝ) * (r : ℝ) ≤ 16 * (r : ℝ) ^ 2 * (q : ℝ) ^ 2 := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hq2 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      have h4 : 4 * (q : ℝ) ≤ 16 * (q : ℝ) ^ 2 := by linarith
      have := mul_le_mul_of_nonneg_right h4 (sq_nonneg (r : ℝ))
      push_cast; linarith
    exact this.trans hqr
  calc (ℓ.choose h : ℝ) * (sn + ((2 * q * r : ℕ) : ℝ)) ^ h * ((4 * q : ℕ) : ℝ) * (r : ℝ) * q4 *
          ∑ b : Fin (h + 1), sn ^ b.val
      ≤ s ^ (2 * h) * (2 * sn) ^ h * ((4 * q : ℕ) : ℝ) * (r : ℝ) * s * ((r : ℝ) * sn ^ h) := by
        have h1 := mul_le_mul hch_le hsn_pow (by positivity) (by positivity)
        have h2 : ((4 * q : ℕ) : ℝ) * (r : ℝ) * q4 ≤ ((4 * q : ℕ) : ℝ) * (r : ℝ) * s := by
          gcongr
        have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
        have h4 := mul_le_mul h3 hsum_b (by positivity) (by positivity)
        linarith
    _ = ((2 ^ h : ℕ) : ℝ) * (((4 * q : ℕ) : ℝ) * (r : ℝ) * (r : ℝ)) * sn ^ (2 * h) * s ^ r := by
        rw [mul_pow]; dsimp only [r]; rw [pow_succ]; push_cast; ring
    _ ≤ ((2 ^ h : ℕ) : ℝ) * sn * sn ^ (2 * h) * s ^ r := by gcongr
    _ = ((2 ^ h : ℕ) : ℝ) * (sn ^ r * s ^ r) := by dsimp only [r]; rw [pow_succ']; ring

private theorem sharpOddWeight_fh_le {n h ℓ q : ℕ} (hh : 1 ≤ h) (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n)
    (hq : 1 ≤ q) (hqr : 16 * ((2 * h + 1 : ℕ) : ℝ) ^ 2 * (q : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ)) :
    (∑ uA : Fin (ℓ.choose h), ∑ cA : Fin h → Fin n ⊕ Fin (2 * q * (2 * h + 1)),
      ∑ kB : Fin (4 * q), ∑ pos : Fin (2 * h + 1), sharpOddWeight (.fh uA cA kB pos)) ≤
      ((2 ^ h : ℕ) : ℝ) * (Real.sqrt (n : ℝ) ^ (2 * h + 1) * Real.sqrt (ℓ : ℝ) ^ (2 * h + 1)) := by
  let r := 2 * h + 1
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let s := Real.sqrt (ℓ : ℝ)
  let q4 := Real.sqrt s
  let sn := Real.sqrt (n : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hℓ_pos
  obtain ⟨hs_ge1, hq4_le_s, hsn_ge1, h2qr_le_sn, hch_le⟩ := odd_sqrt_scale_aux hℓ hn hq hqr
  have hsum_vec := oddSumVec_eq n h q hn
  have hrew : (∑ uA : Fin (ℓ.choose h), ∑ cA : Fin h → Fin n ⊕ Fin (2 * q * r),
      ∑ kB : Fin (4 * q), ∑ pos : Fin r, sharpOddWeight (.fh uA cA kB pos)) =
      (ℓ.choose h : ℝ) * (s⁻¹) ^ h * (sn + ((2 * q * r : ℕ) : ℝ)) ^ h *
        ((4 * q : ℕ) : ℝ) * (r : ℝ) * (8 * (q : ℝ)) * q4 := by
    simp only [sharpOddWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hinner : (∑ cA : Fin h → Fin n ⊕ Fin (2 * q * r),
        ((4 * q : ℕ) : ℝ) * ((r : ℝ) * ((8 * (q : ℝ)) * q4 * (s⁻¹) ^ h *
          (sn⁻¹) ^ countNewOdd cA))) =
        ((4 * q : ℕ) : ℝ) * (r : ℝ) * (8 * (q : ℝ)) * q4 * (s⁻¹) ^ h *
          (sn + ((2 * q * r : ℕ) : ℝ)) ^ h := by
      rw [← hsum_vec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun cA _ ↦ by ring
    dsimp only [q4, s, sn] at hinner ⊢
    rw [hinner]; ring
  rw [hrew]
  have hch_s : (ℓ.choose h : ℝ) * (s⁻¹) ^ h ≤ s ^ h := by
    have h1 : s ^ (2 * h) * (s⁻¹) ^ h = s ^ h := by
      rw [two_mul, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hs_pos.ne', one_pow, mul_one]
    exact (mul_le_mul_of_nonneg_right hch_le (by positivity)).trans_eq h1
  have hsn_pow : (sn + ((2 * q * r : ℕ) : ℝ)) ^ h ≤ (2 * sn) ^ h :=
    pow_le_pow_left₀ (by positivity) (by linarith) h
  have hcoeff : ((4 * q : ℕ) : ℝ) * (r : ℝ) * (8 * (q : ℝ)) ≤ sn ^ 2 := by
    have h1 : ((4 * q : ℕ) : ℝ) * (r : ℝ) * (8 * (q : ℝ)) ≤ 16 * (r : ℝ) ^ 2 * (q : ℝ) ^ 2 := by
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 2 ≤ r by omega)
      have h32 : 32 * (r : ℝ) ≤ 16 * (r : ℝ) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right h32 (sq_nonneg (q : ℝ))
      push_cast; linarith
    exact (h1.trans hqr).trans (by nlinarith [hsn_ge1])
  have hsn_ge_h2 : sn ^ (h + 2) ≤ sn ^ r :=
    pow_le_pow_right₀ hsn_ge1 (by dsimp only [r]; omega)
  have hs_ge_h1 : s ^ (h + 1) ≤ s ^ r :=
    pow_le_pow_right₀ hs_ge1 (by dsimp only [r]; omega)
  calc (ℓ.choose h : ℝ) * (s⁻¹) ^ h * (sn + ((2 * q * r : ℕ) : ℝ)) ^ h *
          ((4 * q : ℕ) : ℝ) * (r : ℝ) * (8 * (q : ℝ)) * q4
      ≤ s ^ h * (2 * sn) ^ h * (((4 * q : ℕ) : ℝ) * (r : ℝ) * (8 * (q : ℝ))) * s := by
        have h1 := mul_le_mul hch_s hsn_pow (by positivity) (by positivity)
        have h2 : ((4 * q : ℕ) : ℝ) * (r : ℝ) * (8 * (q : ℝ)) * q4 ≤
            ((4 * q : ℕ) : ℝ) * (r : ℝ) * (8 * (q : ℝ)) * s := by gcongr
        have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
        linarith
    _ ≤ s ^ h * (2 * sn) ^ h * sn ^ 2 * s := by gcongr
    _ = ((2 ^ h : ℕ) : ℝ) * (sn ^ (h + 2) * s ^ (h + 1)) := by
        rw [mul_pow, pow_add, pow_succ]; push_cast; ring
    _ ≤ ((2 ^ h : ℕ) : ℝ) * (sn ^ r * s ^ r) := by gcongr

private theorem sharpOddWeight_lh_le {n h ℓ q : ℕ} (hh : 1 ≤ h) (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n)
    (hq : 1 ≤ q) (hqr : 16 * ((2 * h + 1 : ℕ) : ℝ) ^ 2 * (q : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ)) :
    (∑ b : Fin (h + 1), ∑ kA : Fin (4 * q), ∑ kB : Fin (4 * q),
      sharpOddWeight (n := n) (h := h) (ℓ := ℓ) (q := q) (.lh b kA kB)) ≤
      Real.sqrt (n : ℝ) ^ (2 * h + 1) * Real.sqrt (ℓ : ℝ) ^ (2 * h + 1) := by
  let r := 2 * h + 1
  have hr3 : 3 ≤ r := by omega
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  let s := Real.sqrt (ℓ : ℝ)
  let sn := Real.sqrt (n : ℝ)
  have hs_ge1 : (1 : ℝ) ≤ s := by
    have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    simpa [s] using Real.sqrt_le_sqrt h1
  have hsn_ge1 : (1 : ℝ) ≤ sn := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simpa [sn] using Real.sqrt_le_sqrt h1
  simp only [sharpOddWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_b : ∑ b : Fin (h + 1),
      ((4 * q : ℕ) : ℝ) * (((4 * q : ℕ) : ℝ) * ((8 * (q : ℝ)) * s ^ h * sn ^ b.val)) ≤
      ((h + 1 : ℕ) : ℝ) * (128 * (q : ℝ) ^ 3) * s ^ h * sn ^ h := by
    have h1 : ∀ b : Fin (h + 1),
        ((4 * q : ℕ) : ℝ) * (((4 * q : ℕ) : ℝ) * ((8 * (q : ℝ)) * s ^ h * sn ^ b.val)) ≤
        128 * (q : ℝ) ^ 3 * s ^ h * sn ^ h := by
      intro b
      have hpow : sn ^ b.val ≤ sn ^ h := pow_le_pow_right₀ hsn_ge1 (Nat.lt_succ_iff.mp b.isLt)
      have hqeq : ((4 * q : ℕ) : ℝ) * ((4 * q : ℕ) : ℝ) * (8 * (q : ℝ)) = 128 * (q : ℝ) ^ 3 := by
        push_cast; ring
      calc ((4 * q : ℕ) : ℝ) * (((4 * q : ℕ) : ℝ) * ((8 * (q : ℝ)) * s ^ h * sn ^ b.val))
          = (((4 * q : ℕ) : ℝ) * ((4 * q : ℕ) : ℝ) * (8 * (q : ℝ))) * s ^ h * sn ^ b.val := by
            ring
        _ = 128 * (q : ℝ) ^ 3 * s ^ h * sn ^ b.val := by rw [hqeq]
        _ ≤ 128 * (q : ℝ) ^ 3 * s ^ h * sn ^ h := by gcongr
    calc ∑ b : Fin (h + 1),
            ((4 * q : ℕ) : ℝ) * (((4 * q : ℕ) : ℝ) * ((8 * (q : ℝ)) * s ^ h * sn ^ b.val))
        ≤ ∑ _b : Fin (h + 1), 128 * (q : ℝ) ^ 3 * s ^ h * sn ^ h :=
          Finset.sum_le_sum fun b _ ↦ h1 b
      _ = ((h + 1 : ℕ) : ℝ) * (128 * (q : ℝ) ^ 3) * s ^ h * sn ^ h := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hcoeff : ((h + 1 : ℕ) : ℝ) * (128 * (q : ℝ) ^ 3) ≤ sn ^ 2 := by
    have h1 : ((h + 1 : ℕ) : ℝ) * (128 * (q : ℝ) ^ 3) ≤
        (16 * (r : ℝ) ^ 2 * (q : ℝ) ^ 2) ^ 2 := by
      have hr3' : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
      have hhr : ((h + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show h + 1 ≤ r by omega)
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hq3 : (q : ℝ) ^ 3 ≤ (q : ℝ) ^ 4 := by
        have := mul_le_mul_of_nonneg_left hq1 (show 0 ≤ (q : ℝ) ^ 3 by positivity); linarith
      have hr4 : 128 * (r : ℝ) ≤ 256 * (r : ℝ) ^ 4 := by
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by linarith
        have hr2 : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
        have hr3'' : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 4 := by nlinarith
        linarith
      calc ((h + 1 : ℕ) : ℝ) * (128 * (q : ℝ) ^ 3)
          ≤ (r : ℝ) * (128 * (q : ℝ) ^ 3) := by gcongr
        _ = (128 * (r : ℝ)) * (q : ℝ) ^ 3 := by ring
        _ ≤ (256 * (r : ℝ) ^ 4) * (q : ℝ) ^ 4 := mul_le_mul hr4 hq3 (by positivity) (by positivity)
        _ = (16 * (r : ℝ) ^ 2 * (q : ℝ) ^ 2) ^ 2 := by ring
    exact h1.trans (pow_le_pow_left₀ (by positivity) hqr 2)
  have hsn_ge : sn ^ (h + 2) ≤ sn ^ r := pow_le_pow_right₀ hsn_ge1 (by dsimp only [r]; omega)
  have hs_ge : s ^ h ≤ s ^ r := pow_le_pow_right₀ hs_ge1 (by dsimp only [r]; omega)
  calc ∑ b : Fin (h + 1),
          ((4 * q : ℕ) : ℝ) * (((4 * q : ℕ) : ℝ) * ((8 * (q : ℝ)) * s ^ h * sn ^ b.val))
      ≤ ((h + 1 : ℕ) : ℝ) * (128 * (q : ℝ) ^ 3) * s ^ h * sn ^ h := hsum_b
    _ ≤ sn ^ 2 * s ^ h * sn ^ h := by gcongr
    _ = sn ^ (h + 2) * s ^ h := by rw [pow_add]; ring
    _ ≤ sn ^ r * s ^ r := by gcongr

/-- **Step Bound for Odd-`r`** (`Lemma 3.16`, `assignmentscheme.tex:565-594`):
for `r = 2 * h + 1 ≥ 3`, `ℓ ≥ 1`, `n ≥ 1`, `q ≥ 1`, and `16 * r^2 * q^2 ≤ √n`, the total local
weight across all ten odd-`r` step-code branches is bounded by
`(2^r + 4 · 2^h + r + 4) · (√(n · ℓ))^r`. -/
theorem sharpOddWeight_sum_le {n h ℓ q : ℕ} (hh : 1 ≤ h) (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n)
    (hq : 1 ≤ q) (hqr : 16 * ((2 * h + 1 : ℕ) : ℝ) ^ 2 * (q : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ)) :
    ∑ d : SharpOddCode n h ℓ q, sharpOddWeight d ≤
      ((2 ^ (2 * h + 1) + 4 * 2 ^ h + (2 * h + 1) + 4 : ℕ) : ℝ) *
        (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ (2 * h + 1) := by
  let r := 2 * h + 1
  have hr3 : 3 ≤ r := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  let s := Real.sqrt (ℓ : ℝ)
  let sn := Real.sqrt (n : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hℓ_pos
  obtain ⟨hs_ge1, _, hsn_ge1, h2qr_le_sn, _⟩ := odd_sqrt_scale_aux hℓ hn hq hqr
  have htarget : (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ r = sn ^ r * s ^ r := by
    rw [Real.sqrt_mul hn_pos.le, mul_pow]
  have hsum_vec := oddSumVec_eq n h q hn
  have hsum_single := oddSumSingle_eq n h q hn
  have hch_le : (ℓ.choose h : ℝ) ≤ s ^ (2 * h) := by
    have h1 : (ℓ.choose h : ℝ) ≤ (ℓ : ℝ) ^ h := by exact_mod_cast Nat.choose_le_pow ℓ h
    have h2 : (ℓ : ℝ) ^ h = s ^ (2 * h) := by rw [pow_mul, Real.sq_sqrt hℓ_pos.le]
    linarith
  -- Split total sum into the 10 branches.
  rw [← Fintype.sum_equiv (sharpOddCodeEquiv n h ℓ q) _ sharpOddWeight (fun _ ↦ rfl)]
  simp only [sharpOddCodeEquiv, Equiv.coe_fn_mk]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  -- 1. `.ff` branch: `≤ 2^r * (sn * s)^r`.
  have h_ff : (∑ uA : Fin (ℓ.choose h), ∑ uB : Fin (ℓ.choose h),
      ∑ cA : Fin h → Fin n ⊕ Fin (2 * q * r),
      ∑ cB : Fin h → Fin n ⊕ Fin (2 * q * r),
      ∑ cw : Fin n ⊕ Fin (2 * q * r),
        sharpOddWeight (.ff uA uB cA cB cw)) ≤
      ((2 ^ r : ℕ) : ℝ) * (sn ^ r * s ^ r) := by
    have hrew : (∑ uA : Fin (ℓ.choose h), ∑ uB : Fin (ℓ.choose h),
        ∑ cA : Fin h → Fin n ⊕ Fin (2 * q * r),
        ∑ cB : Fin h → Fin n ⊕ Fin (2 * q * r),
        ∑ cw : Fin n ⊕ Fin (2 * q * r),
          sharpOddWeight (.ff uA uB cA cB cw)) =
        (ℓ.choose h : ℝ) ^ 2 * (s * (s⁻¹) ^ (2 * h)) *
          (sn + ((2 * q * r : ℕ) : ℝ)) ^ r := by
      have hsum_vec' : (∑ c : Fin h → Fin n ⊕ Fin (2 * q * r),
          ((Real.sqrt (n : ℝ))⁻¹) ^ (countNewOdd c)) = (sn + ((2 * q * r : ℕ) : ℝ)) ^ h :=
        hsum_vec
      have hsum_single' : (∑ cw : Fin n ⊕ Fin (2 * q * r),
          ((Real.sqrt (n : ℝ))⁻¹) ^ (if cw.isLeft then 1 else 0)) =
          sn + ((2 * q * r : ℕ) : ℝ) := hsum_single
      simp only [sharpOddWeight, pow_add]
      conv_lhs =>
        simp only [mul_assoc (G := ℝ), ← Finset.mul_sum, ← Finset.sum_mul, hsum_single', hsum_vec',
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hpowr : (sn + ((2 * q * r : ℕ) : ℝ)) ^ h *
          (sn + ((2 * q * r : ℕ) : ℝ)) ^ h * (sn + ((2 * q * r : ℕ) : ℝ)) =
          (sn + ((2 * q * r : ℕ) : ℝ)) ^ r := by
        dsimp only [r]; rw [← pow_add, ← pow_succ]; congr 1; omega
      rw [← hpowr]; dsimp only [s]; ring
    rw [hrew]
    have hch2 : (ℓ.choose h : ℝ) ^ 2 * (s * (s⁻¹) ^ (2 * h)) ≤ s ^ r := by
      have h1 : (ℓ.choose h : ℝ) ^ 2 ≤ (s ^ (2 * h)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hch_le 2
      have h2 : (s ^ (2 * h)) ^ 2 * (s * (s⁻¹) ^ (2 * h)) = s ^ r := by
        have hcan : s ^ (2 * h) * (s⁻¹) ^ (2 * h) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hs_pos.ne', one_pow]
        dsimp only [r]
        calc (s ^ (2 * h)) ^ 2 * (s * (s⁻¹) ^ (2 * h))
            = s ^ (2 * h) * s * (s ^ (2 * h) * (s⁻¹) ^ (2 * h)) := by ring
          _ = s ^ (2 * h) * s * 1 := by rw [hcan]
          _ = s ^ (2 * h + 1) := by rw [mul_one, pow_succ]
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq h2
    have hsn_pow : (sn + ((2 * q * r : ℕ) : ℝ)) ^ r ≤ (2 * sn) ^ r :=
      pow_le_pow_left₀ (by positivity) (by linarith) r
    calc (ℓ.choose h : ℝ) ^ 2 * (s * (s⁻¹) ^ (2 * h)) * (sn + ((2 * q * r : ℕ) : ℝ)) ^ r
        ≤ s ^ r * (2 * sn) ^ r := mul_le_mul hch2 hsn_pow (by positivity) (by positivity)
      _ = ((2 ^ r : ℕ) : ℝ) * (sn ^ r * s ^ r) := by rw [mul_pow]; push_cast; ring
  -- 2. `.llFull` branch: `≤ r * (sn * s)^r`.
  have h_llFull : (∑ j : Fin ℓ, ∑ pos : Fin r,
      sharpOddWeight (n := n) (h := h) (ℓ := ℓ) (q := q) (.llFull j pos)) ≤
      (r : ℝ) * (sn ^ r * s ^ r) := by
    simp only [sharpOddWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hℓ_eq : (ℓ : ℝ) * ((r : ℝ) * (s⁻¹ * s ^ (2 * h) * sn ^ (2 * h + 1))) =
        (r : ℝ) * (sn ^ r * s ^ r) := by
      have hss : (ℓ : ℝ) * s⁻¹ = s := by
        field_simp [hs_pos.ne']
        exact (Real.sq_sqrt hℓ_pos.le).symm
      dsimp only [r]
      calc (ℓ : ℝ) * ((2 * h + 1 : ℕ) * (s⁻¹ * s ^ (2 * h) * sn ^ (2 * h + 1)))
          = ((2 * h + 1 : ℕ) : ℝ) * (sn ^ (2 * h + 1) * (((ℓ : ℝ) * s⁻¹) * s ^ (2 * h))) := by
            ring
        _ = ((2 * h + 1 : ℕ) : ℝ) * (sn ^ (2 * h + 1) * (s * s ^ (2 * h))) := by rw [hss]
        _ = ((2 * h + 1 : ℕ) : ℝ) * (sn ^ (2 * h + 1) * s ^ (2 * h + 1)) := by
            rw [← pow_succ' s (2 * h)]
    exact le_of_eq hℓ_eq
  -- 3. `.llPartial` branch: `≤ (sn * s)^r`.
  have h_llPartial : (∑ b : Fin r, ∑ kA : Fin (4 * q), ∑ kB : Fin (4 * q),
      sharpOddWeight (n := n) (h := h) (ℓ := ℓ) (q := q) (.llPartial b kA kB)) ≤
      sn ^ r * s ^ r := by
    simp only [sharpOddWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_b : (∑ b : Fin r, (4 * q : ℕ) * ((4 * q : ℕ) * (s ^ (2 * h) * sn ^ b.val))) ≤
        (r : ℝ) * (16 * (q : ℝ) ^ 2) * s ^ (2 * h) * sn ^ (2 * h) := by
      have h1 : ∀ b : Fin r, (4 * q : ℕ) * ((4 * q : ℕ) * (s ^ (2 * h) * sn ^ b.val)) ≤
          (16 * (q : ℝ) ^ 2) * s ^ (2 * h) * sn ^ (2 * h) := by
        intro b
        have hb : b.val ≤ 2 * h := by have := b.isLt; omega
        have hpow : sn ^ b.val ≤ sn ^ (2 * h) := pow_le_pow_right₀ hsn_ge1 hb
        have h16 : ((4 * q : ℕ) : ℝ) * ((4 * q : ℕ) : ℝ) = 16 * (q : ℝ) ^ 2 := by push_cast; ring
        calc ((4 * q : ℕ) : ℝ) * (((4 * q : ℕ) : ℝ) * (s ^ (2 * h) * sn ^ b.val))
            = (16 * (q : ℝ) ^ 2) * s ^ (2 * h) * sn ^ b.val := by rw [← mul_assoc, h16]; ring
          _ ≤ (16 * (q : ℝ) ^ 2) * s ^ (2 * h) * sn ^ (2 * h) := by gcongr
      calc ∑ b : Fin r, ((4 * q : ℕ) : ℝ) * (((4 * q : ℕ) : ℝ) * (s ^ (2 * h) * sn ^ b.val))
          ≤ ∑ _b : Fin r, (16 * (q : ℝ) ^ 2) * s ^ (2 * h) * sn ^ (2 * h) :=
            Finset.sum_le_sum fun b _ ↦ h1 b
        _ = (r : ℝ) * (16 * (q : ℝ) ^ 2) * s ^ (2 * h) * sn ^ (2 * h) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hcoeff : (r : ℝ) * (16 * (q : ℝ) ^ 2) ≤ sn := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
      have hr2 : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
      have h1 : (r : ℝ) * (16 * (q : ℝ) ^ 2) ≤ 16 * (r : ℝ) ^ 2 * (q : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hr2 (show 0 ≤ 16 * (q : ℝ) ^ 2 by positivity)
        linarith
      exact h1.trans hqr
    calc ∑ b : Fin r, ((4 * q : ℕ) : ℝ) * (((4 * q : ℕ) : ℝ) * (s ^ (2 * h) * sn ^ b.val))
        ≤ (r : ℝ) * (16 * (q : ℝ) ^ 2) * s ^ (2 * h) * sn ^ (2 * h) := hsum_b
      _ ≤ sn * s ^ (2 * h) * sn ^ (2 * h) := by gcongr
      _ = sn ^ r * s ^ (2 * h) := by dsimp only [r]; rw [pow_succ']; ring
      _ ≤ sn ^ r * (s ^ (2 * h) * s) := by
          gcongr; exact le_mul_of_one_le_right (by positivity) hs_ge1
      _ = sn ^ r * s ^ r := by dsimp only [r]; rw [← pow_succ s (2 * h)]
  -- 4 & 5. `.fl` and `.lf` branches: each `≤ 2^h * (sn * s)^r`.
  have h_fl := sharpOddWeight_fl_le hh hℓ hn hq hqr
  have h_lf : (∑ b : Fin (h + 1), ∑ kA : Fin (4 * q), ∑ pos : Fin r,
      ∑ uB : Fin (ℓ.choose h), ∑ cB : Fin h → Fin n ⊕ Fin (2 * q * r),
        sharpOddWeight (.lf b kA pos uB cB)) ≤
      ((2 ^ h : ℕ) : ℝ) * (sn ^ r * s ^ r) := by
    have hsame : (∑ b : Fin (h + 1), ∑ kA : Fin (4 * q), ∑ pos : Fin r,
        ∑ uB : Fin (ℓ.choose h), ∑ cB : Fin h → Fin n ⊕ Fin (2 * q * r),
          sharpOddWeight (.lf b kA pos uB cB)) =
        ∑ b : Fin (h + 1), ∑ uA : Fin (ℓ.choose h),
          ∑ cA : Fin h → Fin n ⊕ Fin (2 * q * r), ∑ kB : Fin (4 * q), ∑ pos : Fin r,
            sharpOddWeight (.fl b uA cA kB pos) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [sharpOddWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp_rw [← Finset.mul_sum]
      ring
    rw [hsame]
    exact h_fl
  -- 6 & 7. `.fh` and `.hf` branches: each `≤ 2^h * (sn * s)^r`.
  have h_fh := sharpOddWeight_fh_le hh hℓ hn hq hqr
  have h_hf : (∑ kA : Fin (4 * q), ∑ pos : Fin r, ∑ uB : Fin (ℓ.choose h),
      ∑ cB : Fin h → Fin n ⊕ Fin (2 * q * r), sharpOddWeight (.hf kA pos uB cB)) ≤
      ((2 ^ h : ℕ) : ℝ) * (sn ^ r * s ^ r) := by
    have hsame : (∑ kA : Fin (4 * q), ∑ pos : Fin r, ∑ uB : Fin (ℓ.choose h),
        ∑ cB : Fin h → Fin n ⊕ Fin (2 * q * r), sharpOddWeight (.hf kA pos uB cB)) =
        ∑ uA : Fin (ℓ.choose h), ∑ cA : Fin h → Fin n ⊕ Fin (2 * q * r),
          ∑ kB : Fin (4 * q), ∑ pos : Fin r, sharpOddWeight (.fh uA cA kB pos) := by
      simp only [sharpOddWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp_rw [← Finset.mul_sum]
      ring
    rw [hsame]
    exact h_fh
  -- 8 & 9. `.lh` and `.hl` branches: each `≤ (sn * s)^r`.
  have h_lh := sharpOddWeight_lh_le hh hℓ hn hq hqr
  have h_hl : (∑ b : Fin (h + 1), ∑ kA : Fin (4 * q), ∑ kB : Fin (4 * q),
      sharpOddWeight (n := n) (h := h) (ℓ := ℓ) (q := q) (.hl b kA kB)) ≤ sn ^ r * s ^ r := by
    simpa [sharpOddWeight] using h_lh
  -- 10. `.hh` branch: `≤ (sn * s)^r`.
  have h_hh : (∑ kA : Fin (4 * q), ∑ kB : Fin (4 * q),
      sharpOddWeight (n := n) (h := h) (ℓ := ℓ) (q := q) (.hh kA kB)) ≤
      sn ^ r * s ^ r := by
    simp only [sharpOddWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hr4 : (4 : ℝ) ≤ (r : ℝ) ^ 4 := by
      have hr3' : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
      have h9 : (9 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h1 : ((4 * q : ℕ) : ℝ) * (((4 * q : ℕ) : ℝ) * (8 * (q : ℝ)) ^ 2) ≤
        (16 * (r : ℝ) ^ 2 * (q : ℝ) ^ 2) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hr4 (show 0 ≤ 256 * (q : ℝ) ^ 4 by positivity)
      push_cast; linarith
    have h2 : (16 * (r : ℝ) ^ 2 * (q : ℝ) ^ 2) ^ 2 ≤ sn ^ 2 :=
      pow_le_pow_left₀ (by positivity) hqr 2
    have h3 : sn ^ 2 ≤ sn ^ r := pow_le_pow_right₀ hsn_ge1 (by omega)
    have h4 : sn ^ r ≤ sn ^ r * s ^ r :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hs_ge1)
    linarith
  rw [htarget]
  dsimp only [r, s, sn] at h_ff h_llFull h_llPartial h_fl h_lf h_fh h_hf h_lh h_hl h_hh ⊢
  push_cast at h_ff h_llFull h_fl h_lf h_fh h_hf ⊢
  linarith

end SharpOddTraceBound

end Papers.arxiv_2510_03061
