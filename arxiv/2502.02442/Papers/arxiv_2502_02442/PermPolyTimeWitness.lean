module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Orzel, Srikanth Srinivasan, Sébastien
   Tavenas, Amir Yehudayoff, "The Algebraic Cost of a Boolean Sum", arXiv:2502.02442,
   https://arxiv.org/abs/2502.02442. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.Permanent
public import Papers.arxiv_2502_02442.SharpPHardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Papers.arxiv_2502_02442.PermGadget
import Papers.arxiv_2502_02442.PermPolyTimeReduce
import Papers.arxiv_2502_02442.PermPolyTimeSim
import Papers.arxiv_2502_02442.PermUpperBound

/-!
# Polynomial-Time Witness for the Permanent Family and #P-Hardness Corollary

Constructs the polynomial-time size-`≤ 2` Boolean-sum elimination step `permElimStep` (Property 3,
additive index cost `3`) for `permFamily ℚ`, combines it with `permSimFormula` (Property 1) and
`permReduceSum` (Property 2) into an unconditional, non-degenerate joint witness
`permFamily_rat_polyTimeThreeProperties : PolyTimeThreeProperties (permFamily ℚ) 2`, and derives
Valiant's `#P`-hardness of the rational permanent directly from Theorem 1
(`sharpPMetricHard_of_polyTime_three_properties`).

## Main definitions

* `Papers.arxiv_2502_02442.permElimStep`: polynomial-time simple scaled projection eliminating
  one size-`≤ 2` Boolean sum from `perm_n` using `perm_{n+3}`.

## Main results

* `Papers.arxiv_2502_02442.permFamily_rat_polyTimeThreeProperties`: unconditional joint witness
  of `PolyTimeThreeProperties (permFamily ℚ) 2`.
* `Papers.arxiv_2502_02442.permFamily_rat_sharpPMetricHard`: `#P`-hardness of evaluating
  `permFamily ℚ` under polynomial-time metric reductions.
-/

public section

namespace Papers.arxiv_2502_02442

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic Cslib.Complexity MvPolynomial Matrix Finset
open Turing.MultiTapeTM

/-! ### Piece 3: Polynomial-time elimination of size-`≤ 2` Boolean sums (`cost = 3`) -/

section Piece3ElimStep

/-- Entry of the `3 × 3` gadget block `U` at `half = 1/2`. -/
private def gadgetUEntry (r c : ℕ) : ℚ :=
  if r == 0 then 1
  else if r == 1 then
    if c == 0 then 1 else if c == 1 then 0 else -1
  else
    if c == 0 then -(2 : ℚ)⁻¹ else if c == 1 then (2 : ℚ)⁻¹ else 3 * (2 : ℚ)⁻¹

/-- Entry of the `(n + 3) × (n + 3)` identity-padded substitution matrix at flat index `idx`,
setting entries `p` (if `useP`) and `q` (if `useQ`) in the bottom-right `n × n` block to `1/2`. -/
private def pad3Entry (n p q : ℕ) (useP useQ : Bool) (idx : ℕ) : ℕ ⊕ ℚ :=
  let d := n + 3
  let r := idx / d
  let c := idx % d
  if decide (r < 3) && decide (c < 3) then
    .inr (if r == c then 1 else 0)
  else if decide (3 ≤ r) && decide (3 ≤ c) then
    let k := (r - 3) * n + (c - 3)
    if (useP && (k == p)) || (useQ && (k == q)) then .inr (2 : ℚ)⁻¹ else .inl k
  else .inr 0

/-- Entry of the `(n + 3) × (n + 3)` two-entry permanent gadget substitution matrix at flat index
`idx`, eliminating independent entries `(r0, c0)` and `(r1, c1)` (`c0 ≠ c1`). -/
private def gadgetElimEntry (n r0 c0 r1 c1 idx : ℕ) : ℕ ⊕ ℚ :=
  let d := n + 3
  let r := idx / d
  let c := idx % d
  if decide (r < 3) && decide (c < 3) then
    .inr (gadgetUEntry r c)
  else if decide (r < 3) && decide (3 ≤ c) then
    .inr (if ((r == 1) && (c - 3 == c0)) || ((r == 2) && (c - 3 == c1)) then 1 else 0)
  else if decide (3 ≤ r) && decide (c < 3) then
    .inr (if ((r - 3 == r0) && (c == 1)) || ((r - 3 == r1) && (c == 2)) then 1 else 0)
  else
    let lr := r - 3
    let lc := c - 3
    if ((lr == r0) && (lc == c0)) || ((lr == r1) && (lc == c1)) then .inr 0
    else .inl (lr * n + lc)

/-- Polynomial-time simple scaled projection eliminating a size-`≤ 2` Boolean sum from `perm_n`
at additive index cost `3`. -/
def permElimStep (inp : ℕ × List ℕ) : ℚ × SubstCode :=
  let n := inp.1
  let S := inp.2
  let d := n + 3
  if S.length == 0 then
    (2, (List.range (d * d)).map (pad3Entry n 0 0 false false))
  else if S.length == 1 then
    let p := S.getD 0 0
    (2, (List.range (d * d)).map (pad3Entry n p 0 true false))
  else
    let p := S.getD 0 0
    let q := S.getD 1 0
    if p % n == q % n then
      (2, (List.range (d * d)).map (pad3Entry n p q true true))
    else
      (1, (List.range (d * d)).map (gadgetElimEntry n (p / n) (p % n) (q / n) (q % n)))

private theorem valid_and_simple_pad3 (n p q : ℕ) (useP useQ : Bool) :
    let ρ := (List.range ((n + 3) * (n + 3))).map (pad3Entry n p q useP useQ)
    ValidSubst ((n + 3) * (n + 3)) (n * n) ρ ∧
      IsSimpleMap (substOfList (m := (n + 3) * (n + 3)) (n := n * n) ρ) := by
  have hd_pos : 0 < n + 3 := by omega
  let ρ := (List.range ((n + 3) * (n + 3))).map (pad3Entry n p q useP useQ)
  have hvalid : ValidSubst ((n + 3) * (n + 3)) (n * n) ρ := by
    refine ⟨by simp [ρ], fun v hv => ?_⟩
    obtain ⟨idx, hidx_mem, hidx⟩ := List.mem_map.1 hv
    have hidx_lt : idx < (n + 3) * (n + 3) := List.mem_range.1 hidx_mem
    have hr_lt : idx / (n + 3) < n + 3 := (Nat.div_lt_iff_lt_mul hd_pos).2 hidx_lt
    have hc_lt : idx % (n + 3) < n + 3 := Nat.mod_lt idx hd_pos
    unfold pad3Entry at hidx
    dsimp only at hidx
    split_ifs at hidx with h1 h2 h3
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    have hveq : (idx / (n + 3) - 3) * n + (idx % (n + 3) - 3) = v := Sum.inl.inj hidx
    have hr3 : idx / (n + 3) - 3 < n := by omega
    have hc3 : idx % (n + 3) - 3 < n := by omega
    nlinarith
  refine ⟨hvalid, fun v j₁ j₂ h1 h2 => ?_⟩
  let r₁ := (finProdFinEquiv.symm j₁).1
  let c₁ := (finProdFinEquiv.symm j₁).2
  let r₂ := (finProdFinEquiv.symm j₂).1
  let c₂ := (finProdFinEquiv.symm j₂).2
  have hj1 : j₁ = finProdFinEquiv (r₁, c₁) := (Equiv.apply_symm_apply finProdFinEquiv j₁).symm
  have hj2 : j₂ = finProdFinEquiv (r₂, c₂) := (Equiv.apply_symm_apply finProdFinEquiv j₂).symm
  have extract (r c : Fin (n + 3))
      (heq : substOfList (m := (n + 3) * (n + 3)) (n := n * n) ρ (finProdFinEquiv (r, c)) =
        .inl v) :
      3 ≤ r.1 ∧ 3 ≤ c.1 ∧ (r.1 - 3) * n + (c.1 - 3) = v.1 := by
    dsimp only [ρ] at heq
    rw [substOfList_of_range] at heq
    have hdiv : (r.1 * (n + 3) + c.1) / (n + 3) = r.1 := by
      rw [Nat.mul_comm r.1 (n + 3), Nat.mul_add_div hd_pos, Nat.div_eq_of_lt c.2, add_zero]
    have hmod : (r.1 * (n + 3) + c.1) % (n + 3) = c.1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.2]
    unfold pad3Entry at heq
    dsimp only at heq
    rw [hdiv, hmod] at heq
    split_ifs at heq with h1' h2' h3'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2'
    dsimp only at heq
    split_ifs at heq with hlt
    exact ⟨h2'.1, h2'.2, congrArg Fin.val (Sum.inl.inj heq)⟩
  rw [hj1] at h1; rw [hj2] at h2
  obtain ⟨hr1, hc1, hk1⟩ := extract r₁ c₁ h1
  obtain ⟨hr2, hc2, hk2⟩ := extract r₂ c₂ h2
  have hn_pos : 0 < n := by
    by_contra h0; have hn0 : n = 0 := by omega
    exact Nat.not_lt_zero v.1 (by simpa [hn0] using v.2)
  have hc1_lt : c₁.1 - 3 < n := by omega
  have hc2_lt : c₂.1 - 3 < n := by omega
  have hr_eq : r₁.1 - 3 = r₂.1 - 3 := by
    have ha : ((r₁.1 - 3) * n + (c₁.1 - 3)) / n = r₁.1 - 3 := by
      rw [Nat.mul_comm (r₁.1 - 3) n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hc1_lt, add_zero]
    have hb : ((r₂.1 - 3) * n + (c₂.1 - 3)) / n = r₂.1 - 3 := by
      rw [Nat.mul_comm (r₂.1 - 3) n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hc2_lt, add_zero]
    rw [← ha, ← hb, hk1, hk2]
  have hc_eq : c₁.1 - 3 = c₂.1 - 3 := by
    have ha : ((r₁.1 - 3) * n + (c₁.1 - 3)) % n = c₁.1 - 3 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc1_lt]
    have hb : ((r₂.1 - 3) * n + (c₂.1 - 3)) % n = c₂.1 - 3 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc2_lt]
    rw [← ha, ← hb, hk1, hk2]
  have hr : r₁ = r₂ := Fin.ext (by omega)
  have hc : c₁ = c₂ := Fin.ext (by omega)
  rw [hj1, hj2, hr, hc]

private theorem permanent_pad3 (n p q : ℕ) (useP useQ : Bool)
    (S : Finset (Fin (n * n)))
    (hS : ∀ k : Fin (n * n), k ∈ S ↔ (useP && (k.1 == p)) || (useQ && (k.1 == q)) = true) :
    projection
        (substOfList (m := (n + 3) * (n + 3)) (n := n * n)
          ((List.range ((n + 3) * (n + 3))).map (pad3Entry n p q useP useQ)))
        (genericMatrix ℚ (n + 3)).permanent =
      projection (substSetConst S (2 : ℚ)⁻¹) (genericMatrix ℚ n).permanent := by
  let d := n + 3
  have hd_pos : 0 < d := by omega
  let e : Fin 3 ⊕ Fin n ≃ Fin (n + 3) := finSumFinEquiv.trans (finCongr (by omega))
  rw [AlgHom.map_permanent, AlgHom.map_permanent, ← Matrix.permanent_submatrix_equiv_equiv e e]
  have hblk :
      ((genericMatrix ℚ (n + 3)).map
          (projection (substOfList (m := (n + 3) * (n + 3)) (n := n * n)
            ((List.range ((n + 3) * (n + 3))).map (pad3Entry n p q useP useQ))))).submatrix e e =
        Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) _) 0 0
          ((genericMatrix ℚ n).map (projection (substSetConst S (2 : ℚ)⁻¹))) := by
    refine Matrix.ext fun x y => ?_
    have hentry (r c : Fin (n + 3)) :
        ((genericMatrix ℚ (n + 3)).map
            (projection (substOfList (m := (n + 3) * (n + 3)) (n := n * n)
              ((List.range ((n + 3) * (n + 3))).map (pad3Entry n p q useP useQ))))) r c =
          match pad3Entry n p q useP useQ (r.1 * (n + 3) + c.1) with
          | .inl v => if h : v < n * n then X ⟨v, h⟩ else C 0
          | .inr a => C a := by
      rw [entry_of_matrix_map_proj, substOfList_of_range]
      cases pad3Entry n p q useP useQ (r.1 * (n + 3) + c.1) with
      | inl v => by_cases hv : v < n * n <;> simp [hv]
      | inr a => simp
    have hdiv (r c : Fin (n + 3)) : (r.1 * (n + 3) + c.1) / (n + 3) = r.1 := by
      rw [Nat.mul_comm r.1 (n + 3), Nat.mul_add_div hd_pos, Nat.div_eq_of_lt c.2, add_zero]
    have hmod (r c : Fin (n + 3)) : (r.1 * (n + 3) + c.1) % (n + 3) = c.1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.2]
    rcases x with i | i <;> rcases y with j | j
    · simp only [Matrix.submatrix_apply, hentry, e, Equiv.trans_apply, finSumFinEquiv_apply_left,
        finCongr_apply, Fin.val_cast, Fin.val_castAdd, Matrix.fromBlocks_apply₁₁]
      unfold pad3Entry; dsimp only
      have hdiv' : (i.1 * (n + 3) + j.1) / (n + 3) = i.1 := by
        rw [Nat.mul_comm i.1 (n + 3), Nat.mul_add_div hd_pos,
          Nat.div_eq_of_lt (by omega : j.1 < n + 3), add_zero]
      have hmod' : (i.1 * (n + 3) + j.1) % (n + 3) = j.1 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : j.1 < n + 3)]
      rw [hdiv', hmod']
      simp only [i.2, j.2, decide_true, Bool.and_self, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        simp [hij, hne]
    · simp only [Matrix.submatrix_apply, hentry, e, Equiv.trans_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      unfold pad3Entry; dsimp only
      have hdiv' : (i.1 * (n + 3) + (3 + j.1)) / (n + 3) = i.1 := by
        rw [Nat.mul_comm i.1 (n + 3), Nat.mul_add_div hd_pos,
          Nat.div_eq_of_lt (by omega : 3 + j.1 < n + 3), add_zero]
      have hmod' : (i.1 * (n + 3) + (3 + j.1)) % (n + 3) = 3 + j.1 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 3 + j.1 < n + 3)]
      rw [hdiv', hmod']
      have hnot1 : ¬ (3 + j.1 < 3) := by omega
      have hnot2 : ¬ (3 ≤ i.1) := by omega
      simp [hnot1, hnot2]
    · simp only [Matrix.submatrix_apply, hentry, e, Equiv.trans_apply, finSumFinEquiv_apply_right,
        finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      unfold pad3Entry; dsimp only
      have hdiv' : ((3 + i.1) * (n + 3) + j.1) / (n + 3) = 3 + i.1 := by
        rw [Nat.mul_comm (3 + i.1) (n + 3), Nat.mul_add_div hd_pos,
          Nat.div_eq_of_lt (by omega : j.1 < n + 3), add_zero]
      have hmod' : ((3 + i.1) * (n + 3) + j.1) % (n + 3) = j.1 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : j.1 < n + 3)]
      rw [hdiv', hmod']
      have hnot1 : ¬ (3 + i.1 < 3) := by omega
      have hnot2 : ¬ (3 ≤ j.1) := by omega
      simp [hnot1, hnot2]
    · simp only [Matrix.submatrix_apply, hentry, e, Equiv.trans_apply, finSumFinEquiv_apply_right,
        finCongr_apply, Fin.val_cast, Fin.val_natAdd, Matrix.fromBlocks_apply₂₂]
      simp only [Matrix.map_apply, genericMatrix, Matrix.of_apply, projection_X]
      unfold pad3Entry; dsimp only
      have hdiv' : ((3 + i.1) * (n + 3) + (3 + j.1)) / (n + 3) = 3 + i.1 := by
        rw [Nat.mul_comm (3 + i.1) (n + 3), Nat.mul_add_div hd_pos,
          Nat.div_eq_of_lt (by omega : 3 + j.1 < n + 3), add_zero]
      have hmod' : ((3 + i.1) * (n + 3) + (3 + j.1)) % (n + 3) = 3 + j.1 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 3 + j.1 < n + 3)]
      rw [hdiv', hmod']
      have hnot1 : ¬ (3 + i.1 < 3) := by omega
      have hle1 : 3 ≤ 3 + i.1 := by omega
      have hle2 : 3 ≤ 3 + j.1 := by omega
      have hsub1 : 3 + i.1 - 3 = i.1 := by omega
      have hsub2 : 3 + j.1 - 3 = j.1 := by omega
      simp only [hnot1, hle1, hle2, hsub1, hsub2, decide_false, decide_true, Bool.false_and,
        Bool.and_self, Bool.false_eq_true, ↓reduceIte]
      have hk_val : (finProdFinEquiv (i, j)).1 = i.1 * n + j.1 := by
        dsimp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
        rw [Nat.add_comm, Nat.mul_comm]
      by_cases hmem : finProdFinEquiv (i, j) ∈ S
      · have hcond : ((useP && (i.1 * n + j.1 == p)) || (useQ && (i.1 * n + j.1 == q))) = true :=
          hk_val ▸ (hS (finProdFinEquiv (i, j))).1 hmem
        simp [hcond, substSetConst_apply_mem hmem]
      · have hcond :
            ((useP && (i.1 * n + j.1 == p)) || (useQ && (i.1 * n + j.1 == q))) = false := by
          rw [Bool.eq_false_iff]; intro ht
          exact hmem ((hS (finProdFinEquiv (i, j))).2 (hk_val.symm ▸ ht))
        have hlt : i.1 * n + j.1 < n * n := hk_val ▸ (finProdFinEquiv (i, j)).2
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte,
          substSetConst_apply_notMem hmem, Sum.elim_inl]
        congr 1
        exact Fin.ext hk_val.symm
  rw [hblk, Matrix.permanent_fromBlocks_zero₂₁, Matrix.permanent_one, one_mul]

private theorem valid_and_simple_gadget (n r0 c0 r1 c1 : ℕ) :
    let ρ := (List.range ((n + 3) * (n + 3))).map (gadgetElimEntry n r0 c0 r1 c1)
    ValidSubst ((n + 3) * (n + 3)) (n * n) ρ ∧
      IsSimpleMap (substOfList (m := (n + 3) * (n + 3)) (n := n * n) ρ) := by
  have hd_pos : 0 < n + 3 := by omega
  let ρ := (List.range ((n + 3) * (n + 3))).map (gadgetElimEntry n r0 c0 r1 c1)
  have hvalid : ValidSubst ((n + 3) * (n + 3)) (n * n) ρ := by
    refine ⟨by simp [ρ], fun v hv => ?_⟩
    obtain ⟨idx, hidx_mem, hidx⟩ := List.mem_map.1 hv
    have hidx_lt : idx < (n + 3) * (n + 3) := List.mem_range.1 hidx_mem
    have hr_lt : idx / (n + 3) < n + 3 := (Nat.div_lt_iff_lt_mul hd_pos).2 hidx_lt
    have hc_lt : idx % (n + 3) < n + 3 := Nat.mod_lt idx hd_pos
    unfold gadgetElimEntry at hidx
    dsimp only at hidx
    split_ifs at hidx with h1 h2 h3 h4
    have hr3 : 3 ≤ idx / (n + 3) := by
      by_contra hlt; have hlt' : idx / (n + 3) < 3 := by omega
      by_cases hc : idx % (n + 3) < 3
      · exact h1 (by simp [hlt', hc])
      · exact h2 (by simp [hlt', show 3 ≤ idx % (n + 3) by omega])
    have hc3 : 3 ≤ idx % (n + 3) := by
      by_contra hlt; have hlt' : idx % (n + 3) < 3 := by omega
      exact h3 (by simp [hr3, hlt'])
    have hveq : (idx / (n + 3) - 3) * n + (idx % (n + 3) - 3) = v := Sum.inl.inj hidx
    have hr_sub : idx / (n + 3) - 3 < n := by omega
    have hc_sub : idx % (n + 3) - 3 < n := by omega
    nlinarith
  refine ⟨hvalid, fun v j₁ j₂ h1 h2 => ?_⟩
  let r₁ := (finProdFinEquiv.symm j₁).1
  let c₁ := (finProdFinEquiv.symm j₁).2
  let r₂ := (finProdFinEquiv.symm j₂).1
  let c₂ := (finProdFinEquiv.symm j₂).2
  have hj1 : j₁ = finProdFinEquiv (r₁, c₁) := (Equiv.apply_symm_apply finProdFinEquiv j₁).symm
  have hj2 : j₂ = finProdFinEquiv (r₂, c₂) := (Equiv.apply_symm_apply finProdFinEquiv j₂).symm
  have extract (r c : Fin (n + 3))
      (heq : substOfList (m := (n + 3) * (n + 3)) (n := n * n) ρ (finProdFinEquiv (r, c)) =
        .inl v) :
      3 ≤ r.1 ∧ 3 ≤ c.1 ∧ (r.1 - 3) * n + (c.1 - 3) = v.1 := by
    dsimp only [ρ] at heq
    rw [substOfList_of_range] at heq
    have hdiv : (r.1 * (n + 3) + c.1) / (n + 3) = r.1 := by
      rw [Nat.mul_comm r.1 (n + 3), Nat.mul_add_div hd_pos, Nat.div_eq_of_lt c.2, add_zero]
    have hmod : (r.1 * (n + 3) + c.1) % (n + 3) = c.1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.2]
    unfold gadgetElimEntry at heq
    dsimp only at heq
    rw [hdiv, hmod] at heq
    split_ifs at heq with h1' h2' h3' h4'
    have hr3 : 3 ≤ r.1 := by
      by_contra hlt; have hlt' : r.1 < 3 := by omega
      by_cases hc : c.1 < 3
      · exact h1' (by simp [hlt', hc])
      · exact h2' (by simp [hlt', show 3 ≤ c.1 by omega])
    have hc3 : 3 ≤ c.1 := by
      by_contra hlt; have hlt' : c.1 < 3 := by omega
      exact h3' (by simp [hr3, hlt'])
    dsimp only at heq
    split_ifs at heq with hlt
    exact ⟨hr3, hc3, congrArg Fin.val (Sum.inl.inj heq)⟩
  rw [hj1] at h1; rw [hj2] at h2
  obtain ⟨hr1, hc1, hk1⟩ := extract r₁ c₁ h1
  obtain ⟨hr2, hc2, hk2⟩ := extract r₂ c₂ h2
  have hn_pos : 0 < n := by
    by_contra h0; have hn0 : n = 0 := by omega
    exact Nat.not_lt_zero v.1 (by simpa [hn0] using v.2)
  have hc1_lt : c₁.1 - 3 < n := by omega
  have hc2_lt : c₂.1 - 3 < n := by omega
  have hr_eq : r₁.1 - 3 = r₂.1 - 3 := by
    have ha : ((r₁.1 - 3) * n + (c₁.1 - 3)) / n = r₁.1 - 3 := by
      rw [Nat.mul_comm (r₁.1 - 3) n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hc1_lt, add_zero]
    have hb : ((r₂.1 - 3) * n + (c₂.1 - 3)) / n = r₂.1 - 3 := by
      rw [Nat.mul_comm (r₂.1 - 3) n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hc2_lt, add_zero]
    rw [← ha, ← hb, hk1, hk2]
  have hc_eq : c₁.1 - 3 = c₂.1 - 3 := by
    have ha : ((r₁.1 - 3) * n + (c₁.1 - 3)) % n = c₁.1 - 3 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc1_lt]
    have hb : ((r₂.1 - 3) * n + (c₂.1 - 3)) % n = c₂.1 - 3 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc2_lt]
    rw [← ha, ← hb, hk1, hk2]
  have hr : r₁ = r₂ := Fin.ext (by omega)
  have hc : c₁ = c₂ := Fin.ext (by omega)
  rw [hj1, hj2, hr, hc]

private theorem permElimStep_spec_aux (n : ℕ) (S : List ℕ)
    (hlt : ∀ v ∈ S, v < n * n) (hlen : S.length ≤ 2) :
    let res := permElimStep (n, S)
    res.1 ≠ 0 ∧ ValidSubst ((n + 3) * (n + 3)) (n * n) res.2 ∧
      IsSimpleMap (substOfList (m := (n + 3) * (n + 3)) (n := n * n) res.2) ∧
      boolSumOn (finsetOfList (n * n) S) (genericMatrix ℚ n).permanent =
        C res.1 * projection (substOfList res.2) (genericMatrix ℚ (n + 3)).permanent := by
  dsimp only [permElimStep]
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  cases S with
  | nil =>
    simp only [List.length_nil, beq_self_eq_true, ↓reduceIte]
    obtain ⟨hval, hsimp⟩ := valid_and_simple_pad3 n 0 0 false false
    refine ⟨h2ne, hval, hsimp, ?_⟩
    have hfin : finsetOfList (n * n) [] = ∅ := by ext x; simp [mem_finsetOfList]
    rw [hfin, boolSumOn_empty, permanent_pad3 n 0 0 false false ∅ (by simp)]
    have hsub0 : substSetConst (∅ : Finset (Fin (n * n))) (2 : ℚ)⁻¹ = Sum.inl := by
      funext k; exact substSetConst_apply_notMem (Finset.notMem_empty k) _
    rw [hsub0, projection_inl, AlgHom.id_apply]
  | cons p rest =>
    cases rest with
    | nil =>
      simp only [List.length_singleton, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte,
        List.getD_cons_zero]
      obtain ⟨hval, hsimp⟩ := valid_and_simple_pad3 n p 0 true false
      refine ⟨h2ne, hval, hsimp, ?_⟩
      have hp : p < n * n := hlt p (List.mem_cons_self ..)
      have hfin : finsetOfList (n * n) [p] = {⟨p, hp⟩} := by
        ext x; simp [mem_finsetOfList, Fin.ext_iff]
      rw [hfin, permanent_pad3 n p 0 true false {⟨p, hp⟩} (by intro k; simp [Fin.ext_iff])]
      exact boolSumOn_singleton_perm h2ne n ⟨p, hp⟩
    | cons q tail =>
      have htail : tail = [] := by
        have : tail.length = 0 := by simp only [List.length_cons] at hlen; omega
        exact List.eq_nil_of_length_eq_zero this
      subst htail
      have hlen2 : ([p, q] : List ℕ).length = 2 := rfl
      simp only [hlen2, beq_iff_eq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
        List.getD_cons_zero, List.getD_cons_succ]
      have hp : p < n * n := hlt p (List.mem_cons_self ..)
      have hq : q < n * n := hlt q (List.mem_cons_of_mem p (List.mem_cons_self ..))
      have hn_pos : 0 < n := by
        by_contra h0; have hn0 : n = 0 := by omega
        rw [hn0, zero_mul] at hp; exact Nat.not_lt_zero _ hp
      let r0 : Fin n := ⟨p / n, (Nat.div_lt_iff_lt_mul hn_pos).2 hp⟩
      let c0 : Fin n := ⟨p % n, Nat.mod_lt p hn_pos⟩
      let r1 : Fin n := ⟨q / n, (Nat.div_lt_iff_lt_mul hn_pos).2 hq⟩
      let c1 : Fin n := ⟨q % n, Nat.mod_lt q hn_pos⟩
      have hp_eq : finProdFinEquiv (r0, c0) = ⟨p, hp⟩ := by
        apply Fin.ext
        dsimp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, r0, c0]
        have := Nat.div_add_mod p n; omega
      have hq_eq : finProdFinEquiv (r1, c1) = ⟨q, hq⟩ := by
        apply Fin.ext
        dsimp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, r1, c1]
        have := Nat.div_add_mod q n; omega
      have hfin : finsetOfList (n * n) [p, q] =
          {finProdFinEquiv (r0, c0), finProdFinEquiv (r1, c1)} := by
        ext x
        simp only [mem_finsetOfList, List.mem_cons, List.not_mem_nil, or_false,
          Finset.mem_insert, Finset.mem_singleton, hp_eq, hq_eq, Fin.ext_iff]
      by_cases hcol : p % n = q % n
      · simp only [hcol, ↓reduceIte]
        obtain ⟨hval, hsimp⟩ := valid_and_simple_pad3 n p q true true
        refine ⟨h2ne, hval, hsimp, ?_⟩
        have hc_eq : c1 = c0 := Fin.ext hcol.symm
        have h1 : finProdFinEquiv (r0, c0) = ⟨p, hp⟩ := hp_eq
        have h2 : finProdFinEquiv (r1, c0) = ⟨q, hq⟩ := by rw [← hc_eq]; exact hq_eq
        rw [hfin, hc_eq, permanent_pad3 n p q true true
          {finProdFinEquiv (r0, c0), finProdFinEquiv (r1, c0)}]
        · exact boolSumSameColPerm_eq_permanent h2ne r0 r1 c0
        · intro k
          simp only [Finset.mem_insert, Finset.mem_singleton, h1, h2, Fin.ext_iff,
            Bool.true_and, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      · simp only [hcol, ↓reduceIte]
        obtain ⟨hval, hsimp⟩ := valid_and_simple_gadget n (p / n) (p % n) (q / n) (q % n)
        refine ⟨one_ne_zero, hval, hsimp, ?_⟩
        rw [map_one, one_mul, hfin]
        have hc_ne : c0 ≠ c1 := fun h => hcol (congrArg Fin.val h)
        let e : Fin 3 ⊕ Fin n ≃ Fin (n + 3) := finSumFinEquiv.trans (finCongr (by omega))
        have hd_pos : 0 < n + 3 := by omega
        rw [AlgHom.map_permanent, ← Matrix.permanent_submatrix_equiv_equiv e e]
        have hmat :
            ((genericMatrix ℚ (n + 3)).map
                (projection (substOfList (m := (n + 3) * (n + 3)) (n := n * n)
                  ((List.range ((n + 3) * (n + 3))).map
                    (gadgetElimEntry n (p / n) (p % n) (q / n) (q % n)))))).submatrix e e =
              permTwoEntryGadgetBlock (C (2 : ℚ)⁻¹) (genericMatrix ℚ n) r0 c0 r1 c1 := by
          refine Matrix.ext fun x y => ?_
          have hentry (r c : Fin (n + 3)) :
              ((genericMatrix ℚ (n + 3)).map
                  (projection (substOfList (m := (n + 3) * (n + 3)) (n := n * n)
                    ((List.range ((n + 3) * (n + 3))).map
                      (gadgetElimEntry n (p / n) (p % n) (q / n) (q % n)))))) r c =
                match gadgetElimEntry n (p / n) (p % n) (q / n) (q % n)
                    (r.1 * (n + 3) + c.1) with
                | .inl v => if h : v < n * n then X ⟨v, h⟩ else C 0
                | .inr a => C a := by
            rw [entry_of_matrix_map_proj, substOfList_of_range]
            cases gadgetElimEntry n (p / n) (p % n) (q / n) (q % n) (r.1 * (n + 3) + c.1) with
            | inl v => by_cases hv : v < n * n <;> simp [hv]
            | inr a => simp
          rcases x with i | i <;> rcases y with j | j
          · simp only [Matrix.submatrix_apply, hentry, e, Equiv.trans_apply,
              finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd,
              permTwoEntryGadgetBlock_inl_inl]
            unfold gadgetElimEntry; dsimp only
            have hdiv' : (i.1 * (n + 3) + j.1) / (n + 3) = i.1 := by
              rw [Nat.mul_comm i.1 (n + 3), Nat.mul_add_div hd_pos,
                Nat.div_eq_of_lt (by omega : j.1 < n + 3), add_zero]
            have hmod' : (i.1 * (n + 3) + j.1) % (n + 3) = j.1 := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : j.1 < n + 3)]
            rw [hdiv', hmod']
            simp only [i.2, j.2, decide_true, Bool.and_self, ↓reduceIte]
            fin_cases i <;> fin_cases j <;>
              simp [gadgetUEntry, permGadgetU_zero, permGadgetU_one_zero, permGadgetU_one_one,
                permGadgetU_one_two, permGadgetU_two_zero, permGadgetU_two_one,
                permGadgetU_two_two, map_ofNat]
          · simp only [Matrix.submatrix_apply, hentry, e, Equiv.trans_apply,
              finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
              Fin.val_castAdd, Fin.val_natAdd, permTwoEntryGadgetBlock_inl_inr]
            unfold gadgetElimEntry; dsimp only
            have hdiv' : (i.1 * (n + 3) + (3 + j.1)) / (n + 3) = i.1 := by
              rw [Nat.mul_comm i.1 (n + 3), Nat.mul_add_div hd_pos,
                Nat.div_eq_of_lt (by omega : 3 + j.1 < n + 3), add_zero]
            have hmod' : (i.1 * (n + 3) + (3 + j.1)) % (n + 3) = 3 + j.1 := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 3 + j.1 < n + 3)]
            rw [hdiv', hmod']
            have hnot : ¬ (3 + j.1 < 3) := by omega
            have hle : 3 ≤ 3 + j.1 := by omega
            have hsub : 3 + j.1 - 3 = j.1 := by omega
            simp only [i.2, hnot, hle, hsub, decide_true, decide_false, Bool.and_false,
              Bool.and_self, Bool.false_eq_true, ↓reduceIte]
            by_cases hcnd : (i = 1 ∧ j = c0) ∨ (i = 2 ∧ j = c1)
            · have hb : (((i.1 == 1) && (j.1 == p % n)) || ((i.1 == 2) && (j.1 == q % n))) =
                  true := by
                rcases hcnd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [c0, c1]
              simp [hcnd, hb]
            · have hb : (((i.1 == 1) && (j.1 == p % n)) || ((i.1 == 2) && (j.1 == q % n))) =
                  false := by
                rw [Bool.eq_false_iff]; intro ht
                simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
                apply hcnd
                rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
                · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
              simp [hcnd, hb]
          · simp only [Matrix.submatrix_apply, hentry, e, Equiv.trans_apply,
              finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
              Fin.val_natAdd, Fin.val_castAdd, permTwoEntryGadgetBlock_inr_inl]
            unfold gadgetElimEntry; dsimp only
            have hdiv' : ((3 + i.1) * (n + 3) + j.1) / (n + 3) = 3 + i.1 := by
              rw [Nat.mul_comm (3 + i.1) (n + 3), Nat.mul_add_div hd_pos,
                Nat.div_eq_of_lt (by omega : j.1 < n + 3), add_zero]
            have hmod' : ((3 + i.1) * (n + 3) + j.1) % (n + 3) = j.1 := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : j.1 < n + 3)]
            rw [hdiv', hmod']
            have hnot : ¬ (3 + i.1 < 3) := by omega
            have hle : 3 ≤ 3 + i.1 := by omega
            have hsub : 3 + i.1 - 3 = i.1 := by omega
            simp only [j.2, hnot, hle, hsub, decide_true, decide_false, Bool.false_and,
              Bool.and_self, Bool.false_eq_true, ↓reduceIte]
            by_cases hcnd : (i = r0 ∧ j = 1) ∨ (i = r1 ∧ j = 2)
            · have hb : (((i.1 == p / n) && (j.1 == 1)) || ((i.1 == q / n) && (j.1 == 2))) =
                  true := by
                rcases hcnd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [r0, r1]
              simp [hcnd, hb]
            · have hb : (((i.1 == p / n) && (j.1 == 1)) || ((i.1 == q / n) && (j.1 == 2))) =
                  false := by
                rw [Bool.eq_false_iff]; intro ht
                simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
                apply hcnd
                rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
                · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
              simp [hcnd, hb]
          · simp only [Matrix.submatrix_apply, hentry, e, Equiv.trans_apply,
              finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
              permTwoEntryGadgetBlock_inr_inr, setTwoEntries_apply]
            dsimp only [genericMatrix, Matrix.of_apply]
            unfold gadgetElimEntry; dsimp only
            have hdiv' : ((3 + i.1) * (n + 3) + (3 + j.1)) / (n + 3) = 3 + i.1 := by
              rw [Nat.mul_comm (3 + i.1) (n + 3), Nat.mul_add_div hd_pos,
                Nat.div_eq_of_lt (by omega : 3 + j.1 < n + 3), add_zero]
            have hmod' : ((3 + i.1) * (n + 3) + (3 + j.1)) % (n + 3) = 3 + j.1 := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 3 + j.1 < n + 3)]
            rw [hdiv', hmod']
            have hnot1 : ¬ (3 + i.1 < 3) := by omega
            have hnot2 : ¬ (3 + j.1 < 3) := by omega
            have hsub1 : 3 + i.1 - 3 = i.1 := by omega
            have hsub2 : 3 + j.1 - 3 = j.1 := by omega
            simp only [hnot1, hnot2, hsub1, hsub2, decide_false, Bool.false_and, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte]
            by_cases hcnd : (i = r0 ∧ j = c0) ∨ (i = r1 ∧ j = c1)
            · have hb : (((i.1 == p / n) && (j.1 == p % n)) ||
                  ((i.1 == q / n) && (j.1 == q % n))) = true := by
                rcases hcnd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [r0, c0, r1, c1]
              simp [hcnd, hb]
            · have hb : (((i.1 == p / n) && (j.1 == p % n)) ||
                  ((i.1 == q / n) && (j.1 == q % n))) = false := by
                rw [Bool.eq_false_iff]; intro ht
                simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
                apply hcnd
                rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
                · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
              have hk_val : (finProdFinEquiv (i, j)).1 = i.1 * n + j.1 := by
                dsimp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
                rw [Nat.add_comm, Nat.mul_comm]
              have hlt' : i.1 * n + j.1 < n * n := hk_val ▸ (finProdFinEquiv (i, j)).2
              simp only [hcnd, hb, Bool.false_eq_true, ↓reduceIte, hlt', ↓reduceDIte]
              congr 1
              exact Fin.ext hk_val.symm
        have hhalf : (2 : MvPolynomial (Fin (n * n)) ℚ) * C (2 : ℚ)⁻¹ = 1 := by
          rw [← map_ofNat C 2, ← MvPolynomial.C_mul, mul_inv_cancel₀ h2ne, map_one]
        rw [hmat, permanent_permTwoEntryGadgetBlock (C (2 : ℚ)⁻¹) hhalf (genericMatrix ℚ n) hc_ne,
          boolSumOn_eq]
        have hset (b : ℚ) :
            projection (substSetConst ({finProdFinEquiv (r0, c0), finProdFinEquiv (r1, c1)} :
              Finset (Fin (n * n))) b) (genericMatrix ℚ n).permanent =
            (setTwoEntries (genericMatrix ℚ n) r0 c0 r1 c1 (C b)).permanent := by
          rw [AlgHom.map_permanent]
          congr 1
          refine Matrix.ext fun i j => ?_
          simp only [Matrix.map_apply, genericMatrix, setTwoEntries_apply, Matrix.of_apply,
            projection_X]
          by_cases hcnd : (i = r0 ∧ j = c0) ∨ (i = r1 ∧ j = c1)
          · have hmem : finProdFinEquiv (i, j) ∈
                ({finProdFinEquiv (r0, c0), finProdFinEquiv (r1, c1)} : Finset (Fin (n * n))) := by
              rcases hcnd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
            simp [hcnd, substSetConst_apply_mem hmem]
          · have hnot : finProdFinEquiv (i, j) ∉
                ({finProdFinEquiv (r0, c0), finProdFinEquiv (r1, c1)} : Finset (Fin (n * n))) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, Equiv.apply_eq_iff_eq,
                Prod.mk.injEq]
              exact hcnd
            simp [hcnd, substSetConst_apply_notMem hnot]
        rw [hset 0, hset 1, map_zero, map_one]

/-- Correctness and simplicity of `permElimStep` on every size-`≤ 2` valid variable set. -/
theorem permElimStep_spec (n : ℕ) (S : List ℕ) (_ : S.Nodup)
    (hlt : ∀ v ∈ S, v < (permFamily ℚ).vars n) (hlen : S.length ≤ 2) :
    let res := permElimStep (n, S)
    res.1 ≠ 0 ∧ ValidSubst ((permFamily ℚ).vars (n + 3)) ((permFamily ℚ).vars n) res.2 ∧
      IsSimpleMap (substOfList (m := (permFamily ℚ).vars (n + 3))
        (n := (permFamily ℚ).vars n) res.2) ∧
      boolSumOn (finsetOfList ((permFamily ℚ).vars n) S) ((permFamily ℚ).poly n) =
        C res.1 * projection (substOfList res.2) ((permFamily ℚ).poly (n + 3)) :=
  permElimStep_spec_aux n S hlt hlen

/-- Polynomial-time certificate for `permElimStep`. -/
theorem computableInPolyTime_permElimStep :
    ComputableInPolyTime permElimStep (encPair encUnary (encList encUnary))
      (encPair encRat encSubst) := by
  let eIn := encPair encUnary (encList encUnary)
  have hn := ComputableInPolyTime.fst encUnary (encList encUnary)
  have hS := ComputableInPolyTime.snd encUnary (encList encUnary)
  have hd := ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 3)
  have hrange : ComputableInPolyTime
      (fun inp : ℕ × List ℕ => List.range ((inp.1 + 3) * (inp.1 + 3)))
      eIn (encList encUnary) :=
    ComputableInPolyTime.unary_range' (ComputableInPolyTime.unary_mul' hd hd)
  have hSlen := (ComputableInPolyTime.length encUnary).comp hS
  have hp := ComputableInPolyTime.listGetDWithInput hS (ComputableInPolyTime.const 0) 0
  have hq := ComputableInPolyTime.listGetDWithInput hS (ComputableInPolyTime.const 1) 0
  obtain ⟨hr0, hc0⟩ := unary_divMod_poly hp hn
  obtain ⟨hr1, hc1⟩ := unary_divMod_poly hq hn
  have hpad (fp fq : ℕ × List ℕ → ℕ) (useP useQ : Bool)
      (hfp : ComputableInPolyTime fp eIn encUnary) (hfq : ComputableInPolyTime fq eIn encUnary) :
      ComputableInPolyTime
        (fun inp : ℕ × List ℕ =>
          (List.range ((inp.1 + 3) * (inp.1 + 3))).map
            (pad3Entry inp.1 (fp inp) (fq inp) useP useQ))
        eIn encSubst := by
    refine ComputableInPolyTime.mapWithInput hrange ?_
    have ha := ComputableInPolyTime.fst eIn encUnary
    have hidx := ComputableInPolyTime.snd eIn encUnary
    have hn' := hn.comp ha
    have hd' := hd.comp ha
    have hfp' := hfp.comp ha
    have hfq' := hfq.comp ha
    obtain ⟨hr, hc⟩ := unary_divMod_poly hidx hd'
    have hlt3r := ComputableInPolyTime.unary_lt.comp (hr.prod (ComputableInPolyTime.const 3))
    have hlt3c := ComputableInPolyTime.unary_lt.comp (hc.prod (ComputableInPolyTime.const 3))
    have hle3r := ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 3).prod hr)
    have hle3c := ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 3).prod hc)
    have hid := (ComputableInPolyTime.sumInr encUnary encRat).comp
      (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq hr hc)
        (ComputableInPolyTime.const (1 : ℚ)) (ComputableInPolyTime.const (0 : ℚ)))
    have hk := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_sub' hr (ComputableInPolyTime.const 3)) hn')
      (ComputableInPolyTime.unary_sub' hc (ComputableInPolyTime.const 3))
    have hhit := bool_or_poly
      (bool_and_poly (ComputableInPolyTime.const useP) (ComputableInPolyTime.unary_beq hk hfp'))
      (bool_and_poly (ComputableInPolyTime.const useQ) (ComputableInPolyTime.unary_beq hk hfq'))
    have hbot := ComputableInPolyTime.ite' hhit
      (ComputableInPolyTime.const (Sum.inr ((2 : ℚ)⁻¹)))
      ((ComputableInPolyTime.sumInl encUnary encRat).comp hk)
    exact ComputableInPolyTime.ite' (bool_and_poly hlt3r hlt3c) hid
      (ComputableInPolyTime.ite' (bool_and_poly hle3r hle3c) hbot
        (ComputableInPolyTime.const (Sum.inr (0 : ℚ))))
  have hgad : ComputableInPolyTime
      (fun inp : ℕ × List ℕ =>
        (List.range ((inp.1 + 3) * (inp.1 + 3))).map
          (gadgetElimEntry inp.1 (inp.2.getD 0 0 / inp.1) (inp.2.getD 0 0 % inp.1)
            (inp.2.getD 1 0 / inp.1) (inp.2.getD 1 0 % inp.1)))
      eIn encSubst := by
    refine ComputableInPolyTime.mapWithInput hrange ?_
    have ha := ComputableInPolyTime.fst eIn encUnary
    have hidx := ComputableInPolyTime.snd eIn encUnary
    have hn' := hn.comp ha
    have hd' := hd.comp ha
    have hr0' := hr0.comp ha
    have hc0' := hc0.comp ha
    have hr1' := hr1.comp ha
    have hc1' := hc1.comp ha
    obtain ⟨hr, hc⟩ := unary_divMod_poly hidx hd'
    have hlt3r := ComputableInPolyTime.unary_lt.comp (hr.prod (ComputableInPolyTime.const 3))
    have hlt3c := ComputableInPolyTime.unary_lt.comp (hc.prod (ComputableInPolyTime.const 3))
    have hle3r := ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 3).prod hr)
    have hle3c := ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 3).prod hc)
    have hlr := ComputableInPolyTime.unary_sub' hr (ComputableInPolyTime.const 3)
    have hlc := ComputableInPolyTime.unary_sub' hc (ComputableInPolyTime.const 3)
    have hU : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × ℕ =>
          (Sum.inr (gadgetUEntry (q.2 / (q.1.1 + 3)) (q.2 % (q.1.1 + 3))) : ℕ ⊕ ℚ))
        (encPair eIn encUnary) (encSum encUnary encRat) :=
      (ComputableInPolyTime.sumInr encUnary encRat).comp
        (ComputableInPolyTime.ite'
          (ComputableInPolyTime.unary_beq hr (ComputableInPolyTime.const 0))
          (ComputableInPolyTime.const (1 : ℚ))
          (ComputableInPolyTime.ite'
            (ComputableInPolyTime.unary_beq hr (ComputableInPolyTime.const 1))
            (ComputableInPolyTime.ite'
              (ComputableInPolyTime.unary_beq hc (ComputableInPolyTime.const 0))
              (ComputableInPolyTime.const (1 : ℚ))
              (ComputableInPolyTime.ite'
                (ComputableInPolyTime.unary_beq hc (ComputableInPolyTime.const 1))
                (ComputableInPolyTime.const (0 : ℚ))
                (ComputableInPolyTime.const (-1 : ℚ))))
            (ComputableInPolyTime.ite'
              (ComputableInPolyTime.unary_beq hc (ComputableInPolyTime.const 0))
              (ComputableInPolyTime.const (-(2 : ℚ)⁻¹))
              (ComputableInPolyTime.ite'
                (ComputableInPolyTime.unary_beq hc (ComputableInPolyTime.const 1))
                (ComputableInPolyTime.const ((2 : ℚ)⁻¹))
                (ComputableInPolyTime.const (3 * (2 : ℚ)⁻¹))))))
    have hTR := (ComputableInPolyTime.sumInr encUnary encRat).comp
      (ComputableInPolyTime.ite'
        (bool_or_poly
          (bool_and_poly (ComputableInPolyTime.unary_beq hr (ComputableInPolyTime.const 1))
            (ComputableInPolyTime.unary_beq hlc hc0'))
          (bool_and_poly (ComputableInPolyTime.unary_beq hr (ComputableInPolyTime.const 2))
            (ComputableInPolyTime.unary_beq hlc hc1')))
        (ComputableInPolyTime.const (1 : ℚ)) (ComputableInPolyTime.const (0 : ℚ)))
    have hBL := (ComputableInPolyTime.sumInr encUnary encRat).comp
      (ComputableInPolyTime.ite'
        (bool_or_poly
          (bool_and_poly (ComputableInPolyTime.unary_beq hlr hr0')
            (ComputableInPolyTime.unary_beq hc (ComputableInPolyTime.const 1)))
          (bool_and_poly (ComputableInPolyTime.unary_beq hlr hr1')
            (ComputableInPolyTime.unary_beq hc (ComputableInPolyTime.const 2))))
        (ComputableInPolyTime.const (1 : ℚ)) (ComputableInPolyTime.const (0 : ℚ)))
    have hBR := ComputableInPolyTime.ite'
      (bool_or_poly
        (bool_and_poly (ComputableInPolyTime.unary_beq hlr hr0')
          (ComputableInPolyTime.unary_beq hlc hc0'))
        (bool_and_poly (ComputableInPolyTime.unary_beq hlr hr1')
          (ComputableInPolyTime.unary_beq hlc hc1')))
      (ComputableInPolyTime.const (Sum.inr (0 : ℚ)))
      ((ComputableInPolyTime.sumInl encUnary encRat).comp
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hlr hn') hlc))
    exact ComputableInPolyTime.ite' (bool_and_poly hlt3r hlt3c) hU
      (ComputableInPolyTime.ite' (bool_and_poly hlt3r hle3c) hTR
        (ComputableInPolyTime.ite' (bool_and_poly hle3r hlt3c) hBL hBR))
  have hb0 := (ComputableInPolyTime.const (encOut := encRat) (2 : ℚ)).prod
    (hpad (fun _ => 0) (fun _ => 0) false false (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.const 0))
  have hb1 := (ComputableInPolyTime.const (encOut := encRat) (2 : ℚ)).prod
    (hpad (fun inp => inp.2.getD 0 0) (fun _ => 0) true false hp (ComputableInPolyTime.const 0))
  have hb2col := (ComputableInPolyTime.const (encOut := encRat) (2 : ℚ)).prod
    (hpad (fun inp => inp.2.getD 0 0) (fun inp => inp.2.getD 1 0) true true hp hq)
  have hb2gad := (ComputableInPolyTime.const (encOut := encRat) (1 : ℚ)).prod hgad
  exact ComputableInPolyTime.ite'
    (ComputableInPolyTime.unary_beq hSlen (ComputableInPolyTime.const 0)) hb0
    (ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_beq hSlen (ComputableInPolyTime.const 1)) hb1
      (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq hc0 hc1) hb2col hb2gad))

end Piece3ElimStep

/-! ### Unconditional Joint Witness and Valiant's `#P`-Hardness Corollary -/

section FinalAssembly

/-- Unconditional, non-degenerate joint witness showing that `permFamily ℚ` satisfies all three
polynomial-time effective properties of Theorem 1 (`thm:vnp_hard`, `boolean_sum.tex:304`) with
`k = 2` and additive index cost `3`. -/
def permFamily_rat_polyTimeThreeProperties : PolyTimeThreeProperties (permFamily ℚ) 2 where
  hvars := by
    change PolynomiallyBounded (fun n : ℕ => n * n)
    fun_prop
  simFormula := permSimFormula
  hsim_poly := computableInPolyTime_permSimFormula
  hsim_spec := permSimFormula_spec
  reduceSum := permReduceSum
  hred_poly := computableInPolyTime_permReduceSum
  hred_spec := permReduceSum_spec
  cost := 3
  elimStep := permElimStep
  helim_poly := computableInPolyTime_permElimStep
  helim_spec := permElimStep_spec

/-- Corollary of Theorem 1 (`boolean_sum.tex:304, 330-335`): evaluating the rational permanent
family `permFamily ℚ` is `#P`-hard under polynomial-time metric reductions. -/
theorem permFamily_rat_sharpPMetricHard :
    SharpPMetricHard encPolyEval encRat (evalPolyFamily (permFamily ℚ)) :=
  sharpPMetricHard_of_polyTime_three_properties permFamily_rat_polyTimeThreeProperties

end FinalAssembly

end Papers.arxiv_2502_02442
