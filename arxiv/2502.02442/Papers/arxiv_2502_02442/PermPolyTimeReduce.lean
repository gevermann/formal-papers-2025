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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Papers.arxiv_2502_02442.PermPolyTimeSim
import Papers.arxiv_2502_02442.TwoVarReduction

/-!
# Polynomial-Time Reduction to Size-`≤ 2` Boolean Sums for the Rational Permanent

Constructs the polynomial-time reduction `permReduceSum` realizing Property (2) of Theorem 1
(`boolean_sum.tex:304, 313-315`) for `permFamily ℚ` with `k = 2`.

## Main definitions

* `Papers.arxiv_2502_02442.permReduceSum`: polynomial-time compiler reducing arbitrary disjoint
  Boolean sums over `permFamily ℚ` to disjoint Boolean sums of size `≤ 2`.

## Main results

* `Papers.arxiv_2502_02442.permReduceSum_spec`: exact algebraic correctness and validity.
* `Papers.arxiv_2502_02442.computableInPolyTime_permReduceSum`: polynomial-time certificate.
-/

public section

namespace Papers.arxiv_2502_02442

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial Matrix Finset Turing.MultiTapeTM

/-- Block width contributed by a variable set `S`: `0` if `S.length ≤ 2`, else `2 * S.length`. -/
private def redBlockDim (S : List ℕ) : ℕ :=
  if decide (S.length ≤ 2) then 0 else 2 * S.length

/-- Assign each `S ∈ Ss` its starting row/column offset in the block-diagonal matrix. -/
private def attachOffsets (i : ℕ) (Ss : VarSetsCode) : ℕ × List (ℕ × List ℕ) :=
  Ss.foldl (fun acc S => (acc.1 + redBlockDim S, acc.2 ++ [(acc.1, S)])) (i, [])

/-- Entry of the `eqIndicatorMatrixPerm (m - 1)` block (`m ≥ 3`) at local coordinates `(lr, lc)`
with diagonal variables zeroed out. -/
private def eqIndPermLocalEntry (m lr lc : ℕ) : ℚ :=
  let pr := lr / 2
  let tr := lr % 2
  let pc := lc / 2
  let tc := lc % 2
  if pr == pc then
    if (tr == 0) && (tc == 0) then -1
    else if (tr == 1) && (tc == 1) then 0
    else 1
  else if (tr == 0) && (tc == 0) && (pr == if pc == 0 then m - 1 else pc - 1) then 1
  else 0

/-- Find the block entry at global `(r, c)` by scanning the attached offset list. -/
private def blockScanEntry (blocks : List (ℕ × List ℕ)) (r c : ℕ) : ℚ :=
  blocks.foldl
    (fun acc blk =>
      let off := blk.1
      let S := blk.2
      let w := redBlockDim S
      if decide (0 < w) && decide (off ≤ r) && decide (r < off + w) &&
          decide (off ≤ c) && decide (c < off + w) then
        eqIndPermLocalEntry S.length (r - off) (c - off)
      else acc)
    0

/-- Global substitution entry at flat index `idx` of the `d × d` matrix. -/
private def permReduceEntry (i d : ℕ) (blocks : List (ℕ × List ℕ)) (idx : ℕ) : ℕ ⊕ ℚ :=
  let r := idx / d
  let c := idx % d
  if decide (r < i) && decide (c < i) then .inl (r * i + c)
  else .inr (blockScanEntry blocks r c)

/-- Target size-`≤ 2` Boolean-sum variable sets for a single `(off, S)` block. -/
private def blockTargetSets (i d : ℕ) (blk : ℕ × List ℕ) : VarSetsCode :=
  let off := blk.1
  let S := blk.2
  if decide (S.length ≤ 2) then
    [S.map fun v => (v / i) * d + (v % i)]
  else
    (List.range S.length).map fun t =>
      let v := S.getD t 0
      [(v / i) * d + (v % i), (off + 2 * t + 1) * d + (off + 2 * t + 1)]

/-- Polynomial-time Property (2) reduction for `permFamily ℚ` (`k = 2`). -/
def permReduceSum (p : ℕ × VarSetsCode) : ℕ × ℚ × SubstCode × VarSetsCode :=
  let i := p.1
  let Ss := p.2
  let attached := attachOffsets i Ss
  let d := attached.1
  let blocks := attached.2
  let ρ := (List.range (d * d)).map (permReduceEntry i d blocks)
  let Ts := blocks.flatMap (blockTargetSets i d)
  (d, 1, ρ, Ts)

private theorem pairwise_flatMap {α β : Type*} {R : β → β → Prop} {l : List α} {f : α → List β}
    (hinner : ∀ a ∈ l, (f a).Pairwise R)
    (houter : l.Pairwise fun a b => ∀ x ∈ f a, ∀ y ∈ f b, R x y) :
    (l.flatMap f).Pairwise R := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.pairwise_append]
    rw [List.pairwise_cons] at houter
    refine ⟨hinner a (List.mem_cons_self ..),
      ih (fun b hb => hinner b (List.mem_cons_of_mem a hb)) houter.2, fun x hx y hy => ?_⟩
    obtain ⟨b, hb, hyb⟩ := List.mem_flatMap.1 hy
    exact houter.1 b hb x hx y hyb

private theorem attachOffsets_spec (i : ℕ) (Ss : VarSetsCode) :
    (attachOffsets i Ss).1 = i + (Ss.map redBlockDim).sum ∧
    (attachOffsets i Ss).2.length = Ss.length ∧
    (∀ t (ht : t < Ss.length),
      (attachOffsets i Ss).2[t]? =
        some (i + ((Ss.take t).map redBlockDim).sum, Ss[t])) := by
  have hgen (acc0 : ℕ) (L0 : List (ℕ × List ℕ)) :
      let res :=
        Ss.foldl (fun acc S => (acc.1 + redBlockDim S, acc.2 ++ [(acc.1, S)])) (acc0, L0)
      res.1 = acc0 + (Ss.map redBlockDim).sum ∧
      res.2.length = L0.length + Ss.length ∧
      (∀ t (ht : t < L0.length), res.2[t]? = L0[t]?) ∧
      (∀ t (ht : t < Ss.length),
        res.2[L0.length + t]? = some (acc0 + ((Ss.take t).map redBlockDim).sum, Ss[t])) := by
    induction Ss generalizing acc0 L0 with
    | nil => simp
    | cons S Ss ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons]
      have h := ih (acc0 + redBlockDim S) (L0 ++ [(acc0, S)])
      rcases h with ⟨h1, h2, h3, h4⟩
      refine ⟨by omega, by simp [h2]; omega, ?_, ?_⟩
      · intro t ht
        have ht' : t < (L0 ++ [(acc0, S)]).length := by simp; omega
        rw [h3 t ht', List.getElem?_append_left ht]
      · intro t ht
        cases t with
        | zero =>
          have ht' : L0.length < (L0 ++ [(acc0, S)]).length := by simp
          rw [Nat.add_zero, h3 L0.length ht', List.getElem?_append_right le_rfl]
          simp
        | succ t =>
          have ht' : t < Ss.length := by omega
          have heq : L0.length + (t + 1) = (L0 ++ [(acc0, S)]).length + t := by simp; omega
          rw [heq, h4 t ht']
          simp [Nat.add_assoc]
  have h := hgen i []
  exact ⟨h.1, by simpa [attachOffsets] using h.2.1,
    fun t ht => by simpa [attachOffsets] using h.2.2.2 t ht⟩

private theorem blockScanStep_foldl_none {blocks : List (ℕ × List ℕ)} {r c : ℕ} {acc : ℚ}
    (hnone : ∀ blk ∈ blocks,
      ¬ (0 < redBlockDim blk.2 ∧ blk.1 ≤ r ∧ r < blk.1 + redBlockDim blk.2 ∧
          blk.1 ≤ c ∧ c < blk.1 + redBlockDim blk.2)) :
    blocks.foldl
      (fun a blk =>
        let off := blk.1
        let S := blk.2
        let w := redBlockDim S
        if decide (0 < w) && decide (off ≤ r) && decide (r < off + w) &&
            decide (off ≤ c) && decide (c < off + w) then
          eqIndPermLocalEntry S.length (r - off) (c - off)
        else a)
      acc = acc := by
  induction blocks generalizing acc with
  | nil => rfl
  | cons blk rest ih =>
    simp only [List.foldl_cons]
    have hnot := hnone blk (List.mem_cons_self ..)
    have hcond :
        (decide (0 < redBlockDim blk.2) && decide (blk.1 ≤ r) &&
          decide (r < blk.1 + redBlockDim blk.2) &&
          decide (blk.1 ≤ c) && decide (c < blk.1 + redBlockDim blk.2)) = false := by
      rw [Bool.eq_false_iff]
      intro ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      exact hnot ⟨ht.1.1.1.1, ht.1.1.1.2, ht.1.1.2, ht.1.2, ht.2⟩
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    exact ih fun b hb => hnone b (List.mem_cons_of_mem blk hb)

private theorem blockScanEntry_of_none {blocks : List (ℕ × List ℕ)} {r c : ℕ}
    (hnone : ∀ blk ∈ blocks,
      ¬ (0 < redBlockDim blk.2 ∧ blk.1 ≤ r ∧ r < blk.1 + redBlockDim blk.2 ∧
          blk.1 ≤ c ∧ c < blk.1 + redBlockDim blk.2)) :
    blockScanEntry blocks r c = 0 :=
  blockScanStep_foldl_none hnone

private theorem blockScanEntry_of_unique {blocks : List (ℕ × List ℕ)} {r c : ℕ}
    {k : ℕ} (hk : k < blocks.length)
    (hhit : 0 < redBlockDim blocks[k].2 ∧ blocks[k].1 ≤ r ∧
      r < blocks[k].1 + redBlockDim blocks[k].2 ∧
      blocks[k].1 ≤ c ∧ c < blocks[k].1 + redBlockDim blocks[k].2)
    (hother : ∀ j (hj : j < blocks.length), j ≠ k →
      ¬ (0 < redBlockDim blocks[j].2 ∧ blocks[j].1 ≤ r ∧
          r < blocks[j].1 + redBlockDim blocks[j].2 ∧
          blocks[j].1 ≤ c ∧ c < blocks[j].1 + redBlockDim blocks[j].2)) :
    blockScanEntry blocks r c =
      eqIndPermLocalEntry blocks[k].2.length (r - blocks[k].1) (c - blocks[k].1) := by
  have hsplit : blocks = blocks.take k ++ blocks[k] :: blocks.drop (k + 1) := by
    have h1 := List.take_append_drop k blocks
    rw [List.drop_eq_getElem_cons hk] at h1
    exact h1.symm
  unfold blockScanEntry
  conv_lhs => rw [hsplit]
  rw [List.foldl_append, List.foldl_cons]
  have hcond :
      (decide (0 < redBlockDim blocks[k].2) && decide (blocks[k].1 ≤ r) &&
        decide (r < blocks[k].1 + redBlockDim blocks[k].2) &&
        decide (blocks[k].1 ≤ c) && decide (c < blocks[k].1 + redBlockDim blocks[k].2)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨hhit.1, hhit.2.1⟩, hhit.2.2.1⟩, hhit.2.2.2.1⟩, hhit.2.2.2.2⟩
  simp only [hcond, ↓reduceIte]
  refine blockScanStep_foldl_none fun blk hblk => ?_
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hblk
  rw [List.getElem_drop]
  have hlt : k + 1 + t < blocks.length := by
    rw [List.length_drop] at ht; omega
  exact hother (k + 1 + t) hlt (by omega)

private theorem eqIndPermLocalEntry_eq_matrix {m N : ℕ} (hm : 3 ≤ m)
    (y : Fin (m - 1 + 1) → MvPolynomial (Fin N) ℚ)
    (p q : Fin (m - 1 + 1) × Fin 2) (hne : ¬ (p = q ∧ p.2 = 1)) :
    C (eqIndPermLocalEntry m (2 * p.1.1 + p.2.1) (2 * q.1.1 + q.2.1)) =
      eqIndicatorMatrixPerm (m - 1) y p q := by
  have hm1 : m - 1 ≠ 0 := by omega
  rw [eqIndicatorMatrixPerm_apply_of_ne_zero hm1]
  have hdiv_p : (2 * p.1.1 + p.2.1) / 2 = p.1.1 := by omega
  have hmod_p : (2 * p.1.1 + p.2.1) % 2 = p.2.1 := by omega
  have hdiv_q : (2 * q.1.1 + q.2.1) / 2 = q.1.1 := by omega
  have hmod_q : (2 * q.1.1 + q.2.1) % 2 = q.2.1 := by omega
  unfold eqIndPermLocalEntry
  dsimp only
  rw [hdiv_p, hmod_p, hdiv_q, hmod_q]
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  dsimp only at hne ⊢
  by_cases h1 : p1.1 = q1.1
  · have hpq' : p1 = q1 := Fin.ext h1
    subst hpq'
    simp only [beq_self_eq_true, ↓reduceIte]
    fin_cases p2 <;> fin_cases q2
    · simp
    · simp
    · simp
    · exact absurd ⟨rfl, rfl⟩ hne
  · have hpq : p1 ≠ q1 := fun h => h1 (congrArg Fin.val h)
    have hbeq : (p1.1 == q1.1) = false := beq_eq_false_iff_ne.2 h1
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hpq]
    fin_cases p2 <;> fin_cases q2
    · by_cases hprev : p1.1 = if q1.1 = 0 then m - 1 else q1.1 - 1
      · simp [hprev]
      · simp
    · simp
    · simp
    · simp

private theorem boolSumOn_iterBoolSum_comm_reduce {σ : Type*} (S : Finset σ)
    (Ss : List (Finset σ)) (hdisj : ∀ T ∈ Ss, Disjoint S T) (P : MvPolynomial σ ℚ) :
    boolSumOn S (iterBoolSum Ss P) = iterBoolSum Ss (boolSumOn S P) := by
  induction Ss with
  | nil => simp
  | cons T Ts ih =>
    rw [iterBoolSum_cons, iterBoolSum_cons,
      boolSumOn_comm (hdisj T (List.mem_cons_self ..)),
      ih fun U hU => hdisj U (List.mem_cons_of_mem T hU)]

private theorem vars_permanent_subset {n N : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin N) ℚ))
    {P : Fin N → Prop} (hM : ∀ i j, ∀ v ∈ (M i j).vars, P v) :
    ∀ v ∈ M.permanent.vars, P v := by
  classical
  intro v hv
  rw [Matrix.permanent] at hv
  have h1 := MvPolynomial.vars_sum_subset _ _ hv
  rw [Finset.mem_biUnion] at h1
  obtain ⟨σ, -, hσ⟩ := h1
  have h2 := MvPolynomial.vars_prod (s := Finset.univ) (f := fun i => M (σ i) i) hσ
  rw [Finset.mem_biUnion] at h2
  obtain ⟨i, -, hi⟩ := h2
  exact hM (σ i) i v hi

private theorem permReduceSum_spec_aux (i : ℕ) (Ss : VarSetsCode) (hSs : ValidVarSets (i * i) Ss) :
    let res := permReduceSum (i, Ss)
    res.2.1 ≠ 0 ∧ ValidSubst (res.1 * res.1) (i * i) res.2.2.1 ∧
      ValidVarSets (res.1 * res.1) res.2.2.2 ∧ (∀ T ∈ res.2.2.2, T.length ≤ 2) ∧
      iterBoolSum (Ss.map (finsetOfList (i * i))) (genericMatrix ℚ i).permanent =
        C res.2.1 * projection (substOfList res.2.2.1)
          (iterBoolSum (res.2.2.2.map (finsetOfList (res.1 * res.1)))
            (genericMatrix ℚ res.1).permanent) := by
  classical
  dsimp only [permReduceSum]
  set attached := attachOffsets i Ss
  set d := attached.1
  set blocks := attached.2
  set ρ := (List.range (d * d)).map (permReduceEntry i d blocks)
  set Ts := blocks.flatMap (blockTargetSets i d)
  have hatt := attachOffsets_spec i Ss
  have hd_eq : d = i + (Ss.map redBlockDim).sum := hatt.1
  have hblen : blocks.length = Ss.length := hatt.2.1
  have hbget : ∀ t (ht : t < Ss.length),
      blocks[t]? = some (i + ((Ss.take t).map redBlockDim).sum, Ss[t]) := hatt.2.2
  let dPref (k : ℕ) : ℕ := i + ((Ss.take k).map redBlockDim).sum
  have hbget_eq (t : ℕ) (ht : t < Ss.length) :
      blocks[t]'(hblen.symm ▸ ht) = (dPref t, Ss[t]) := by
    have h := hbget t ht
    rw [List.getElem?_eq_getElem (hblen.symm ▸ ht)] at h
    exact Option.some.inj h
  have hdPref_0 : dPref 0 = i := by simp [dPref]
  have hdPref_end : dPref Ss.length = d := by
    dsimp only [dPref]; rw [List.take_of_length_le le_rfl, hd_eq]
  have hdPref_succ (k : ℕ) (hk : k < Ss.length) : dPref (k + 1) = dPref k + redBlockDim Ss[k] := by
    dsimp only [dPref]
    rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append]
    simp [Nat.add_assoc]
  have hdPref_mono {a b : ℕ} (hab : a ≤ b) : dPref a ≤ dPref b := by
    dsimp only [dPref]
    have hsplit : Ss.take b = Ss.take a ++ (Ss.take b).drop a := by
      have h1 := List.take_append_drop a (Ss.take b)
      rw [List.take_take, Nat.min_eq_left hab] at h1
      exact h1.symm
    have hsum : ((Ss.take b).map redBlockDim).sum =
        ((Ss.take a).map redBlockDim).sum + (((Ss.take b).drop a).map redBlockDim).sum := by
      conv_lhs => rw [hsplit]
      simp [List.map_append, List.sum_append]
    omega
  have hdPref_le (k : ℕ) : dPref k ≤ d := by
    have h := hdPref_mono (Nat.min_le_right k Ss.length)
    have hmin : Ss.take (min k Ss.length) = Ss.take k := by
      by_cases hk : k ≤ Ss.length
      · rw [Nat.min_eq_left hk]
      · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by omega),
          List.take_of_length_le (by omega)]
    have heq : dPref (min k Ss.length) = dPref k := by dsimp only [dPref]; rw [hmin]
    rw [← hdPref_end, ← heq]
    exact h
  have hi_le_d : i ≤ d := hdPref_0 ▸ hdPref_le 0
  have hblk_disj (t₁ t₂ : ℕ) (ht₁ : t₁ < Ss.length) (ht₂ : t₂ < Ss.length) (hlt : t₁ < t₂) :
      dPref t₁ + redBlockDim Ss[t₁] ≤ dPref t₂ := by
    rw [← hdPref_succ t₁ ht₁]
    exact hdPref_mono (by omega)
  have hρ_val : ValidSubst (d * d) (i * i) ρ := by
    refine ⟨by simp [ρ], fun v hv => ?_⟩
    obtain ⟨idx, -, hidx⟩ := List.mem_map.1 hv
    unfold permReduceEntry at hidx
    dsimp only at hidx
    split_ifs at hidx with hrc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrc
    have hveq : idx / d * i + idx % d = v := Sum.inl.inj hidx
    nlinarith
  let embNat (v : ℕ) : ℕ := (v / i) * d + (v % i)
  have hemb_lt {v : ℕ} (hv : v < i * i) : embNat v < d * d := by
    have hi_pos : 0 < i := by
      by_contra h0; have hi0 : i = 0 := by omega
      rw [hi0, zero_mul] at hv; exact Nat.not_lt_zero v hv
    have hr : v / i < i := (Nat.div_lt_iff_lt_mul hi_pos).2 hv
    have hc : v % i < i := Nat.mod_lt v hi_pos
    dsimp only [embNat]; nlinarith
  have hemb_inj {v₁ v₂ : ℕ} (hv₁ : v₁ < i * i) (hv₂ : v₂ < i * i)
      (heq : embNat v₁ = embNat v₂) : v₁ = v₂ := by
    have hi_pos : 0 < i := by
      by_contra h0; have hi0 : i = 0 := by omega
      rw [hi0, zero_mul] at hv₁; exact Nat.not_lt_zero v₁ hv₁
    have hd_pos : 0 < d := by omega
    have hc₁ : v₁ % i < d := (Nat.mod_lt v₁ hi_pos).trans_le hi_le_d
    have hc₂ : v₂ % i < d := (Nat.mod_lt v₂ hi_pos).trans_le hi_le_d
    have hdiv : v₁ / i = v₂ / i := by
      have h1 : embNat v₁ / d = v₁ / i := by
        dsimp only [embNat]
        rw [Nat.mul_comm (v₁ / i) d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hc₁, add_zero]
      have h2 : embNat v₂ / d = v₂ / i := by
        dsimp only [embNat]
        rw [Nat.mul_comm (v₂ / i) d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hc₂, add_zero]
      rw [← h1, ← h2, heq]
    have hmod : v₁ % i = v₂ % i := by
      have h1 : embNat v₁ % d = v₁ % i := by
        dsimp only [embNat]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc₁]
      have h2 : embNat v₂ % d = v₂ % i := by
        dsimp only [embNat]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc₂]
      rw [← h1, ← h2, heq]
    have h1 := Nat.div_add_mod v₁ i
    have h2 := Nat.div_add_mod v₂ i
    rw [hdiv, hmod] at h1
    omega
  have hemb_ne_y {v off t : ℕ} (hv : v < i * i) (hoff : i ≤ off) :
      embNat v ≠ (off + 2 * t + 1) * d + (off + 2 * t + 1) := by
    have hi_pos : 0 < i := by
      by_contra h0; have hi0 : i = 0 := by omega
      rw [hi0, zero_mul] at hv; exact Nat.not_lt_zero v hv
    have hd_pos : 0 < d := by omega
    have hr : v / i < i := (Nat.div_lt_iff_lt_mul hi_pos).2 hv
    have hc : v % i < d := (Nat.mod_lt v hi_pos).trans_le hi_le_d
    intro heq
    have h1 : embNat v / d = v / i := by
      dsimp only [embNat]
      rw [Nat.mul_comm (v / i) d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hc, add_zero]
    have h2 : off + 2 * t + 1 ≤ ((off + 2 * t + 1) * d + (off + 2 * t + 1)) / d := by
      rw [Nat.mul_comm (off + 2 * t + 1) d, Nat.mul_add_div hd_pos]
      exact Nat.le_add_right _ _
    rw [← heq, h1] at h2
    omega
  have hy_div {a : ℕ} (ha : a < d) : (a * d + a) / d = a := by
    have hd_pos : 0 < d := by omega
    rw [Nat.mul_comm a d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt ha, add_zero]
  have hTs_len : ∀ T ∈ Ts, T.length ≤ 2 := by
    intro T hT
    obtain ⟨blk, -, hTblk⟩ := List.mem_flatMap.1 hT
    unfold blockTargetSets at hTblk
    dsimp only at hTblk
    split_ifs at hTblk with hle
    · simp only [List.mem_singleton] at hTblk
      subst hTblk
      simp only [List.length_map]
      exact of_decide_eq_true hle
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hTblk
      simp
  have hblk_valid_sets (idx : ℕ) (hidx : idx < blocks.length) :
      let blk := blocks[idx]
      let off := blk.1
      let S := blk.2
      ValidVarSets (d * d) (blockTargetSets i d blk) ∧
      ∀ T ∈ blockTargetSets i d blk, ∀ j ∈ T,
        (∃ v ∈ S, j = embNat v) ∨
        (∃ t < S.length, ¬ S.length ≤ 2 ∧ j = (off + 2 * t + 1) * d + (off + 2 * t + 1)) := by
    have hidx' : idx < Ss.length := hblen ▸ hidx
    have hblk_eq : blocks[idx] = (dPref idx, Ss[idx]) := hbget_eq idx hidx'
    have hSinfo := hSs.1 Ss[idx] (List.getElem_mem hidx')
    have hoff_ge : i ≤ dPref idx := hdPref_0 ▸ hdPref_mono (Nat.zero_le idx)
    have hoff_end : dPref idx + redBlockDim Ss[idx] ≤ d :=
      hdPref_succ idx hidx' ▸ hdPref_le (idx + 1)
    rw [hblk_eq]
    dsimp only
    unfold blockTargetSets
    dsimp only
    split_ifs with hle
    · refine ⟨⟨fun T hT => ?_, List.pairwise_singleton _ _⟩, fun T hT j hj => ?_⟩
      · simp only [List.mem_singleton] at hT; subst hT
        refine ⟨?_, fun j hj => ?_⟩
        · exact List.Nodup.map_on (fun a ha b hb heq =>
            hemb_inj (hSinfo.2 a ha) (hSinfo.2 b hb) heq) hSinfo.1
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hj
          exact hemb_lt (hSinfo.2 v hv)
      · simp only [List.mem_singleton] at hT; subst hT
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hj
        exact Or.inl ⟨v, hv, rfl⟩
    · have hgt2 : ¬ Ss[idx].length ≤ 2 := fun h => hle (decide_eq_true h)
      have hdim_eq : redBlockDim Ss[idx] = 2 * Ss[idx].length := by simp [redBlockDim, hgt2]
      refine ⟨⟨fun T hT => ?_, ?_⟩, fun T hT j hj => ?_⟩
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hT
        have ht' : t < Ss[idx].length := List.mem_range.1 ht
        have hvmem : Ss[idx].getD t 0 ∈ Ss[idx] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht']
          exact List.getElem_mem ht'
        have hvlt : Ss[idx].getD t 0 < i * i := hSinfo.2 _ hvmem
        have hylt : dPref idx + 2 * t + 1 < d := by omega
        refine ⟨?_, fun j hj => ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            not_false_eq_true, List.nodup_nil, and_true]
          exact hemb_ne_y hvlt hoff_ge
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl
          · exact hemb_lt hvlt
          · nlinarith
      · rw [List.pairwise_iff_getElem]
        intro a b ha hb hab j hj1 hj2
        simp only [List.length_map, List.length_range] at ha hb
        simp only [List.getElem_map, List.getElem_range, List.mem_cons,
          List.not_mem_nil, or_false] at hj1 hj2
        have hva : Ss[idx].getD a 0 = Ss[idx][a] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]; rfl
        have hvb : Ss[idx].getD b 0 = Ss[idx][b] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]; rfl
        rw [hva] at hj1; rw [hvb] at hj2
        rcases hj1 with rfl | rfl <;> rcases hj2 with h | h
        · have heq := hemb_inj (hSinfo.2 _ (List.getElem_mem ha))
            (hSinfo.2 _ (List.getElem_mem hb)) h
          have := (List.Nodup.getElem_inj_iff hSinfo.1).1 heq
          omega
        · exact hemb_ne_y (hSinfo.2 _ (List.getElem_mem ha)) hoff_ge h
        · exact hemb_ne_y (hSinfo.2 _ (List.getElem_mem hb)) hoff_ge h.symm
        · have h1 := hy_div (a := dPref idx + 2 * a + 1) (by omega)
          have h2 := hy_div (a := dPref idx + 2 * b + 1) (by omega)
          rw [h] at h1
          omega
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hT
        have ht' : t < Ss[idx].length := List.mem_range.1 ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · left
          refine ⟨Ss[idx].getD t 0, ?_, rfl⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht']
          exact List.getElem_mem ht'
        · right; exact ⟨t, ht', hgt2, rfl⟩
  have hblk_disj_sets (a b : ℕ) (ha : a < blocks.length) (hb : b < blocks.length) (hab : a < b) :
      ∀ T₁ ∈ blockTargetSets i d blocks[a], ∀ T₂ ∈ blockTargetSets i d blocks[b],
        List.Disjoint T₁ T₂ := by
    have ha' : a < Ss.length := hblen ▸ ha
    have hb' : b < Ss.length := hblen ▸ hb
    have hSa := hSs.1 Ss[a] (List.getElem_mem ha')
    have hSb := hSs.1 Ss[b] (List.getElem_mem hb')
    have hSab : List.Disjoint Ss[a] Ss[b] := (List.pairwise_iff_getElem.1 hSs.2) a b ha' hb' hab
    have hinfoA := (hblk_valid_sets a ha).2
    have hinfoB := (hblk_valid_sets b hb).2
    have heqA : blocks[a] = (dPref a, Ss[a]) := hbget_eq a ha'
    have heqB : blocks[b] = (dPref b, Ss[b]) := hbget_eq b hb'
    have hoffA_ge : i ≤ dPref a := hdPref_0 ▸ hdPref_mono (Nat.zero_le a)
    have hoffB_ge : i ≤ dPref b := hdPref_0 ▸ hdPref_mono (Nat.zero_le b)
    have hoffA_end : dPref a + redBlockDim Ss[a] ≤ dPref b := hblk_disj a b ha' hb' hab
    have hoffB_end : dPref b + redBlockDim Ss[b] ≤ d :=
      hdPref_succ b hb' ▸ hdPref_le (b + 1)
    intro T₁ hT₁ T₂ hT₂ j hj₁ hj₂
    rcases hinfoA T₁ hT₁ j hj₁ with ⟨v₁, hv₁, rfl⟩ | ⟨t₁, ht₁, hgt₁, rfl⟩ <;>
    rcases hinfoB T₂ hT₂ _ hj₂ with ⟨v₂, hv₂, h⟩ | ⟨t₂, ht₂, hgt₂, h⟩
    · rw [heqA] at hv₁; rw [heqB] at hv₂
      exact hSab hv₁ ((hemb_inj (hSa.2 v₁ hv₁) (hSb.2 v₂ hv₂) h) ▸ hv₂)
    · rw [heqA] at hv₁; rw [heqB] at h
      exact hemb_ne_y (hSa.2 v₁ hv₁) hoffB_ge h
    · rw [heqB] at hv₂; rw [heqA] at h
      exact hemb_ne_y (hSb.2 v₂ hv₂) hoffA_ge h.symm
    · rw [heqA] at ht₁ hgt₁ h; rw [heqB] at ht₂ hgt₂ h
      dsimp only at ht₁ hgt₁ ht₂ hgt₂ h
      have hdimA : redBlockDim Ss[a] = 2 * Ss[a].length := by simp [redBlockDim, hgt₁]
      have hdimB : redBlockDim Ss[b] = 2 * Ss[b].length := by simp [redBlockDim, hgt₂]
      have h1 := hy_div (a := dPref a + 2 * t₁ + 1) (by omega)
      have h2 := hy_div (a := dPref b + 2 * t₂ + 1) (by omega)
      rw [h] at h1
      omega
  have hTs_val : ValidVarSets (d * d) Ts := by
    refine ⟨fun T hT => ?_, ?_⟩
    · obtain ⟨blk, hblk, hTblk⟩ := List.mem_flatMap.1 hT
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hblk
      exact (hblk_valid_sets idx hidx).1.1 T hTblk
    · refine pairwise_flatMap ?_ ?_
      · intro blk hblk
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hblk
        exact (hblk_valid_sets idx hidx).1.2
      · rw [List.pairwise_iff_getElem]
        exact hblk_disj_sets
  refine ⟨one_ne_zero, hρ_val, hTs_val, hTs_len, ?_⟩
  rw [map_one, one_mul]
  -- Algebraic identity: Step A (insert `ρKeep`), Step B (prefix induction), Step C (project back).
  let ρSub : Fin (d * d) → Fin (i * i) ⊕ ℚ := substOfList (m := d * d) (n := i * i) ρ
  let embed : Fin (i * i) → Fin (d * d) := fun k =>
    finProdFinEquiv
      (Fin.castLE hi_le_d (finProdFinEquiv.symm k).1,
       Fin.castLE hi_le_d (finProdFinEquiv.symm k).2)
  have hembed_inj : Function.Injective embed := by
    intro a b h
    have h' := finProdFinEquiv.injective h
    have h1 : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1 :=
      Fin.castLE_injective hi_le_d (congrArg Prod.fst h')
    have h2 : (finProdFinEquiv.symm a).2 = (finProdFinEquiv.symm b).2 :=
      Fin.castLE_injective hi_le_d (congrArg Prod.snd h')
    exact finProdFinEquiv.symm.injective (Prod.ext h1 h2)
  have hembed_val (k : Fin (i * i)) : (embed k).1 = embNat k.1 := by
    have hi_pos : 0 < i := by
      by_contra h0; have hi0 : i = 0 := by omega
      exact Nat.not_lt_zero k.1 (by simpa [hi0] using k.2)
    let r := (finProdFinEquiv.symm k).1
    let c := (finProdFinEquiv.symm k).2
    have hk_eq : k = finProdFinEquiv (r, c) := (Equiv.apply_symm_apply finProdFinEquiv k).symm
    have hk_val : k.1 = r.1 * i + c.1 := by
      rw [hk_eq]; dsimp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
      rw [Nat.add_comm, Nat.mul_comm]
    have hdiv : k.1 / i = r.1 := by
      rw [hk_val, Nat.mul_comm r.1 i, Nat.mul_add_div hi_pos, Nat.div_eq_of_lt c.2, add_zero]
    have hmod : k.1 % i = c.1 := by
      rw [hk_val, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.2]
    dsimp only [embed, embNat]
    rw [hdiv, hmod]
    dsimp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, Fin.val_castLE, r, c]
    rw [Nat.add_comm, Nat.mul_comm]
  have hρSub_apply (r c : Fin d) :
      ρSub (finProdFinEquiv (r, c)) =
        if h : r.1 < i ∧ c.1 < i then .inl (finProdFinEquiv (⟨r.1, h.1⟩, ⟨c.1, h.2⟩))
        else .inr (blockScanEntry blocks r.1 c.1) := by
    dsimp only [ρSub, ρ]
    rw [substOfList_of_range]
    have hd_pos : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le r.1) r.2
    have hdiv : (r.1 * d + c.1) / d = r.1 := by
      rw [Nat.mul_comm r.1 d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt c.2, add_zero]
    have hmod : (r.1 * d + c.1) % d = c.1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.2]
    unfold permReduceEntry
    dsimp only
    rw [hdiv, hmod]
    by_cases h : r.1 < i ∧ c.1 < i
    · have hlt : r.1 * i + c.1 < i * i := by nlinarith
      simp only [h.1, h.2, decide_true, Bool.and_self, ↓reduceIte, hlt, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
      rw [Nat.add_comm, Nat.mul_comm]
    · have hbf : (decide (r.1 < i) && decide (c.1 < i)) = false := by
        rw [Bool.eq_false_iff]; intro ht
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; exact h ht
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, h, ↓reduceDIte]
  have hρSub_embed (k : Fin (i * i)) : ρSub (embed k) = .inl k := by
    dsimp only [embed]
    rw [hρSub_apply]
    have h1 : (finProdFinEquiv.symm k).1.1 < i := (finProdFinEquiv.symm k).1.2
    have h2 : (finProdFinEquiv.symm k).2.1 < i := (finProdFinEquiv.symm k).2.2
    simp only [Fin.val_castLE, h1, h2, and_self, ↓reduceDIte, Fin.eta, Prod.mk.eta,
      Equiv.apply_symm_apply]
  have hproj_rename (P : MvPolynomial (Fin (i * i)) ℚ) :
      projection ρSub (rename embed P) = P := by
    induction P using MvPolynomial.induction_on with
    | C q => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p k hp => simp [map_mul, hp, hρSub_embed]
  -- Define `IsYCoord` and `ρKeep`.
  let IsYCoord (r c : ℕ) : Prop :=
    ∃ (k : ℕ) (hk : k < Ss.length), ¬ Ss[k].length ≤ 2 ∧
      ∃ t < Ss[k].length, r = dPref k + 2 * t + 1 ∧ c = dPref k + 2 * t + 1
  let ρKeep : Fin (d * d) → Fin (d * d) ⊕ ℚ := fun j =>
    let r := (finProdFinEquiv.symm j).1
    let c := (finProdFinEquiv.symm j).2
    if (r.1 < i ∧ c.1 < i) ∨ IsYCoord r.1 c.1 then .inl j
    else .inr (blockScanEntry blocks r.1 c.1)
  have hTsFin_disj : (Ts.map (finsetOfList (d * d))).Pairwise Disjoint := by
    rw [List.pairwise_map]
    refine hTs_val.2.imp fun {A B} hAB => ?_
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [mem_finsetOfList] at hxA hxB
    exact List.disjoint_left.1 hAB hxA hxB
  -- Step A: insert `projection ρKeep` inside `projection ρSub ∘ iterBoolSum TsFin`.
  have hcomm (P : MvPolynomial (Fin (d * d)) ℚ) :
      projection ρSub (iterBoolSum (Ts.map (finsetOfList (d * d))) P) =
        projection ρSub (iterBoolSum (Ts.map (finsetOfList (d * d))) (projection ρKeep P)) := by
    let TsFin := Ts.map (finsetOfList (d * d))
    rw [iterBoolSum_eq_sum_bool TsFin hTsFin_disj, iterBoolSum_eq_sum_bool TsFin hTsFin_disj,
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [projection_projection, projection_projection, projection_projection]
    congr 2
    funext j
    let r := (finProdFinEquiv.symm j).1
    let c := (finProdFinEquiv.symm j).2
    have hj_rc : j = finProdFinEquiv (r, c) := (Equiv.apply_symm_apply finProdFinEquiv j).symm
    have hj_val : j.1 = r.1 * d + c.1 := by
      rw [hj_rc]; dsimp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
      rw [Nat.add_comm, Nat.mul_comm]
    by_cases hmem : ∃ idx : Fin TsFin.length, j ∈ TsFin[idx]
    · obtain ⟨idx, hidx⟩ := hmem
      have hT_mem : Ts[idx.1]'(by simpa [TsFin] using idx.2) ∈ Ts := List.getElem_mem _
      have hj_in_T : j.1 ∈ Ts[idx.1]'(by simpa [TsFin] using idx.2) := by
        simpa [TsFin, mem_finsetOfList] using hidx
      obtain ⟨blk, hblk, hTblk⟩ := List.mem_flatMap.1 hT_mem
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hblk
      have hk' : k < Ss.length := hblen ▸ hk
      have hkeep_j : ρKeep j = .inl j := by
        dsimp only [ρKeep]
        have hcond : (r.1 < i ∧ c.1 < i) ∨ IsYCoord r.1 c.1 := by
          rcases (hblk_valid_sets k hk).2 _ hTblk j.1 hj_in_T with
            ⟨v, hv, hv_eq⟩ | ⟨t, ht, hgt, hy_eq⟩
          · left
            rw [hbget_eq k hk'] at hv
            have hvlt : v < i * i := (hSs.1 Ss[k] (List.getElem_mem hk')).2 v hv
            have hi_pos : 0 < i := by
              by_contra h0; have hi0 : i = 0 := by omega
              rw [hi0, zero_mul] at hvlt; exact Nat.not_lt_zero v hvlt
            have hd_pos : 0 < d := by omega
            have hvr : v / i < i := (Nat.div_lt_iff_lt_mul hi_pos).2 hvlt
            have hvc : v % i < i := Nat.mod_lt v hi_pos
            have hdiv : j.1 / d = r.1 := by
              rw [hj_val, Nat.mul_comm r.1 d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt c.2,
                add_zero]
            have hmod : j.1 % d = c.1 := by
              rw [hj_val, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.2]
            have hr_eq : r.1 = v / i := by
              rw [← hdiv, hv_eq]; dsimp only [embNat]
              rw [Nat.mul_comm (v / i) d, Nat.mul_add_div hd_pos,
                Nat.div_eq_of_lt (hvc.trans_le hi_le_d), add_zero]
            have hc_eq : c.1 = v % i := by
              rw [← hmod, hv_eq]; dsimp only [embNat]
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hvc.trans_le hi_le_d)]
            omega
          · right
            rw [hbget_eq k hk'] at ht hgt hy_eq
            dsimp only at ht hgt hy_eq
            have hdim : redBlockDim Ss[k] = 2 * Ss[k].length := by simp [redBlockDim, hgt]
            have hbound : dPref k + 2 * t + 1 < d := by
              have h1 := hdPref_le (k + 1); rw [hdPref_succ k hk'] at h1; omega
            have hd_pos : 0 < d := by omega
            have hdiv : j.1 / d = r.1 := by
              rw [hj_val, Nat.mul_comm r.1 d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt c.2,
                add_zero]
            have hmod : j.1 % d = c.1 := by
              rw [hj_val, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.2]
            have hr_eq : r.1 = dPref k + 2 * t + 1 := by
              rw [← hdiv, hy_eq]; exact hy_div hbound
            have hc_eq : c.1 = dPref k + 2 * t + 1 := by
              rw [← hmod, hy_eq]
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hbound]
            exact ⟨k, hk', hgt, t, ht, hr_eq, hc_eq⟩
        dsimp only [r, c] at hcond
        simp only [hcond, ↓reduceIte]
      rw [hkeep_j, Sum.elim_inl]
    · push Not at hmem
      rw [multiSubstConst_eq_inl b hmem, Sum.elim_inl]
      dsimp only [ρKeep]
      by_cases hrc : r.1 < i ∧ c.1 < i
      · have hrc' : (finProdFinEquiv.symm j).1.1 < i ∧ (finProdFinEquiv.symm j).2.1 < i := hrc
        have hkeep_j : (if (finProdFinEquiv.symm j).1.1 < i ∧ (finProdFinEquiv.symm j).2.1 < i ∨
            IsYCoord (finProdFinEquiv.symm j).1.1 (finProdFinEquiv.symm j).2.1 then Sum.inl j
          else Sum.inr (blockScanEntry blocks (finProdFinEquiv.symm j).1.1
            (finProdFinEquiv.symm j).2.1)) = .inl j := by
          simp only [hrc'.1, hrc'.2, and_self, true_or, ↓reduceIte]
        rw [hkeep_j, Sum.elim_inl, multiSubstConst_eq_inl b hmem, Sum.elim_inl]
      · have hnotY : ¬ IsYCoord r.1 c.1 := by
          rintro ⟨k, hk', hgt, t, ht, hr_eq, hc_eq⟩
          have hk : k < blocks.length := hblen.symm ▸ hk'
          let T0 : List ℕ :=
            [embNat (Ss[k].getD t 0), (dPref k + 2 * t + 1) * d + (dPref k + 2 * t + 1)]
          have hT0_mem : T0 ∈ Ts := by
            refine List.mem_flatMap.2 ⟨blocks[k], List.getElem_mem hk, ?_⟩
            rw [hbget_eq k hk']
            unfold blockTargetSets
            simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩
          obtain ⟨idx_n, hidx_n, hT0_eq⟩ := List.getElem_of_mem hT0_mem
          let idx : Fin TsFin.length := ⟨idx_n, by simpa [TsFin] using hidx_n⟩
          apply hmem idx
          simp only [TsFin, Fin.getElem_fin, List.getElem_map, idx, hT0_eq, mem_finsetOfList,
            T0, List.mem_cons, List.not_mem_nil, or_false]
          right
          rw [hj_val, hr_eq, hc_eq]
        have hrc' : ¬ ((finProdFinEquiv.symm j).1.1 < i ∧ (finProdFinEquiv.symm j).2.1 < i) := hrc
        have hnotY' : ¬ IsYCoord (finProdFinEquiv.symm j).1.1 (finProdFinEquiv.symm j).2.1 := hnotY
        simp only [hrc', hnotY', or_self, ↓reduceIte, Sum.elim_inr]
        rw [hj_rc, hρSub_apply, Equiv.symm_apply_apply]
        simp only [hrc, ↓reduceDIte]
  -- Step B: Prefix induction on `k ≤ Ss.length`.
  let M_full : Matrix (Fin d) (Fin d) (MvPolynomial (Fin (d * d)) ℚ) :=
    (genericMatrix ℚ d).map (projection ρKeep)
  let M_pref (k : ℕ) : Matrix (Fin (dPref k)) (Fin (dPref k)) (MvPolynomial (Fin (d * d)) ℚ) :=
    M_full.submatrix (Fin.castLE (hdPref_le k)) (Fin.castLE (hdPref_le k))
  have hM_full_vars (a b : Fin d) :
      ∀ v ∈ (M_full a b).vars, v = finProdFinEquiv (a, b) := by
    intro v hv
    simp only [M_full, Matrix.map_apply, genericMatrix, Matrix.of_apply, projection_X] at hv
    dsimp only [ρKeep] at hv
    split_ifs at hv
    · simp only [Sum.elim_inl, MvPolynomial.vars_X, Finset.mem_singleton] at hv
      exact hv
    · simp at hv
  have hM_pref_vars (k : ℕ) :
      ∀ v ∈ (M_pref k).permanent.vars, (finProdFinEquiv.symm v).1.1 < dPref k := by
    refine vars_permanent_subset (M_pref k) fun a b v hv => ?_
    have heq := hM_full_vars (Fin.castLE (hdPref_le k) a) (Fin.castLE (hdPref_le k) b) v hv
    rw [heq, Equiv.symm_apply_apply]
    exact a.2
  have hpref_ind (k : ℕ) (hk : k ≤ Ss.length) :
      iterBoolSum (((blocks.take k).flatMap (blockTargetSets i d)).map (finsetOfList (d * d)))
          (M_pref k).permanent =
        rename embed
          (iterBoolSum ((Ss.take k).map (finsetOfList (i * i))) (genericMatrix ℚ i).permanent) := by
    induction k with
    | zero =>
      simp only [List.take_zero, List.flatMap_nil, List.map_nil, iterBoolSum_nil]
      have hM0 : M_pref 0 =
          ((genericMatrix ℚ i).map (rename embed)).submatrix
            (finCongr hdPref_0) (finCongr hdPref_0) := by
        refine Matrix.ext fun a b => ?_
        have ha : a.1 < i := by omega
        have hb : b.1 < i := by omega
        simp only [M_pref, M_full, Matrix.submatrix_apply, Matrix.map_apply, genericMatrix,
          Matrix.of_apply, projection_X, rename_X, finCongr_apply]
        dsimp only [ρKeep]
        simp only [Equiv.symm_apply_apply, Fin.val_castLE, ha, hb, and_self, true_or, ↓reduceIte,
          Sum.elim_inl]
        congr 1
        dsimp only [embed]
        rw [Equiv.symm_apply_apply]
        congr 1
      rw [hM0, Matrix.permanent_submatrix_equiv_equiv, AlgHom.map_permanent]
    | succ k ih =>
      have hk_lt : k < Ss.length := by omega
      have hbk_lt : k < blocks.length := hblen.symm ▸ hk_lt
      have htake_S : Ss.take (k + 1) = Ss.take k ++ [Ss[k]] :=
        List.take_succ_eq_append_getElem hk_lt
      have htake_B : blocks.take (k + 1) = blocks.take k ++ [blocks[k]] :=
        List.take_succ_eq_append_getElem hbk_lt
      have hblk_k : blocks[k] = (dPref k, Ss[k]) := hbget_eq k hk_lt
      have hSk_info := hSs.1 Ss[k] (List.getElem_mem hk_lt)
      -- Helper: `(finsetOfList (i*i) Ss[k]).image embed` is disjoint from every set in `TsPref k`.
      let Tk_img : Finset (Fin (d * d)) := (finsetOfList (i * i) Ss[k]).image embed
      have hTk_disj_pref : ∀ T ∈ ((blocks.take k).flatMap (blockTargetSets i d)).map
          (finsetOfList (d * d)), Disjoint Tk_img T := by
        intro T hT
        obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hT
        obtain ⟨blk, hblk, hLbl⟩ := List.mem_flatMap.1 hL
        obtain ⟨a, ha_take, rfl⟩ := List.getElem_of_mem hblk
        have ha_lt : a < k := by rw [List.length_take] at ha_take; omega
        have ha_bl : a < blocks.length := by omega
        have ha_s : a < Ss.length := by omega
        rw [List.getElem_take] at hLbl
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx1
        rw [mem_finsetOfList] at hv hx2
        rw [hembed_val] at hx2
        have hSka : List.Disjoint Ss[a] Ss[k] :=
          (List.pairwise_iff_getElem.1 hSs.2) a k ha_s hk_lt ha_lt
        have hSa_info := hSs.1 Ss[a] (List.getElem_mem ha_s)
        rcases (hblk_valid_sets a ha_bl).2 L hLbl (embNat v.1) hx2 with
          ⟨u, hu, heq⟩ | ⟨t, ht, hgt, heq⟩
        · rw [hbget_eq a ha_s] at hu
          have huv := hemb_inj (hSk_info.2 v.1 hv) (hSa_info.2 u hu) heq
          exact hSka (huv ▸ hu) hv
        · rw [hbget_eq a ha_s] at heq
          exact hemb_ne_y (hSk_info.2 v.1 hv) (hdPref_0 ▸ hdPref_mono (Nat.zero_le a)) heq
      have hSk_disj_pref : ∀ T ∈ (Ss.take k).map (finsetOfList (i * i)),
          Disjoint (finsetOfList (i * i) Ss[k]) T := by
        intro T hT
        obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hT
        obtain ⟨a, ha_take, rfl⟩ := List.getElem_of_mem hL
        have ha_lt : a < k := by rw [List.length_take] at ha_take; omega
        have ha_s : a < Ss.length := by omega
        rw [List.getElem_take]
        have hSka : List.Disjoint Ss[a] Ss[k] :=
          (List.pairwise_iff_getElem.1 hSs.2) a k ha_s hk_lt ha_lt
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [mem_finsetOfList] at hx1 hx2
        exact hSka hx2 hx1
      have hstep_common :
          iterBoolSum (((blocks.take k).flatMap (blockTargetSets i d)).map (finsetOfList (d * d)))
              (boolSumOn Tk_img (M_pref k).permanent) =
            rename embed (iterBoolSum ((Ss.take (k + 1)).map (finsetOfList (i * i)))
              (genericMatrix ℚ i).permanent) := by
        rw [← boolSumOn_iterBoolSum_comm_reduce Tk_img _ hTk_disj_pref, ih (by omega),
          boolSumOn_rename_of_injective hembed_inj,
          boolSumOn_iterBoolSum_comm_reduce _ _ hSk_disj_pref]
        congr 1
        rw [htake_S, List.map_append, iterBoolSum_append, List.map_singleton,
          iterBoolSum_cons, iterBoolSum_nil]
      rw [htake_B, List.flatMap_append, List.flatMap_singleton, List.map_append, iterBoolSum_append,
        hblk_k]
      by_cases hle2 : Ss[k].length ≤ 2
      · have hdim0 : redBlockDim Ss[k] = 0 := by simp [redBlockDim, hle2]
        have hdp_eq : dPref (k + 1) = dPref k := by rw [hdPref_succ k hk_lt, hdim0, add_zero]
        have hM_eq : (M_pref (k + 1)).permanent = (M_pref k).permanent := by
          rw [← Matrix.permanent_submatrix_equiv_equiv
            (finCongr hdp_eq.symm) (finCongr hdp_eq.symm)]
          rfl
        have hT_eq : (blockTargetSets i d (dPref k, Ss[k])).map (finsetOfList (d * d)) =
            [Tk_img] := by
          unfold blockTargetSets
          simp only [hle2, decide_true, ↓reduceIte, List.map_singleton]
          congr 1
          ext x
          simp only [mem_finsetOfList, List.mem_map, Finset.mem_image, Tk_img]
          constructor
          · rintro ⟨v, hv, hvx⟩
            have hvlt : v < i * i := hSk_info.2 v hv
            refine ⟨⟨v, hvlt⟩, hv, Fin.ext ?_⟩
            rw [hembed_val]; exact hvx
          · rintro ⟨v, hv, rfl⟩
            exact ⟨v.1, hv, (hembed_val v).symm⟩
        rw [hM_eq, hT_eq, iterBoolSum_cons, iterBoolSum_nil]
        exact hstep_common
      · have hm3 : 3 ≤ Ss[k].length := by omega
        have hdim : redBlockDim Ss[k] = 2 * Ss[k].length := by simp [redBlockDim, hle2]
        have hdp_eq : dPref (k + 1) = dPref k + 2 * Ss[k].length := by
          rw [hdPref_succ k hk_lt, hdim]
        let m := Ss[k].length
        let eK : Fin (dPref k) ⊕ (Fin (m - 1 + 1) × Fin 2) ≃ Fin (dPref (k + 1)) :=
          { toFun := fun x =>
              match x with
              | .inl a => ⟨a.1, by omega⟩
              | .inr (t, b) => ⟨dPref k + 2 * t.1 + b.1, by omega⟩
            invFun := fun z =>
              if h : z.1 < dPref k then .inl ⟨z.1, h⟩
              else .inr (⟨(z.1 - dPref k) / 2, by omega⟩, ⟨(z.1 - dPref k) % 2, by omega⟩)
            left_inv := by
              rintro (a | ⟨t, b⟩)
              · simp [a.2]
              · have hnot : ¬ (dPref k + 2 * t.1 + b.1 < dPref k) := by omega
                simp only [hnot, ↓reduceDIte]
                congr 1
                exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
            right_inv := by
              intro z
              dsimp only
              split_ifs with h
              · rfl
              · exact Fin.ext (by dsimp; omega) }
        let yK : Fin (m - 1 + 1) → Fin (d * d) := fun t =>
          finProdFinEquiv
            (⟨dPref k + 2 * t.1 + 1, by have := hdPref_le (k + 1); omega⟩,
             ⟨dPref k + 2 * t.1 + 1, by have := hdPref_le (k + 1); omega⟩)
        let xK : Fin (m - 1 + 1) → Fin (d * d) := fun t =>
          embed ⟨Ss[k][t.1]'(by omega), hSk_info.2 _ (List.getElem_mem (by omega))⟩
        have hM_blk : (M_pref (k + 1)).submatrix eK eK =
            Matrix.fromBlocks (M_pref k) 0 0
              (eqIndicatorMatrixPerm (m - 1) fun t => X (yK t)) := by
          refine Matrix.ext fun u v => ?_
          rcases u with a | ⟨p1, p2⟩ <;> rcases v with b | ⟨q1, q2⟩
          · rfl
          · simp only [Matrix.submatrix_apply, M_pref, M_full, Matrix.map_apply, genericMatrix,
              Matrix.of_apply, projection_X, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, eK,
              Equiv.coe_fn_mk]
            dsimp only [ρKeep]
            rw [Equiv.symm_apply_apply]
            have hnot1 : ¬ (a.1 < i ∧ dPref k + 2 * q1.1 + q2.1 < i) := by
              have := hdPref_0 ▸ hdPref_mono (Nat.zero_le k); omega
            have hnot2 : ¬ IsYCoord a.1 (dPref k + 2 * q1.1 + q2.1) := by
              rintro ⟨j, -, -, t, -, h1, h2⟩; omega
            simp only [Fin.val_castLE, hnot1, hnot2, or_self, ↓reduceIte, Sum.elim_inr]
            have hscan : blockScanEntry blocks a.1 (dPref k + 2 * q1.1 + q2.1) = 0 := by
              refine blockScanEntry_of_none fun blk hblk ⟨hw, h1, h2, h3, h4⟩ => ?_
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hblk
              have hj' : j < Ss.length := hblen ▸ hj
              rw [hbget_eq j hj'] at hw h1 h2 h3 h4
              dsimp only at hw h1 h2 h3 h4
              by_cases hjk : j < k
              · have := hblk_disj j k hj' hk_lt hjk; omega
              · have := hdPref_mono (show k ≤ j by omega); omega
            rw [hscan, map_zero]
          · simp only [Matrix.submatrix_apply, M_pref, M_full, Matrix.map_apply, genericMatrix,
              Matrix.of_apply, projection_X, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, eK,
              Equiv.coe_fn_mk]
            dsimp only [ρKeep]
            rw [Equiv.symm_apply_apply]
            have hnot1 : ¬ (dPref k + 2 * p1.1 + p2.1 < i ∧ b.1 < i) := by
              have := hdPref_0 ▸ hdPref_mono (Nat.zero_le k); omega
            have hnot2 : ¬ IsYCoord (dPref k + 2 * p1.1 + p2.1) b.1 := by
              rintro ⟨j, -, -, t, -, h1, h2⟩; omega
            simp only [Fin.val_castLE, hnot1, hnot2, or_self, ↓reduceIte, Sum.elim_inr]
            have hscan : blockScanEntry blocks (dPref k + 2 * p1.1 + p2.1) b.1 = 0 := by
              refine blockScanEntry_of_none fun blk hblk ⟨hw, h1, h2, h3, h4⟩ => ?_
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hblk
              have hj' : j < Ss.length := hblen ▸ hj
              rw [hbget_eq j hj'] at hw h1 h2 h3 h4
              dsimp only at hw h1 h2 h3 h4
              by_cases hjk : j < k
              · have := hblk_disj j k hj' hk_lt hjk; omega
              · have := hdPref_mono (show k ≤ j by omega); omega
            rw [hscan, map_zero]
          · simp only [Matrix.submatrix_apply, M_pref, M_full, Matrix.map_apply, genericMatrix,
              Matrix.of_apply, projection_X, Matrix.fromBlocks_apply₂₂, eK, Equiv.coe_fn_mk]
            dsimp only [ρKeep]
            rw [Equiv.symm_apply_apply]
            have hnot1 : ¬ (dPref k + 2 * p1.1 + p2.1 < i ∧ dPref k + 2 * q1.1 + q2.1 < i) := by
              have := hdPref_0 ▸ hdPref_mono (Nat.zero_le k); omega
            by_cases hdiag : p1 = q1 ∧ p2 = 1 ∧ q2 = 1
            · obtain ⟨rfl, rfl, rfl⟩ := hdiag
              have hY : IsYCoord (dPref k + 2 * p1.1 + 1) (dPref k + 2 * p1.1 + 1) :=
                ⟨k, hk_lt, hle2, p1.1, by omega, rfl, rfl⟩
              simp only [Fin.val_castLE, Fin.val_one, hY, or_true, ↓reduceIte, Sum.elim_inl]
              rw [eqIndicatorMatrixPerm_apply_of_ne_zero (by omega)]
              simp [yK]
            · have hnotY : ¬ IsYCoord (dPref k + 2 * p1.1 + p2.1) (dPref k + 2 * q1.1 + q2.1) := by
                rintro ⟨j, hj', hgt_j, t, ht_j, h1, h2⟩
                have hjk : j = k := by
                  by_contra hne
                  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                  · have hdj : redBlockDim Ss[j] = 2 * Ss[j].length := by
                      simp [redBlockDim, hgt_j]
                    have := hblk_disj j k hj' hk_lt hlt; omega
                  · have := hblk_disj k j hk_lt hj' hgt; omega
                subst hjk
                have hp2_val : p2.1 = 1 := by omega
                have hq2_val : q2.1 = 1 := by omega
                have hpq_val : p1.1 = q1.1 := by omega
                exact hdiag ⟨Fin.ext hpq_val, Fin.ext hp2_val, Fin.ext hq2_val⟩
              simp only [Fin.val_castLE, hnot1, hnotY, or_self, ↓reduceIte, Sum.elim_inr]
              have hscan :
                  blockScanEntry blocks (dPref k + 2 * p1.1 + p2.1) (dPref k + 2 * q1.1 + q2.1) =
                    eqIndPermLocalEntry m (2 * p1.1 + p2.1) (2 * q1.1 + q2.1) := by
                have h := blockScanEntry_of_unique (blocks := blocks) (k := k) hbk_lt
                  (r := dPref k + 2 * p1.1 + p2.1) (c := dPref k + 2 * q1.1 + q2.1)
                  (by rw [hblk_k]; dsimp only; omega)
                  (fun j hj hjk ⟨hw, h1, h2, h3, h4⟩ => by
                    have hj' : j < Ss.length := hblen ▸ hj
                    rw [hbget_eq j hj'] at hw h1 h2 h3 h4
                    dsimp only at hw h1 h2 h3 h4
                    rcases Nat.lt_or_gt_of_ne hjk with hlt | hgt
                    · have := hblk_disj j k hj' hk_lt hlt; omega
                    · have := hblk_disj k j hk_lt hj' hgt; omega)
                rw [hblk_k] at h
                dsimp only at h
                have hsub1 : dPref k + 2 * p1.1 + p2.1 - dPref k = 2 * p1.1 + p2.1 := by omega
                have hsub2 : dPref k + 2 * q1.1 + q2.1 - dPref k = 2 * q1.1 + q2.1 := by omega
                rw [hsub1, hsub2] at h
                exact h
              rw [hscan]
              have hne_pair : ¬ ((p1, p2) = (q1, q2) ∧ p2 = 1) := by
                rintro ⟨heq, rfl⟩
                exact hdiag ⟨congrArg Prod.fst heq, rfl, (congrArg Prod.snd heq).symm⟩
              exact eqIndPermLocalEntry_eq_matrix hm3 (fun t => X (yK t)) (p1, p2) (q1, q2) hne_pair
        have hM_perm :
            (M_pref (k + 1)).permanent = eqSumFilterPoly ℚ yK * (M_pref k).permanent := by
          rw [← Matrix.permanent_submatrix_equiv_equiv eK eK, hM_blk,
            Matrix.permanent_fromBlocks_zero₂₁, perm_eqIndicatorMatrixPerm, ← eqSumFilterPoly_eq]
          exact mul_comm _ _
        have hT_eq : (blockTargetSets i d (dPref k, Ss[k])).map (finsetOfList (d * d)) =
            List.ofFn fun t : Fin (m - 1 + 1) => ({xK t, yK t} : Finset (Fin (d * d))) := by
          unfold blockTargetSets
          simp only [hle2, decide_false, Bool.false_eq_true, ↓reduceIte]
          apply List.ext_getElem
          · simp [m]; omega
          · intro idx h1 h2
            have hidx_lt : idx < m := by
              simp only [List.length_map, List.length_range] at h1; exact h1
            simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
            ext z
            simp only [mem_finsetOfList, List.mem_cons, List.not_mem_nil, or_false,
              Finset.mem_insert, Finset.mem_singleton]
            have hget : Ss[k].getD idx 0 = Ss[k][idx]'hidx_lt := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]; rfl
            rw [hget]
            have hx_val : (xK ⟨idx, by omega⟩).1 = embNat (Ss[k][idx]'hidx_lt) := by
              dsimp only [xK]; rw [hembed_val]
            have hy_val : (yK ⟨idx, by omega⟩).1 =
                (dPref k + 2 * idx + 1) * d + (dPref k + 2 * idx + 1) := by
              dsimp only [yK, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
              rw [Nat.add_comm, Nat.mul_comm]
            simp only [Fin.ext_iff, hx_val, hy_val]
            rfl
        have hxK_inj : Function.Injective xK := by
          intro a b h
          have h1 := hembed_inj h
          have h2 : Ss[k][a.1]'(by omega) = Ss[k][b.1]'(by omega) := congrArg Fin.val h1
          exact Fin.ext ((List.Nodup.getElem_inj_iff hSk_info.1).1 h2)
        have hyK_inj : Function.Injective yK := by
          intro a b h
          have h1 := congrArg (fun p : Fin d × Fin d => p.1.1) (finProdFinEquiv.injective h)
          dsimp only at h1
          exact Fin.ext (by omega)
        have hxyK : ∀ a b, xK a ≠ yK b := by
          intro a b h
          have h1 := congrArg Fin.val h
          have hx_val : (xK a).1 = embNat (Ss[k][a.1]'(by omega)) := by
            dsimp only [xK]; rw [hembed_val]
          have hy_val : (yK b).1 =
              (dPref k + 2 * b.1 + 1) * d + (dPref k + 2 * b.1 + 1) := by
            dsimp only [yK, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
            rw [Nat.add_comm, Nat.mul_comm]
          rw [hx_val, hy_val] at h1
          exact hemb_ne_y (hSk_info.2 _ (List.getElem_mem (by omega)))
            (hdPref_0 ▸ hdPref_mono (Nat.zero_le k)) h1
        have hyK_not_vars : ∀ t : Fin (m - 1 + 1), yK t ∉ (M_pref k).permanent.vars := by
          intro t ht
          have hlt := hM_pref_vars k (yK t) ht
          dsimp only [yK] at hlt
          rw [Equiv.symm_apply_apply] at hlt
          dsimp only at hlt
          omega
        have himg_eq : Finset.univ.image xK = Tk_img := by
          ext z
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Tk_img, mem_finsetOfList]
          constructor
          · rintro ⟨t, rfl⟩
            exact ⟨⟨Ss[k][t.1]'(by omega), hSk_info.2 _ (List.getElem_mem (by omega))⟩,
              List.getElem_mem (by omega), rfl⟩
          · rintro ⟨v, hv, rfl⟩
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hv
            refine ⟨⟨idx, by omega⟩, ?_⟩
            dsimp only [xK]
            congr 1
            exact Fin.ext hget
        rw [hM_perm, hT_eq,
          iterBoolSum_pair_mul_eqSumFilter xK yK hxK_inj hyK_inj hxyK _ hyK_not_vars, himg_eq]
        exact hstep_common
  -- Step C: Combine Steps A, B, C!
  have hfull_eq : (M_pref Ss.length).permanent =
      projection ρKeep (genericMatrix ℚ d).permanent := by
    rw [AlgHom.map_permanent, ← Matrix.permanent_submatrix_equiv_equiv
      (finCongr hdPref_end.symm) (finCongr hdPref_end.symm)]
    rfl
  have hB := hpref_ind Ss.length le_rfl
  rw [List.take_of_length_le le_rfl, List.take_of_length_le (by omega), hfull_eq] at hB
  rw [hcomm, hB, hproj_rename]

/-- Correctness of `permReduceSum` on valid disjoint variable sets. -/
theorem permReduceSum_spec (i : ℕ) (Ss : VarSetsCode) (hSs : ValidVarSets (i * i) Ss) :
    let res := permReduceSum (i, Ss)
    res.2.1 ≠ 0 ∧ ValidSubst ((permFamily ℚ).vars res.1) ((permFamily ℚ).vars i) res.2.2.1 ∧
      ValidVarSets ((permFamily ℚ).vars res.1) res.2.2.2 ∧ (∀ T ∈ res.2.2.2, T.length ≤ 2) ∧
      iterBoolSum (Ss.map (finsetOfList ((permFamily ℚ).vars i))) ((permFamily ℚ).poly i) =
        C res.2.1 * projection (substOfList res.2.2.1)
          (iterBoolSum (res.2.2.2.map (finsetOfList ((permFamily ℚ).vars res.1)))
            ((permFamily ℚ).poly res.1)) :=
  permReduceSum_spec_aux i Ss hSs

/-! ### Polynomial-time certificate for `permReduceSum` -/

section PolyTimeReduce

private abbrev encBlk : (ℕ × List ℕ) ↪ List Bool := encPair encUnary (encList encUnary)

private abbrev encBlocks : List (ℕ × List ℕ) ↪ List Bool := encList encBlk

private theorem sum_length_le_encVarSets (Ss : VarSetsCode) :
    (Ss.map List.length).sum ≤ (encVarSets Ss).length := by
  induction Ss with
  | nil => simp
  | cons S Ss ih =>
    rw [encVarSets_cons, List.length_append, List.map_cons, List.sum_cons]
    have h1 : S.length ≤ (encList encUnary S).length := length_le_length_encList' encUnary S
    have h2 : (encList encUnary S).length ≤ (frame (encList encUnary S)).length := by simp; omega
    omega

private theorem computableInPolyTime_redBlockDim :
    ComputableInPolyTime redBlockDim (encList encUnary) encUnary := by
  have hlen : ComputableInPolyTime (fun S : List ℕ => S.length) (encList encUnary) encUnary :=
    ComputableInPolyTime.length encUnary
  have hle : ComputableInPolyTime (fun S : List ℕ => decide (S.length ≤ 2))
      (encList encUnary) encBool :=
    ComputableInPolyTime.unary_le.comp (hlen.prod (ComputableInPolyTime.const 2))
  exact ComputableInPolyTime.ite' hle (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hlen)

private theorem computableInPolyTime_attachOffsets :
    ComputableInPolyTime (fun p : ℕ × VarSetsCode => attachOffsets p.1 p.2)
      (encPair encUnary encVarSets) (encPair encUnary encBlocks) := by
  let eIn := encPair encUnary encVarSets
  let eSt := encPair encUnary encBlocks
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × List ℕ)) × List ℕ =>
        (q.1.1 + redBlockDim q.2, q.1.2 ++ [(q.1.1, q.2)]))
      (encPair eSt (encList encUnary)) eSt := by
    have h1 : ComputableInPolyTime
        (fun q : (ℕ × List (ℕ × List ℕ)) × List ℕ => q.1)
        (encPair eSt (encList encUnary)) (encPair encUnary (encList encBlk)) :=
      ComputableInPolyTime.fst (encPair encUnary (encList encBlk)) (encList encUnary)
    have hS : ComputableInPolyTime
        (fun q : (ℕ × List (ℕ × List ℕ)) × List ℕ => q.2)
        (encPair eSt (encList encUnary)) (encList encUnary) :=
      ComputableInPolyTime.snd (encPair encUnary (encList encBlk)) (encList encUnary)
    have hoff : ComputableInPolyTime
        (fun q : (ℕ × List (ℕ × List ℕ)) × List ℕ => q.1.1)
        (encPair eSt (encList encUnary)) encUnary :=
      h1.fst'
    have hblks : ComputableInPolyTime
        (fun q : (ℕ × List (ℕ × List ℕ)) × List ℕ => q.1.2)
        (encPair eSt (encList encUnary)) (encList encBlk) :=
      h1.snd'
    have hdim := computableInPolyTime_redBlockDim.comp hS
    have hnewOff := ComputableInPolyTime.unary_add' hoff hdim
    have hpair : ComputableInPolyTime
        (fun q : (ℕ × List (ℕ × List ℕ)) × List ℕ => (q.1.1, q.2))
        (encPair eSt (encList encUnary)) encBlk :=
      hoff.prod hS
    have hnil : ComputableInPolyTime
        (fun _ : (ℕ × List (ℕ × List ℕ)) × List ℕ => ([] : List (ℕ × List ℕ)))
        (encPair eSt (encList encUnary)) (encList encBlk) :=
      ComputableInPolyTime.const []
    exact hnewOff.prod (hblks.listAppend' (hpair.cons' hnil))
  let L (p : ℕ × VarSetsCode) : ℕ := (eIn p).length
  let bound (p : ℕ × VarSetsCode) : ℕ :=
    2 * (3 * L p) + (1 + L p * (2 * (2 * (3 * L p) + (1 + L p)) + 1))
  have hbound_poly : PolyBounded (fun p => (eIn p).length) bound := by
    change PolyBounded (fun p => (eIn p).length)
      (fun p => 2 * (3 * (eIn p).length) +
        (1 + (eIn p).length * (2 * (2 * (3 * (eIn p).length) + (1 + (eIn p).length)) + 1)))
    exact ((PolyBounded.const 2).mul ((PolyBounded.const 3).mul PolyBounded.self)).add
      ((PolyBounded.const 1).add (PolyBounded.self.mul
        (((PolyBounded.const 2).mul (((PolyBounded.const 2).mul
          ((PolyBounded.const 3).mul PolyBounded.self)).add
            ((PolyBounded.const 1).add PolyBounded.self))).add (PolyBounded.const 1))))
  let Inv (p : ℕ × VarSetsCode) (consumed : VarSetsCode) (st : ℕ × List (ℕ × List ℕ)) : Prop :=
    st.1 ≤ p.1 + 2 * (consumed.map List.length).sum ∧
    st.2.length = consumed.length ∧
    ∀ b ∈ st.2, b.1 ≤ st.1 ∧ b.2 ∈ p.2
  have hSs_in : ComputableInPolyTime (fun p : ℕ × VarSetsCode => p.2)
      (encPair encUnary encVarSets) (encList (encList encUnary)) :=
    ComputableInPolyTime.snd encUnary (encList (encList encUnary))
  have hinit_in : ComputableInPolyTime
      (fun p : ℕ × VarSetsCode => (p.1, ([] : List (ℕ × List ℕ))))
      (encPair encUnary encVarSets) eSt :=
    (ComputableInPolyTime.fst encUnary encVarSets).prod (ComputableInPolyTime.const [])
  refine (ComputableInPolyTime.foldl_spec hSs_in hinit_in hstep Inv ?_ ?_ hbound_poly ?_).1
  · intro p; simp [Inv]
  · intro p consumed st S hpref ⟨hoff, hlen, hmem⟩
    have hS_mem : S ∈ p.2 := hpref.subset (by simp)
    have hdim_le : redBlockDim S ≤ 2 * S.length := by
      unfold redBlockDim; split_ifs <;> omega
    refine ⟨?_, by simp [hlen], fun b hb => ?_⟩
    · simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      omega
    · rcases List.mem_append.1 hb with hb1 | hb2
      · have h := hmem b hb1
        exact ⟨by omega, h.2⟩
      · simp only [List.mem_singleton] at hb2
        subst hb2
        exact ⟨by omega, hS_mem⟩
  · intro p consumed st hpref ⟨hoff, hlen, hmem⟩
    have hi_le : p.1 ≤ L p := by
      have h := length_le_encPair_left encUnary encVarSets p
      simp only [encUnary_apply, List.length_replicate] at h
      exact h
    have hSs_le : (encVarSets p.2).length ≤ L p := length_le_encPair_right encUnary encVarSets p
    have hcons_sum : (consumed.map List.length).sum ≤ (p.2.map List.length).sum := by
      obtain ⟨rest, hr⟩ := hpref
      rw [← hr, List.map_append, List.sum_append]
      omega
    have hsum_le : (p.2.map List.length).sum ≤ L p :=
      (sum_length_le_encVarSets p.2).trans hSs_le
    have hst1_le : st.1 ≤ 3 * L p := by omega
    have hst2_len : st.2.length ≤ L p := by
      have h1 := hpref.length_le
      have h2 := length_le_length_encList' (encList encUnary) p.2
      have h3 : (encList (encList encUnary) p.2).length ≤ L p := hSs_le
      omega
    have hblk_enc : ∀ b ∈ st.2, (encBlk b).length ≤ 2 * (3 * L p) + (1 + L p) := by
      intro b hb
      have hb_info := hmem b hb
      have hS_enc : (encList encUnary b.2).length ≤ L p :=
        (mem_length_le_encList' (encList encUnary) hb_info.2).trans hSs_le
      dsimp only [encBlk]
      rw [length_encPair]
      simp only [encUnary_apply, List.length_replicate]
      omega
    have hst2_enc : (encBlocks st.2).length ≤ L p * (2 * (2 * (3 * L p) + (1 + L p)) + 1) :=
      (length_encList_le encBlk st.2 hblk_enc).trans (Nat.mul_le_mul_right _ hst2_len)
    rw [length_encPair]
    simp only [encUnary_apply, List.length_replicate, bound]
    omega

private theorem computableInPolyTime_eqIndPermLocalEntry :
    ComputableInPolyTime (fun q : ℕ × ℕ × ℕ => eqIndPermLocalEntry q.1 q.2.1 q.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encRat := by
  let eQ := encPair encUnary (encPair encUnary encUnary)
  have hm := ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)
  have hlr := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).fst'
  have hlc := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).snd'
  obtain ⟨hpr, htr⟩ := unary_divMod_poly hlr (ComputableInPolyTime.const 2)
  obtain ⟨hpc, htc⟩ := unary_divMod_poly hlc (ComputableInPolyTime.const 2)
  have heq_p := ComputableInPolyTime.unary_beq hpr hpc
  have h00 := bool_and_poly
    (ComputableInPolyTime.unary_beq htr (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.unary_beq htc (ComputableInPolyTime.const 0))
  have h11 := bool_and_poly
    (ComputableInPolyTime.unary_beq htr (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.unary_beq htc (ComputableInPolyTime.const 1))
  have hprev := ComputableInPolyTime.ite'
    (ComputableInPolyTime.unary_beq hpc (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.unary_sub' hm (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.unary_sub' hpc (ComputableInPolyTime.const 1))
  have hcyc := bool_and_poly h00 (ComputableInPolyTime.unary_beq hpr hprev)
  exact ComputableInPolyTime.ite' heq_p
    (ComputableInPolyTime.ite' h00 (ComputableInPolyTime.const (-1 : ℚ))
      (ComputableInPolyTime.ite' h11 (ComputableInPolyTime.const (0 : ℚ))
        (ComputableInPolyTime.const (1 : ℚ))))
    (ComputableInPolyTime.ite' hcyc (ComputableInPolyTime.const (1 : ℚ))
      (ComputableInPolyTime.const (0 : ℚ)))

private theorem eqIndPermLocalEntry_mem (m lr lc : ℕ) :
    eqIndPermLocalEntry m lr lc = -1 ∨ eqIndPermLocalEntry m lr lc = 0 ∨
      eqIndPermLocalEntry m lr lc = 1 := by
  unfold eqIndPermLocalEntry
  dsimp only
  split_ifs <;> simp

private theorem computableInPolyTime_blockScanEntry :
    ComputableInPolyTime (fun q : List (ℕ × List ℕ) × ℕ × ℕ => blockScanEntry q.1 q.2.1 q.2.2)
      (encPair encBlocks (encPair encUnary encUnary)) encRat := by
  let ePar := encPair encUnary encUnary
  let eIn := encPair encBlocks ePar
  let eStep := encPair (encPair ePar encRat) encBlk
  let stepFn (rc : ℕ × ℕ) (acc : ℚ) (blk : ℕ × List ℕ) : ℚ :=
    let off := blk.1
    let S := blk.2
    let w := redBlockDim S
    if decide (0 < w) && decide (off ≤ rc.1) && decide (rc.1 < off + w) &&
        decide (off ≤ rc.2) && decide (rc.2 < off + w) then
      eqIndPermLocalEntry S.length (rc.1 - off) (rc.2 - off)
    else acc
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℚ) × (ℕ × List ℕ) => stepFn p.1.1 p.1.2 p.2) eStep encRat := by
    have h1 := ComputableInPolyTime.fst (encPair ePar encRat) encBlk
    have hblk := ComputableInPolyTime.snd (encPair ePar encRat) encBlk
    have hrc := h1.fst'
    have hacc := h1.snd'
    have hr := hrc.fst'
    have hc := hrc.snd'
    have hoff := hblk.fst'
    have hS := hblk.snd'
    have hlen := (ComputableInPolyTime.length encUnary).comp hS
    have hw := computableInPolyTime_redBlockDim.comp hS
    have hcond1 := ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 0).prod hw)
    have hcond2 := ComputableInPolyTime.unary_le.comp (hoff.prod hr)
    have hcond3 := ComputableInPolyTime.unary_lt.comp
      (hr.prod (ComputableInPolyTime.unary_add' hoff hw))
    have hcond4 := ComputableInPolyTime.unary_le.comp (hoff.prod hc)
    have hcond5 := ComputableInPolyTime.unary_lt.comp
      (hc.prod (ComputableInPolyTime.unary_add' hoff hw))
    have hcond := bool_and_poly (bool_and_poly (bool_and_poly (bool_and_poly
      hcond1 hcond2) hcond3) hcond4) hcond5
    have hval := computableInPolyTime_eqIndPermLocalEntry.comp
      (hlen.prod ((ComputableInPolyTime.unary_sub' hr hoff).prod
        (ComputableInPolyTime.unary_sub' hc hoff)))
    exact ComputableInPolyTime.ite' hcond hval hacc
  let Cmax : ℕ := max (encRat (-1)).length (max (encRat 0).length (encRat 1).length)
  let Inv (_ : List (ℕ × List ℕ) × ℕ × ℕ) (_ : List (ℕ × List ℕ)) (acc : ℚ) : Prop :=
    acc = -1 ∨ acc = 0 ∨ acc = 1
  have hfold := (ComputableInPolyTime.foldlWith_spec
    (ComputableInPolyTime.snd encBlocks ePar)
    (ComputableInPolyTime.fst encBlocks ePar)
    (ComputableInPolyTime.const (0 : ℚ))
    hstep Inv
    (fun _ => Or.inr (Or.inl rfl))
    (fun _ _ acc blk _ hacc => by
      dsimp only [stepFn]
      split_ifs
      · exact eqIndPermLocalEntry_mem _ _ _
      · exact hacc)
    (PolyBounded.const Cmax)
    (fun _ _ acc _ hacc => by
      rcases hacc with rfl | rfl | rfl <;> dsimp only [Cmax] <;> omega)).1
  exact hfold

/-- Polynomial-time certificate for `permReduceSum`. -/
theorem computableInPolyTime_permReduceSum :
    ComputableInPolyTime permReduceSum (encPair encUnary encVarSets)
      (encPair encUnary (encPair encRat (encPair encSubst encVarSets))) := by
  let eIn := encPair encUnary encVarSets
  have hi := ComputableInPolyTime.fst encUnary encVarSets
  have hatt := computableInPolyTime_attachOffsets
  have hd := hatt.fst'
  have hblks := hatt.snd'
  -- Entry map for ρ
  have hrange : ComputableInPolyTime
      (fun p : ℕ × VarSetsCode =>
        List.range ((attachOffsets p.1 p.2).1 * (attachOffsets p.1 p.2).1))
      eIn (encList encUnary) :=
    ComputableInPolyTime.unary_range' (ComputableInPolyTime.unary_mul' hd hd)
  have hρEntry : ComputableInPolyTime
      (fun q : (ℕ × VarSetsCode) × ℕ =>
        permReduceEntry q.1.1 (attachOffsets q.1.1 q.1.2).1 (attachOffsets q.1.1 q.1.2).2 q.2)
      (encPair eIn encUnary) (encSum encUnary encRat) := by
    have hq1 := ComputableInPolyTime.fst eIn encUnary
    have hidx := ComputableInPolyTime.snd eIn encUnary
    have hi' := hi.comp hq1
    have hd' := hd.comp hq1
    have hblks' := hblks.comp hq1
    obtain ⟨hr, hc⟩ := unary_divMod_poly hidx hd'
    have hcond := bool_and_poly
      (ComputableInPolyTime.unary_lt.comp (hr.prod hi'))
      (ComputableInPolyTime.unary_lt.comp (hc.prod hi'))
    have hvar := (ComputableInPolyTime.sumInl encUnary encRat).comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hr hi') hc)
    have hscan := (ComputableInPolyTime.sumInr encUnary encRat).comp
      (computableInPolyTime_blockScanEntry.comp (hblks'.prod (hr.prod hc)))
    exact ComputableInPolyTime.ite' hcond hvar hscan
  have hρ : ComputableInPolyTime
      (fun p : ℕ × VarSetsCode =>
        (List.range ((attachOffsets p.1 p.2).1 * (attachOffsets p.1 p.2).1)).map
          (permReduceEntry p.1 (attachOffsets p.1 p.2).1 (attachOffsets p.1 p.2).2))
      eIn encSubst :=
    ComputableInPolyTime.mapWithInput hrange hρEntry
  -- Target sets `Ts = blocks.flatMap (blockTargetSets i d)`
  have hblkSets : ComputableInPolyTime
      (fun q : (ℕ × VarSetsCode) × (ℕ × List ℕ) =>
        blockTargetSets q.1.1 (attachOffsets q.1.1 q.1.2).1 q.2)
      (encPair eIn encBlk) encVarSets := by
    let eQ := encPair eIn encBlk
    have hq1 := ComputableInPolyTime.fst eIn encBlk
    have hblk := ComputableInPolyTime.snd eIn encBlk
    have hi' := hi.comp hq1
    have hd' := hd.comp hq1
    have hoff := hblk.fst'
    have hS := hblk.snd'
    have hSlen := (ComputableInPolyTime.length encUnary).comp hS
    have hle2 := ComputableInPolyTime.unary_le.comp (hSlen.prod (ComputableInPolyTime.const 2))
    -- Small branch: `[S.map fun v => (v / i) * d + (v % i)]`
    have hsmallMap : ComputableInPolyTime
        (fun q : (ℕ × VarSetsCode) × (ℕ × List ℕ) =>
          q.2.2.map fun v =>
            (v / q.1.1) * (attachOffsets q.1.1 q.1.2).1 + (v % q.1.1))
        eQ (encList encUnary) := by
      refine ComputableInPolyTime.mapWithInput hS ?_
      have hr1 := ComputableInPolyTime.fst eQ encUnary
      have hv := ComputableInPolyTime.snd eQ encUnary
      obtain ⟨hdiv, hmod⟩ := unary_divMod_poly hv (hi'.comp hr1)
      exact ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' hdiv (hd'.comp hr1)) hmod
    have hsmall : ComputableInPolyTime
        (fun q : (ℕ × VarSetsCode) × (ℕ × List ℕ) =>
          [q.2.2.map fun v =>
            (v / q.1.1) * (attachOffsets q.1.1 q.1.2).1 + (v % q.1.1)])
        eQ encVarSets :=
      (ComputableInPolyTime.cons (encList encUnary)).comp
        (hsmallMap.prod (ComputableInPolyTime.const []))
    -- Large branch: `(List.range S.length).map fun t => [embNat (S.getD t 0), y(t)]`
    have hlarge : ComputableInPolyTime
        (fun q : (ℕ × VarSetsCode) × (ℕ × List ℕ) =>
          (List.range q.2.2.length).map fun t =>
            let v := q.2.2.getD t 0
            [(v / q.1.1) * (attachOffsets q.1.1 q.1.2).1 + (v % q.1.1),
             (q.2.1 + 2 * t + 1) * (attachOffsets q.1.1 q.1.2).1 + (q.2.1 + 2 * t + 1)])
        eQ encVarSets := by
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hSlen) ?_
      have hr1 := ComputableInPolyTime.fst eQ encUnary
      have ht := ComputableInPolyTime.snd eQ encUnary
      have hi'' := hi'.comp hr1
      have hd'' := hd'.comp hr1
      have hoff'' := hoff.comp hr1
      have hS'' := hS.comp hr1
      have hv := ComputableInPolyTime.listGetDWithInput hS'' ht 0
      obtain ⟨hdiv, hmod⟩ := unary_divMod_poly hv hi''
      have hemb := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hdiv hd'') hmod
      have hcoord := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' hoff''
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) ht))
        (ComputableInPolyTime.const 1)
      have hy := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' hcoord hd'') hcoord
      have hpair2 := (ComputableInPolyTime.cons encUnary).comp
        (hy.prod (ComputableInPolyTime.const []))
      exact (ComputableInPolyTime.cons encUnary).comp (hemb.prod hpair2)
    exact ComputableInPolyTime.ite' hle2 hsmall hlarge
  have hTs : ComputableInPolyTime
      (fun p : ℕ × VarSetsCode =>
        (attachOffsets p.1 p.2).2.flatMap (blockTargetSets p.1 (attachOffsets p.1 p.2).1))
      eIn encVarSets :=
    ComputableInPolyTime.flatMapWithInput hblks hblkSets
  exact hd.prod ((ComputableInPolyTime.const (1 : ℚ)).prod (hρ.prod hTs))

end PolyTimeReduce

end Papers.arxiv_2502_02442
