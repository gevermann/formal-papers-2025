module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludmila Glinskih and Artur Riazanov, "Partial
   Minimum Branching Program Size Problem Is ETH-Hard", lipics-itcs-2025-54, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.54. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2025_54.Theorem11
public import CslibFrontier.Computability.MCSP.PartialETH
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Foundations.Data.BitString.Binary

/-!
# ETH-Hardness of Partial Branching Program Minimization (Theorems 1, 8, 9 & Corollaries 3, 26)

This module formalizes the ETH-conditional lower bounds for partial branching program
minimization from `lipics-itcs-2025-54`:

* `TotalClassMCSP` and `PartialClassMCSP`: total and partial MCSP languages parameterized by a
  size-bounded function class `hasSize : ∀ m, ℕ → BooleanFunction m → Prop`, together with
  concrete instantiations for general branching programs (`MBPSP`, `PartialMBPSP`), OBDDs
  (`OBDDMCSP`, `PartialOBDDMCSP`), and read-`k` branching programs (`ReadKMCSP k`,
  `PartialReadKMCSP k`).
* `CollapsesToOaBP`: the hypothesis of Corollary 26 that a model of size `m` on `m`-variable
  all-essential functions coincides with oaBPs, verified for `BP` (`collapsesToOaBP_bp`), `OBDD`
  (`collapsesToOaBP_obdd`), and `k`-BP (`collapsesToOaBP_readK`, `1 ≤ k`).
* `ilangoBPReduction`: adaptation of Ilango's `2^{O(n)}`-time reduction with threshold `s = m`
  for non-sink node counts (`PartialMCSP.ilangoInstance` modified to `threshold := 6 * G.1`),
  reducing `(2n × 2n)`-BPIS to `PartialClassMCSP hasSize` whenever `CollapsesToOaBP hasSize`.
* **Theorem 8** (`theorem8_bpis_eth`), **Theorem 9** / **Theorem 1**
  (`theorem1_partialMBPSP_eth`, `theorem9_partialMBPSP_eth_encBinary`, etc.), and
  **Corollaries 3 & 26** (`corollary26_collapsesToOaBP_eth`, `corollary3_bp_eth`,
  `corollary3_obdd_eth`, `corollary3_readK_eth`), for both unary and binary threshold encodings and
  truth-table size `N = 2^m`.

Note that `Cslib.Complexity.CountingNativeEndpoint.not_ETH` refutes `ETH` upstream, so `ETH`-
conditional statements hold vacuously as implications; the reductions, collapse theorems, and
`2^{O(n)}`-time bounds are unconditional.
-/

namespace Papers.lipics_itcs_2025_54

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity Cslib.PartialMCSP Turing.MultiTapeTM

public section

/-! ### Branching Program MCSP Classes and `CollapsesToOaBP` -/

/-- Size-bounded predicate for general branching programs (`nonSinkSize B ≤ s`). -/
@[expose] def bpHasSize (m s : ℕ) (f : BooleanFunction m) : Prop :=
  ∃ B : BranchingProgram (Fin m) Bool, nonSinkSize B ≤ s ∧ B.eval = f

/-- Size-bounded predicate for OBDDs (`ExistsOBDD B ∧ nonSinkSize B ≤ s`). -/
@[expose] def obddHasSize (m s : ℕ) (f : BooleanFunction m) : Prop :=
  ∃ B : BranchingProgram (Fin m) Bool, ExistsOBDD B ∧ nonSinkSize B ≤ s ∧ B.eval = f

/-- Size-bounded predicate for read-`k` branching programs (`IsReadK k B ∧ nonSinkSize B ≤ s`). -/
@[expose] def readKHasSize (k m s : ℕ) (f : BooleanFunction m) : Prop :=
  ∃ B : BranchingProgram (Fin m) Bool, IsReadK k B ∧ nonSinkSize B ≤ s ∧ B.eval = f

/-- Total `𝒞-MCSP` for a size-bounded class predicate `hasSize`. -/
@[expose] def TotalClassMCSP (hasSize : ∀ m, ℕ → BooleanFunction m → Prop) : Set MCSP.Instance :=
  {x | hasSize x.arity x.threshold x.function}

theorem mem_totalClassMCSP_iff {hasSize : ∀ m, ℕ → BooleanFunction m → Prop}
    {x : MCSP.Instance} :
    x ∈ TotalClassMCSP hasSize ↔ hasSize x.arity x.threshold x.function :=
  Iff.rfl

/-- Partial `𝒞-MCSP*` for a size-bounded class predicate `hasSize`. -/
@[expose] def PartialClassMCSP (hasSize : ∀ m, ℕ → BooleanFunction m → Prop) :
    Set PartialMCSP.Instance :=
  {x | ∃ f : BooleanFunction x.arity, x.AgreesWith f ∧ hasSize x.arity x.threshold f}

/-- Total Minimum Branching Program Size Problem (`MBPSP`). -/
@[expose] def MBPSP : Set MCSP.Instance := TotalClassMCSP bpHasSize

/-- Partial Minimum Branching Program Size Problem (`MBPSP*`). -/
@[expose] def PartialMBPSP : Set PartialMCSP.Instance := PartialClassMCSP bpHasSize

/-- Total OBDD minimization (`OBDD-MCSP`). -/
@[expose] def OBDDMCSP : Set MCSP.Instance := TotalClassMCSP obddHasSize

/-- Partial OBDD minimization (`OBDD-MCSP*`). -/
@[expose] def PartialOBDDMCSP : Set PartialMCSP.Instance := PartialClassMCSP obddHasSize

/-- Total `k-BP` minimization (`(k-BP)-MCSP`). -/
@[expose] def ReadKMCSP (k : ℕ) : Set MCSP.Instance := TotalClassMCSP (readKHasSize k)

/-- Partial `k-BP` minimization (`(k-BP)-MCSP*`). -/
@[expose] def PartialReadKMCSP (k : ℕ) : Set PartialMCSP.Instance :=
  PartialClassMCSP (readKHasSize k)

/-- Hypothesis of Corollary 26: on `m`-variable Boolean functions depending on all `m` inputs,
computability in class `𝒞` of size at most `m` coincides with computability by an oaBP. -/
@[expose] def CollapsesToOaBP (hasSize : ∀ m, ℕ → BooleanFunction m → Prop) : Prop :=
  ∀ (m : ℕ) (f : BooleanFunction m), (∀ i : Fin m, EssentialAt f i) →
    (hasSize m m f ↔ ∃ B : BranchingProgram (Fin m) Bool, IsOnceAppearance B ∧ B.eval = f)

theorem collapsesToOaBP_bp : CollapsesToOaBP bpHasSize := by
  intro m f hess
  constructor
  · rintro ⟨B, hle, rfl⟩
    exact ⟨B, (isOnceAppearance_of_nonSinkSize_le_of_forall_essentialAt B hle hess).1, rfl⟩
  · rintro ⟨B, hoa, rfl⟩
    exact ⟨B, nonSinkSize_le_of_isOnceAppearance B hoa, rfl⟩

theorem collapsesToOaBP_obdd : CollapsesToOaBP obddHasSize := by
  intro m f hess
  constructor
  · rintro ⟨B, _, hle, rfl⟩
    exact ⟨B, (isOnceAppearance_of_nonSinkSize_le_of_forall_essentialAt B hle hess).1, rfl⟩
  · rintro ⟨B, hoa, rfl⟩
    exact ⟨B, existsOBDD_of_isOnceAppearance B hoa, nonSinkSize_le_of_isOnceAppearance B hoa, rfl⟩

theorem collapsesToOaBP_readK {k : ℕ} (hk : 1 ≤ k) : CollapsesToOaBP (readKHasSize k) := by
  intro m f hess
  constructor
  · rintro ⟨B, _, hle, rfl⟩
    exact ⟨B, (isOnceAppearance_of_nonSinkSize_le_of_forall_essentialAt B hle hess).1, rfl⟩
  · rintro ⟨B, hoa, rfl⟩
    exact ⟨B, isReadK_of_isOnceAppearance B hoa hk, nonSinkSize_le_of_isOnceAppearance B hoa, rfl⟩

theorem partialMBPSP_eq_partialClassMCSP : PartialMBPSP = PartialClassMCSP bpHasSize := rfl

theorem mem_partialMBPSP_iff {x : PartialMCSP.Instance} :
    x ∈ PartialMBPSP ↔
      ∃ B : BranchingProgram (Fin x.arity) Bool,
        nonSinkSize B ≤ x.threshold ∧ x.AgreesWith B.eval :=
  ⟨fun ⟨_, hAg, B, hle, hEq⟩ => ⟨B, hle, hEq ▸ hAg⟩,
    fun ⟨B, hle, hAg⟩ => ⟨B.eval, hAg, B, hle, rfl⟩⟩

theorem mem_partialOBDDMCSP_iff {x : PartialMCSP.Instance} :
    x ∈ PartialOBDDMCSP ↔
      ∃ B : BranchingProgram (Fin x.arity) Bool,
        ExistsOBDD B ∧ nonSinkSize B ≤ x.threshold ∧ x.AgreesWith B.eval :=
  ⟨fun ⟨_, hAg, B, hO, hle, hEq⟩ => ⟨B, hO, hle, hEq ▸ hAg⟩,
    fun ⟨B, hO, hle, hAg⟩ => ⟨B.eval, hAg, B, hO, hle, rfl⟩⟩

theorem mem_partialReadKMCSP_iff {k : ℕ} {x : PartialMCSP.Instance} :
    x ∈ PartialReadKMCSP k ↔
      ∃ B : BranchingProgram (Fin x.arity) Bool,
        IsReadK k B ∧ nonSinkSize B ≤ x.threshold ∧ x.AgreesWith B.eval :=
  ⟨fun ⟨_, hAg, B, hK, hle, hEq⟩ => ⟨B, hK, hle, hEq ▸ hAg⟩,
    fun ⟨B, hK, hle, hAg⟩ => ⟨B.eval, hAg, B, hK, hle, rfl⟩⟩

/-! ### Reduction Instances for `s = m` (`ilangoBPInstance` & `ilangoBPReduction`) -/

/-- Exact 1-variable identity instance `(id₁, threshold = 1)`: essential on all variables and
computable by a 1-node oaBP. -/
@[expose] def trivialYesBPInstance : PartialMCSP.Instance where
  arity := 1
  table := ![some false, some true]
  threshold := 1

/-- Exact 2-variable parity instance `(XOR₂, threshold = 2)`: essential on all variables and not
computable by any oaBP. -/
@[expose] def trivialNoBPInstance : PartialMCSP.Instance where
  arity := 2
  table := ![some false, some true, some true, some false]
  threshold := 2

theorem trivialNoBPInstance_table (k : Fin (2 ^ 2)) :
    trivialNoBPInstance.table k = ![some false, some true, some true, some false] k :=
  rfl

private theorem bitString_equivFin_one_zero (k : Fin (2 ^ 1)) :
    ((BitString.equivFin 1).symm k) 0 = (k.1 == 1) := by
  fin_cases k <;> decide

private theorem bitString_equivFin_two_eval (k : Fin (2 ^ 2)) :
    xor (((BitString.equivFin 2).symm k) 0) (((BitString.equivFin 2).symm k) 1) =
      xor (k.1.testBit 0) (k.1.testBit 1) := by
  fin_cases k <;> decide

/-- `trivialYesBPInstance` belongs to `PartialClassMCSP hasSize` for any class collapsing to
oaBPs. -/
theorem trivialYesBPInstance_mem {hasSize : ∀ m, ℕ → BooleanFunction m → Prop}
    (hcol : CollapsesToOaBP hasSize) :
    trivialYesBPInstance ∈ PartialClassMCSP hasSize := by
  let f : BooleanFunction 1 := fun x => x 0
  have hf_ag : trivialYesBPInstance.AgreesWith f := by
    intro (x : BitString 1) b hx
    change trivialYesBPInstance.table (BitString.equivFin 1 x) = some b at hx
    have h0 : x 0 = ((BitString.equivFin 1).symm (BitString.equivFin 1 x)) 0 := by
      rw [Equiv.symm_apply_apply]
    dsimp only [trivialYesBPInstance] at hx
    dsimp only [f]
    rw [h0, bitString_equivFin_one_zero]
    generalize hk : BitString.equivFin 1 x = k at hx ⊢
    fin_cases k <;> cases hx <;> rfl
  have hf_ess : ∀ i : Fin 1, EssentialAt f i := by
    intro i
    fin_cases i
    exact ⟨fun _ => false, fun _ => true, fun j hj => absurd (Fin.ext (by omega)) hj, by decide⟩
  let B : BranchingProgram (Fin 1) Bool :=
    { nodes := BranchingProgram.Nodes.node
        (.node (.node .empty (.sink false)) (.sink true))
        (.branch 0 fun b => if b then ⟨1, by omega⟩ else ⟨0, by omega⟩)
      start := ⟨2, by omega⟩ }
  have hev : B.eval = f := by
    funext x
    have hx : x = (fun _ => x 0) := funext fun j => by fin_cases j; rfl
    rw [hx]
    cases x 0 <;> decide
  have hns : nonSinkSize B ≤ 1 := by decide
  have hoa : IsOnceAppearance B :=
    (isOnceAppearance_of_nonSinkSize_le_of_forall_essentialAt B hns (hev ▸ hf_ess)).1
  exact ⟨f, hf_ag, (hcol 1 f hf_ess).mpr ⟨B, hoa, hev⟩⟩

/-- `XOR₂` is not computable by any oaBP on `Fin 2`. -/
private theorem no_oaBP_xor2 (B : BranchingProgram (Fin 2) Bool) (hoa : IsOnceAppearance B) :
    B.eval ≠ fun x => xor (x 0) (x 1) := by
  intro hev
  have hess : ∀ i : Fin 2, EssentialAt B.eval i := by
    intro i
    fin_cases i
    · exact ⟨![false, false], ![true, false], fun j hj => by fin_cases j <;> simp_all,
        by rw [hev]; decide⟩
    · exact ⟨![false, false], ![false, true], fun j hj => by fin_cases j <;> simp_all,
        by rw [hev]; decide⟩
  cases hst : nodesStepLt B.nodes B.start with
  | sink b =>
    obtain ⟨x, y, _, hne⟩ := hess 0
    apply hne
    change B.nodes.eval x B.start = B.nodes.eval y B.start
    rw [eval_eq_nodesStepLt, eval_eq_nodesStepLt, hst]
  | branch i next =>
    let j : Fin 2 := ⟨1 - i.1, by omega⟩
    have hij : i ≠ j := fun h => by have := congrArg Fin.val h; dsimp [j] at this; omega
    let c0 := (next false).castLE (Nat.le_of_lt B.start.isLt)
    let c1 := (next true).castLE (Nat.le_of_lt B.start.isLt)
    have hess_at_branch : ∀ (a : Bool), ∃ u : Fin B.size,
        u.1 ≤ ((next a).castLE (Nat.le_of_lt B.start.isLt)).1 ∧ QueriesAt B.nodes u j := by
      intro a
      let x0 : BitString 2 := fun k => if k = i then a else false
      let x1 : BitString 2 := fun k => if k = i then a else true
      have hx_diff : ∀ k ≠ j, x0 k = x1 k := by
        intro k hk
        fin_cases k <;> fin_cases i <;> simp_all [x0, x1, j]
      have hx_ne : B.eval x0 ≠ B.eval x1 := by
        rw [hev]
        fin_cases i <;> cases a <;> decide
      have hev_eq : B.nodes.eval x0 ((next a).castLE (Nat.le_of_lt B.start.isLt)) ≠
          B.nodes.eval x1 ((next a).castLE (Nat.le_of_lt B.start.isLt)) := by
        change B.nodes.eval x0 B.start ≠ B.nodes.eval x1 B.start at hx_ne
        rw [eval_eq_nodesStepLt, eval_eq_nodesStepLt, hst] at hx_ne
        have hxi0 : x0 i = a := by simp [x0]
        have hxi1 : x1 i = a := by simp [x1]
        dsimp only at hx_ne
        rwa [hxi0, hxi1] at hx_ne
      by_contra hnone
      push Not at hnone
      have hev_same : ∀ (v : Fin B.size), v.1 ≤ ((next a).castLE (Nat.le_of_lt B.start.isLt)).1 →
          (∀ u : Fin B.size, u.1 ≤ v.1 → ¬QueriesAt B.nodes u j) →
          B.nodes.eval x0 v = B.nodes.eval x1 v := by
        intro v
        induction hv : v.1 using Nat.strong_induction_on generalizing v with
        | ind m ihm =>
          subst hv
          intro hle hno
          rw [eval_eq_nodesStepLt, eval_eq_nodesStepLt]
          cases hsv : nodesStepLt B.nodes v with
          | sink _ => rfl
          | branch kv knext =>
            have hne_j : kv ≠ j := fun heq => hno v le_rfl (heq ▸ ⟨knext, hsv⟩)
            dsimp only
            rw [hx_diff kv hne_j]
            refine ihm ((knext (x1 kv)).1) (knext (x1 kv)).isLt _ rfl ?_ ?_
            · exact (knext (x1 kv)).isLt.le.trans hle
            · intro u hu
              exact hno u (hu.trans (knext (x1 kv)).isLt.le)
      exact hev_eq (hev_same _ le_rfl hnone)
    obtain ⟨u0, hu0_le, hqu0⟩ := hess_at_branch false
    obtain ⟨u1, hu1_le, hqu1⟩ := hess_at_branch true
    have hu_eq : u0 = u1 := hoa u0 u1 j hqu0 hqu1
    have hc_is_query : ∀ (a : Bool), ∃ k nextc,
        nodesStepLt B.nodes ((next a).castLE (Nat.le_of_lt B.start.isLt)) = .branch k nextc := by
      intro a
      cases hsc : nodesStepLt B.nodes ((next a).castLE (Nat.le_of_lt B.start.isLt)) with
      | sink b =>
        exfalso
        let x0 : BitString 2 := fun k => if k = i then a else false
        let x1 : BitString 2 := fun k => if k = i then a else true
        have hx_ne : B.eval x0 ≠ B.eval x1 := by
          rw [hev]; fin_cases i <;> cases a <;> decide
        change B.nodes.eval x0 B.start ≠ B.nodes.eval x1 B.start at hx_ne
        rw [eval_eq_nodesStepLt, eval_eq_nodesStepLt, hst] at hx_ne
        dsimp only at hx_ne
        have hxi0 : x0 i = a := by simp [x0]
        have hxi1 : x1 i = a := by simp [x1]
        rw [hxi0, hxi1] at hx_ne
        rw [eval_eq_nodesStepLt, eval_eq_nodesStepLt, hsc] at hx_ne
        exact hx_ne rfl
      | branch k nextc => exact ⟨k, nextc, rfl⟩
    have hc_eq_u : ∀ a : Bool, (next a).castLE (Nat.le_of_lt B.start.isLt) = u0 := by
      intro a
      obtain ⟨k, nextc, hsc⟩ := hc_is_query a
      fin_cases k
      · by_cases hi0 : i = 0
        · exfalso
          have hst_i : B.start = (next a).castLE (Nat.le_of_lt B.start.isLt) :=
            hoa B.start _ i ⟨next, hst⟩ (hi0 ▸ ⟨nextc, hsc⟩)
          have hlt : ((next a).castLE (Nat.le_of_lt B.start.isLt)).1 < B.start.1 := (next a).isLt
          rw [← hst_i] at hlt
          exact Nat.lt_irrefl _ hlt
        · have hj0 : j = 0 := by fin_cases i <;> simp_all [j]
          exact hoa _ _ j (hj0 ▸ ⟨nextc, hsc⟩) hqu0
      · by_cases hi1 : i = 1
        · exfalso
          have hst_i : B.start = (next a).castLE (Nat.le_of_lt B.start.isLt) :=
            hoa B.start _ i ⟨next, hst⟩ (hi1 ▸ ⟨nextc, hsc⟩)
          have hlt : ((next a).castLE (Nat.le_of_lt B.start.isLt)).1 < B.start.1 := (next a).isLt
          rw [← hst_i] at hlt
          exact Nat.lt_irrefl _ hlt
        · have hj1 : j = 1 := by fin_cases i <;> simp_all [j]
          exact hoa _ _ j (hj1 ▸ ⟨nextc, hsc⟩) hqu0
    have hsame_out : B.eval (fun _ => false) = B.eval (fun k => if k = i then true else false) := by
      change B.nodes.eval _ B.start = B.nodes.eval _ B.start
      rw [eval_eq_nodesStepLt, eval_eq_nodesStepLt, hst]
      dsimp only
      have hite : (if i = i then true else false) = true := ite_eq_left rfl
      rw [hite, hc_eq_u false, hc_eq_u true]
      have hall : ∀ (v : Fin B.size), v.1 < B.start.1 →
          B.nodes.eval (fun _ => false) v =
          B.nodes.eval (fun k => if k = i then true else false) v := by
        intro v
        induction hv : v.1 using Nat.strong_induction_on generalizing v with
        | ind m ihm =>
          subst hv
          intro hvlt
          rw [eval_eq_nodesStepLt, eval_eq_nodesStepLt]
          cases hsv : nodesStepLt B.nodes v with
          | sink _ => rfl
          | branch kv knext =>
            have hkne : kv ≠ i := fun h => by
              have hbv := hoa B.start v i ⟨next, hst⟩ (h ▸ ⟨knext, hsv⟩)
              subst hbv
              exact Nat.lt_irrefl _ hvlt
            dsimp only
            simp only [hkne, ↓reduceIte]
            exact ihm _ (knext false).isLt _ rfl ((knext false).isLt.trans hvlt)
      exact hall u0 (by rw [← hc_eq_u false]; exact (next false).isLt)
    rw [hev] at hsame_out
    fin_cases i <;> simp at hsame_out

private theorem trivialNoBPInstance_agrees_eq {f : BooleanFunction 2}
    (hf_ag : trivialNoBPInstance.AgreesWith f) :
    f = fun x : BitString 2 => xor (x 0) (x 1) := by
  funext x
  have hx : trivialNoBPInstance.partialFunction x = some (xor (x 0) (x 1)) := by
    change trivialNoBPInstance.table (BitString.equivFin 2 x) = some (xor (x 0) (x 1))
    dsimp only [trivialNoBPInstance]
    generalize hk : BitString.equivFin 2 x = k
    have hx_eq : x = (BitString.equivFin 2).symm k := by
      rw [← hk, Equiv.symm_apply_apply]
    rw [hx_eq, bitString_equivFin_two_eval]
    fin_cases k <;> decide
  exact hf_ag (x : BitString trivialNoBPInstance.arity) (xor (x 0) (x 1)) hx

/-- `trivialNoBPInstance` does not belong to `PartialClassMCSP hasSize` for any class collapsing
to oaBPs. -/
theorem trivialNoBPInstance_notMem {hasSize : ∀ m, ℕ → BooleanFunction m → Prop}
    (hcol : CollapsesToOaBP hasSize) :
    trivialNoBPInstance ∉ PartialClassMCSP hasSize := by
  rintro ⟨f, hf_ag, hhas⟩
  have hf_eq := trivialNoBPInstance_agrees_eq (f := f) hf_ag
  have hhas2 : hasSize 2 2 (fun x : BitString 2 => xor (x 0) (x 1)) := by
    rw [← hf_eq]; exact hhas
  have hf_ess : ∀ i : Fin 2, EssentialAt (fun x => xor (x 0) (x 1)) i := by
    intro i
    fin_cases i
    · exact ⟨![false, false], ![true, false], fun j hj => by fin_cases j <;> simp_all, by decide⟩
    · exact ⟨![false, false], ![false, true], fun j hj => by fin_cases j <;> simp_all, by decide⟩
  obtain ⟨B, hoa, hev⟩ := (hcol 2 _ hf_ess).mp hhas2
  exact no_oaBP_xor2 B hoa hev

/-- Direct decision procedure for `BipartitePermutationIndependentSet` when `G.1 < 2`. -/
@[expose] def decideSmallBPIS' (G : BipartitePermutationGraph) : Bool :=
  if G.1 == 0 then true
  else !(G.2.any fun e => e.1.1 == 0 && e.1.2 == 0 && e.2.1 == 0 && e.2.2 == 0)

theorem decideSmallBPIS'_def (G : BipartitePermutationGraph) :
    decideSmallBPIS' G =
      if G.1 == 0 then true
      else !(G.2.any fun e => e.1.1 == 0 && e.1.2 == 0 && e.2.1 == 0 && e.2.2 == 0) :=
  rfl

theorem decideSmallBPIS'_eq_true_iff {G : BipartitePermutationGraph} (hG : G.1 < 2) :
    decideSmallBPIS' G = true ↔ G ∈ BipartitePermutationIndependentSet := by
  rcases G with ⟨n, E⟩
  dsimp at hG
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · simp only [decideSmallBPIS', beq_self_eq_true, ↓reduceIte, true_iff]
    exact ⟨1, 1, fun e _ hu₁ => absurd hu₁ (Nat.not_lt_zero _)⟩
  · simp only [decideSmallBPIS', show (1 == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte,
      Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, beq_iff_eq]
    refine ⟨fun h => ⟨1, 1, fun e he hu₁ hu₂ hv₁ hv₂ _ _ =>
      absurd ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩ (h e he)⟩, ?_⟩
    rintro ⟨π₁, π₂, hSat⟩ e he ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact hSat e he (by omega) (by omega) (by omega) (by omega)
      (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- Ilango's instance with branching-program non-sink node threshold `s = 6 * G.1`. -/
@[expose] def ilangoBPInstance (G : BipartitePermutationGraph) : PartialMCSP.Instance where
  arity := 6 * G.1
  table := (ilangoInstance G).table
  threshold := 6 * G.1

@[simp] theorem ilangoBPInstance_table (G : BipartitePermutationGraph) :
    (ilangoBPInstance G).table = (ilangoInstance G).table :=
  rfl

@[simp] theorem ilangoBPInstance_partialFunction (G : BipartitePermutationGraph) :
    (ilangoBPInstance G).partialFunction = ilangoGamma G :=
  ilangoInstance_partialFunction G

/-- Total reduction from `(2n × 2n)`-BPIS to partial BP minimization classes (`s = m`), matching
`PartialMCSP.ilangoReduction` with non-sink threshold `m` (`6 * G.1` for `2 ≤ G.1`). -/
@[expose] def ilangoBPReduction (G : BipartitePermutationGraph) : PartialMCSP.Instance :=
  if G.1 < 2 then
    if decideSmallBPIS' G then trivialYesBPInstance else trivialNoBPInstance
  else
    ilangoBPInstance G

theorem ilangoBPReduction_of_not_lt {G : BipartitePermutationGraph} (h : ¬ G.1 < 2) :
    ilangoBPReduction G = ilangoBPInstance G := by
  simp [ilangoBPReduction, h]

private theorem essentialAt_of_agrees_ilangoGamma {G : BipartitePermutationGraph} (hpos : 0 < G.1)
    {f : BitString (6 * G.1) → Bool} (hf : ∀ w b, ilangoGamma G w = some b → f w = b)
    (v : Fin (6 * G.1)) : EssentialAt f v := by
  let g : BitString (3 * (2 * G.1)) → Bool := fun u => f (u ∘ (ilangoCoordEquiv G.1).symm)
  have hg : ComputesGammaPrime (2 * G.1) g := by
    intro w b hb
    refine hf (w ∘ (ilangoCoordEquiv G.1).symm) b ?_
    have hw : w = packXYZ' (unpackX' w) (unpackY' w) (unpackZ' w) := (packXYZ'_unpack w).symm
    rw [hw, packXYZ'_comp_ilangoCoordEquiv_symm]
    have hx : unpackX (packXYZ (unpackX' w) (unpackY' w) (unpackZ' w)) = unpackX' w := by
      funext i; simp [unpackX, packXYZ, xVar, i.2]
    have hy : unpackY (packXYZ (unpackX' w) (unpackY' w) (unpackZ' w)) = unpackY' w := by
      funext i
      simp [unpackY, packXYZ, yVar, show ¬ (2 * G.1 + i.1 < 2 * G.1) by omega,
        show 2 * G.1 + i.1 < 4 * G.1 by omega]
    have hz : unpackZ (packXYZ (unpackX' w) (unpackY' w) (unpackZ' w)) = unpackZ' w := by
      funext i
      simp [unpackZ, packXYZ, zVar, show ¬ (4 * G.1 + i.1 < 2 * G.1) by omega,
        show ¬ (4 * G.1 + i.1 < 4 * G.1) by omega]
    unfold ilangoGamma
    rw [gammaPrime_def] at hb
    rw [hx, hy, hz]
    change (if unpackX' w = zeros2n then _ else _) = some b
    have hzeros : (zeros2n : BitString (2 * G.1)) = zerosVec := rfl
    have hones : (ones2n : BitString (2 * G.1)) = onesVec := rfl
    rw [hzeros, hones]
    by_cases h1 : unpackX' w = zerosVec
    · simpa [h1] using hb
    · by_cases h2 : unpackX' w = onesVec
      · simpa [h1, h2] using hb
      · by_cases h3 : unpackZ' w = onesVec
        · simpa [h1, h2, h3] using hb
        · by_cases h4 : unpackZ' w = zerosVec
          · simpa [h1, h2, h3, h4] using hb
          · simp [h1, h2, h3, h4] at hb
  obtain ⟨x, y, hdiff, hne⟩ :=
    gammaPrime_essentialAt (show 0 < 2 * G.1 by omega) hg ((ilangoCoordEquiv G.1).symm v)
  refine ⟨x ∘ (ilangoCoordEquiv G.1).symm, y ∘ (ilangoCoordEquiv G.1).symm,
    fun k hk => hdiff ((ilangoCoordEquiv G.1).symm k) fun heq =>
      hk ((ilangoCoordEquiv G.1).symm.injective heq), hne⟩

/-- Unconditional correctness of `ilangoBPReduction` for any class `hasSize` collapsing to oaBPs
at size `m`. -/
theorem mem_bpis_iff_ilangoBPReduction_mem
    {hasSize : ∀ m, ℕ → BooleanFunction m → Prop} (hcol : CollapsesToOaBP hasSize)
    (G : BipartitePermutationGraph) :
    G ∈ BipartitePermutationIndependentSet ↔
      ilangoBPReduction G ∈ PartialClassMCSP hasSize := by
  unfold ilangoBPReduction
  split_ifs with hG hsmall
  · simp [(decideSmallBPIS'_eq_true_iff hG).mp hsmall, trivialYesBPInstance_mem hcol]
  · simp [mt (decideSmallBPIS'_eq_true_iff hG).mpr hsmall, trivialNoBPInstance_notMem hcol]
  · have hG2 : 2 ≤ G.1 := by omega
    rw [theorem11_bpis_iff_oaBP hG2]
    constructor
    · rintro ⟨B, hoa, hB⟩
      refine ⟨B.eval, fun w b hw => hB w b ?_, ?_⟩
      · rwa [ilangoBPInstance_partialFunction] at hw
      · refine (hcol (6 * G.1) B.eval ?_).mpr ⟨B, hoa, rfl⟩
        exact fun v => essentialAt_of_agrees_ilangoGamma (by omega) hB v
    · rintro ⟨f, hAg, hf⟩
      have hAg_g : ∀ w b, ilangoGamma G w = some b → f w = b := by
        intro w b hwb
        exact hAg w b (by rwa [ilangoBPInstance_partialFunction])
      have hess : ∀ v : Fin (6 * G.1), EssentialAt f v :=
        fun v => essentialAt_of_agrees_ilangoGamma (by omega) hAg_g v
      obtain ⟨B, hoa, rfl⟩ := (hcol (6 * G.1) f hess).mp hf
      exact ⟨B, hoa, hAg_g⟩

/-! ### `2^{O(n)}`-Time Computability of `ilangoBPReduction` -/

private def ilangoBPEntry (G : BipartitePermutationGraph) (m : ℕ) : Option Bool :=
  let n := G.1
  let idx := List.range (2 * n)
  if idx.all fun i => !m.testBit i then
    some (idx.any fun i => m.testBit (2 * n + i) && m.testBit (4 * n + i))
  else if idx.all fun i => m.testBit i then
    some (idx.any fun i => m.testBit (4 * n + i))
  else if idx.all fun i => m.testBit (4 * n + i) then
    some (idx.any fun i => m.testBit i || m.testBit (2 * n + i))
  else if idx.all fun i => !m.testBit (4 * n + i) then
    some false
  else if (idx.all fun i => m.testBit (4 * n + i) == decide (i < n)) &&
      (idx.all fun i => !m.testBit (2 * n + i)) then
    some (idx.any fun i => decide (i < n) && m.testBit i)
  else if (idx.all fun i => m.testBit (4 * n + i) == decide (n ≤ i)) &&
      (idx.all fun i => !m.testBit (2 * n + i)) then
    some (idx.any fun i => decide (n ≤ i) && m.testBit i)
  else if G.2.any fun e =>
      decide (e.1.1 < n) && decide (e.1.2 < n) && decide (e.2.1 < n) && decide (e.2.2 < n) &&
      (idx.all fun i => m.testBit i == !(i == e.1.2 || i == n + e.2.2)) &&
      (idx.all fun i => !m.testBit (2 * n + i)) &&
      (idx.all fun i => m.testBit (4 * n + i) == (i == e.1.1 || i == n + e.2.1)) then
    some true
  else
    none

private theorem range_all_eq_decide {m : ℕ} (f : ℕ → Bool) (b g : Fin m → Bool)
    (hf : ∀ i : Fin m, f i.1 = (b i == g i)) :
    (List.range m).all f = decide (b = g) := by
  rw [← Bool.decide_coe ((List.range m).all f), decide_eq_decide, List.all_eq_true]
  simp only [List.mem_range, funext_iff, Fin.forall_iff]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [hf ⟨i, hi⟩, beq_iff_eq]

private theorem range_any_eq_decide {m : ℕ} (f : ℕ → Bool) (p : Fin m → Prop) [DecidablePred p]
    (hf : ∀ i : Fin m, f i.1 = decide (p i)) :
    (List.range m).any f = decide (∃ i : Fin m, p i) := by
  rw [← Bool.decide_coe ((List.range m).any f), decide_eq_decide, List.any_eq_true]
  simp only [List.mem_range]
  exact ⟨fun ⟨i, hi, hfi⟩ => ⟨⟨i, hi⟩, by rwa [hf ⟨i, hi⟩, decide_eq_true_iff] at hfi⟩,
    fun ⟨⟨i, hi⟩, hpi⟩ => ⟨i, hi, by rw [hf ⟨i, hi⟩, decide_eq_true_iff]; exact hpi⟩⟩

private theorem ilangoBPEntry_eq_table (G : BipartitePermutationGraph) (k : Fin (2 ^ (6 * G.1))) :
    ilangoBPEntry G k.1 = (ilangoBPInstance G).table k := by
  set w := (BitString.equivFin (6 * G.1)).symm k
  set x := unpackX w; set y := unpackY w; set z := unpackZ w
  have hx (i : Fin (2 * G.1)) : k.1.testBit i.1 = x i := by simp [x, w, unpackX, xVar]
  have hy (i : Fin (2 * G.1)) : k.1.testBit (2 * G.1 + i.1) = y i := by simp [y, w, unpackY, yVar]
  have hz (i : Fin (2 * G.1)) : k.1.testBit (4 * G.1 + i.1) = z i := by simp [z, w, unpackZ, zVar]
  have hy0 : ((List.range (2 * G.1)).all fun i => !k.1.testBit (2 * G.1 + i)) =
      decide (y = zeros2n) :=
    range_all_eq_decide _ y zeros2n fun i => by simp [hy i, zeros2n]
  have hed :
      (G.2.any fun e =>
        decide (e.1.1 < G.1) && decide (e.1.2 < G.1) && decide (e.2.1 < G.1) &&
        decide (e.2.2 < G.1) &&
        ((List.range (2 * G.1)).all fun i =>
          k.1.testBit i == !(i == e.1.2 || i == G.1 + e.2.2)) &&
        ((List.range (2 * G.1)).all fun i => !k.1.testBit (2 * G.1 + i)) &&
        ((List.range (2 * G.1)).all fun i =>
          k.1.testBit (4 * G.1 + i) == (i == e.1.1 || i == G.1 + e.2.1))) =
      decide (∃ j j' k₀ k₀' : Fin G.1,
        ((j.1, k₀.1), (j'.1, k₀'.1)) ∈ G.2 ∧
        x = antiUnitPair k₀ k₀' ∧ y = zeros2n ∧ z = unitPair j j') := by
    have hxEq (k₀ k₀' : Fin G.1) :
        ((List.range (2 * G.1)).all fun i =>
          k.1.testBit i == !(i == k₀.1 || i == G.1 + k₀'.1)) =
        decide (x = antiUnitPair k₀ k₀') :=
      range_all_eq_decide _ x (antiUnitPair k₀ k₀') fun i => by
        simp [hx i, antiUnitPair, Bool.decide_or, beq_eq_decide]
    have hzEq (j j' : Fin G.1) :
        ((List.range (2 * G.1)).all fun i =>
          k.1.testBit (4 * G.1 + i) == (i == j.1 || i == G.1 + j'.1)) =
        decide (z = unitPair j j') :=
      range_all_eq_decide _ z (unitPair j j') fun i => by
        simp [hz i, unitPair, Bool.decide_or, beq_eq_decide]
    rw [← Bool.decide_coe (G.2.any _), decide_eq_decide, List.any_eq_true]
    constructor
    · rintro ⟨e, he, h⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hj, hk₀⟩, hj'⟩, hk₀'⟩, hx_eq⟩, hy_eq⟩, hz_eq⟩ := h
      exact ⟨⟨e.1.1, hj⟩, ⟨e.2.1, hj'⟩, ⟨e.1.2, hk₀⟩, ⟨e.2.2, hk₀'⟩, he,
        of_decide_eq_true ((hxEq ⟨e.1.2, hk₀⟩ ⟨e.2.2, hk₀'⟩).symm.trans hx_eq),
        of_decide_eq_true (hy0.symm.trans hy_eq),
        of_decide_eq_true ((hzEq ⟨e.1.1, hj⟩ ⟨e.2.1, hj'⟩).symm.trans hz_eq)⟩
    · rintro ⟨j, j', k₀, k₀', he, hx_eq, hy_eq, hz_eq⟩
      refine ⟨((j.1, k₀.1), (j'.1, k₀'.1)), he, ?_⟩
      simp only [Bool.and_eq_true, j.2, k₀.2, j'.2, k₀'.2, true_and,
        hxEq k₀ k₀', hy0, hzEq j j', hx_eq, hy_eq, hz_eq, decide_true]
  dsimp [ilangoBPEntry, ilangoBPInstance, ilangoInstance, ilangoGamma]
  change (if ((List.range (2 * G.1)).all fun i => !k.1.testBit i) = true then _ else _) =
    if x = zeros2n then _ else _
  rw [hed,
    range_all_eq_decide (fun i => !k.1.testBit i) x zeros2n (fun i => by simp [hx i, zeros2n]),
    range_all_eq_decide (fun i => k.1.testBit i) x ones2n (fun i => by simp [hx i, ones2n]),
    range_all_eq_decide (fun i => k.1.testBit (4 * G.1 + i)) z ones2n
      (fun i => by simp [hz i, ones2n]),
    range_all_eq_decide (fun i => !k.1.testBit (4 * G.1 + i)) z zeros2n
      (fun i => by simp [hz i, zeros2n]),
    range_all_eq_decide (fun i => k.1.testBit (4 * G.1 + i) == decide (i < G.1)) z leftHalfOnes
      (fun i => by simp [hz i, leftHalfOnes]),
    range_all_eq_decide (fun i => k.1.testBit (4 * G.1 + i) == decide (G.1 ≤ i)) z rightHalfOnes
      (fun i => by simp [hz i, rightHalfOnes]),
    range_all_eq_decide (fun i => !k.1.testBit (2 * G.1 + i)) y zeros2n
      (fun i => by simp [hy i, zeros2n]),
    range_any_eq_decide (fun i => k.1.testBit (2 * G.1 + i) && k.1.testBit (4 * G.1 + i))
      (fun i => y i = true ∧ z i = true) (fun i => by simp [hy i, hz i, Bool.decide_and]),
    range_any_eq_decide (fun i => k.1.testBit (4 * G.1 + i))
      (fun i => z i = true) (fun i => by simp [hz i]),
    range_any_eq_decide (fun i => k.1.testBit i || k.1.testBit (2 * G.1 + i))
      (fun i => x i = true ∨ y i = true) (fun i => by simp [hx i, hy i, Bool.decide_or]),
    range_any_eq_decide (fun i => decide (i < G.1) && k.1.testBit i)
      (fun i => i.1 < G.1 ∧ x i = true) (fun i => by simp [hx i, Bool.decide_and]),
    range_any_eq_decide (fun i => decide (G.1 ≤ i) && k.1.testBit i)
      (fun i => G.1 ≤ i.1 ∧ x i = true) (fun i => by simp [hx i, Bool.decide_and])]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rfl

private theorem ofFn_ilangoBPInstance_table (G : BipartitePermutationGraph) :
    List.ofFn (ilangoBPInstance G).table =
      (List.range (2 ^ (6 * G.1))).map (ilangoBPEntry G) := by
  apply List.ext_getElem
  · simp [ilangoBPInstance, ilangoInstance]
  · intro i hi₁ hi₂
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    exact (ilangoBPEntry_eq_table G ⟨i, by simpa [ilangoBPInstance, ilangoInstance] using hi₁⟩).symm

private def ilangoBPRawFromFuel (p : BipartitePermutationGraph × ℕ) : List (Option Bool) × ℕ :=
  if decide (p.1.1 < 2) then
    if decideSmallBPIS' p.1 then
      ([some false, some true], 1)
    else
      ([some false, some true, some true, some false], 2)
  else
    ((List.range p.2).map (ilangoBPEntry p.1), 6 * p.1.1)

private theorem ilangoBPRawFromFuel_eq (G : BipartitePermutationGraph) :
    ilangoBPRawFromFuel (G, 2 ^ (6 * G.1)) =
      (List.ofFn (ilangoBPReduction G).table, (ilangoBPReduction G).threshold) := by
  change ilangoBPRawFromFuel (G, 2 ^ (6 * G.1)) =
    (fun I : PartialMCSP.Instance => (List.ofFn I.table, I.threshold)) (ilangoBPReduction G)
  by_cases hG : G.1 < 2
  · rw [show ilangoBPReduction G =
      if decideSmallBPIS' G then trivialYesBPInstance else trivialNoBPInstance from
      by unfold ilangoBPReduction; exact ite_eq_left hG]
    cases hsmall : decideSmallBPIS' G <;>
      simp [ilangoBPRawFromFuel, hG, hsmall, trivialYesBPInstance, trivialNoBPInstance]
  · rw [show ilangoBPReduction G = ilangoBPInstance G from
      by unfold ilangoBPReduction; exact ite_eq_right hG]
    simp [ilangoBPRawFromFuel, hG, ← ofFn_ilangoBPInstance_table, ilangoBPInstance]

attribute [local fun_prop] ComputableInPolyTime.unary_range'

open ComputableInPolyTime in
@[local fun_prop] private theorem computableInPolyTime_decideSmallBPIS' :
    ComputableInPolyTime decideSmallBPIS' encBipartitePermutationGraph encBool := by
  unfold decideSmallBPIS' BipartitePermutationGraph encBipartitePermutationGraph
  refine ite' (encC := encBool) (by fun_prop) (by fun_prop) (by fun_prop)

open ComputableInPolyTime in
@[local fun_prop] private theorem computableInPolyTime_ilangoBPEntry :
    ComputableInPolyTime (fun p : BipartitePermutationGraph × ℕ => ilangoBPEntry p.1 p.2)
      (encPair encBipartitePermutationGraph encUnary) (encOption encBool) := by
  unfold ilangoBPEntry BipartitePermutationGraph encBipartitePermutationGraph
  simp only [List.all_eq_not_any_not]
  repeat' refine ite' (encC := encBool) (by fun_prop) (by fun_prop) ?_
  fun_prop

open ComputableInPolyTime in
private theorem computableInPolyTime_ilangoBPRawFromFuel :
    ComputableInPolyTime ilangoBPRawFromFuel
      (encPair encBipartitePermutationGraph encUnary)
      (encPair (encList (encOption encBool)) encUnary) := by
  have h1 := computableInPolyTime_decideSmallBPIS'
  have h2 := computableInPolyTime_ilangoBPEntry
  unfold ilangoBPRawFromFuel BipartitePermutationGraph encBipartitePermutationGraph at *
  refine ite' (by fun_prop)
    (ite' (by fun_prop) (by fun_prop) (by fun_prop)) ?_
  fun_prop

private theorem computableInO_twoPow :
    ComputableInO (fun m : ℕ => 2 ^ m) encUnary encUnary
      (fun m => 2 ^ (2 * m)) (fun m => 2 ^ (2 * m)) := by
  refine ComputableInO.unary_two_pow.mono 2 (fun m => ?_) fun m => ?_
  · have hm : m < 2 ^ m := Nat.lt_two_pow_self
    rw [show 2 ^ (2 * m) = 2 ^ m * 2 ^ m by rw [← pow_add, two_mul]]
    generalize 2 ^ m = X at hm ⊢; nlinarith
  · exact (Nat.pow_le_pow_right two_pos (by omega : m ≤ 2 * m)).trans (by omega)

private theorem computableInPolyTime_sixMulFst :
    ComputableInPolyTime (fun G : BipartitePermutationGraph => 6 * G.1)
      encBipartitePermutationGraph encUnary := by
  unfold BipartitePermutationGraph encBipartitePermutationGraph
  fun_prop

private theorem ilangoBPReduction_time_bound (d₁ d₂ : ℕ) (G : BipartitePermutationGraph) :
    (encBipartitePermutationGraph G).length +
      (((encBipartitePermutationGraph G).length + 1) ^ d₁ + 2 ^ (2 * (6 * G.1))) +
      ((encPair encBipartitePermutationGraph encUnary (G, 2 ^ (6 * G.1))).length + 1) ^ d₂ ≤
      (3 ^ d₂ + 3) *
        (2 ^ ((12 + 6 * d₂) * G.1) *
          ((encBipartitePermutationGraph G).length + 1) ^ (d₁ + d₂ + 1) + 1) := by
  set C : ℕ := 12 + 6 * d₂
  set D : ℕ := d₁ + d₂ + 1
  set L := (encBipartitePermutationGraph G).length
  set M := 2 ^ (6 * G.1)
  have hM1 : 1 ≤ M := Nat.one_le_two_pow
  have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
  have hX1 : 1 ≤ 2 ^ (C * G.1) := Nat.one_le_two_pow
  have hpair : (encPair encBipartitePermutationGraph encUnary (G, M)).length + 1 ≤
      3 * M * (L + 1) := by
    simp only [length_encPair, encUnary_apply, List.length_replicate, L]; nlinarith
  have hpow_pair : ((encPair encBipartitePermutationGraph encUnary (G, M)).length + 1) ^ d₂ ≤
      3 ^ d₂ * (2 ^ (C * G.1) * (L + 1) ^ D) := by
    have hMd₂ : M ^ d₂ ≤ 2 ^ (C * G.1) := by
      simpa only [M, ← pow_mul] using Nat.pow_le_pow_right two_pos (by simp only [C]; nlinarith)
    calc ((encPair encBipartitePermutationGraph encUnary (G, M)).length + 1) ^ d₂
        ≤ (3 * M * (L + 1)) ^ d₂ := Nat.pow_le_pow_left hpair d₂
      _ = 3 ^ d₂ * (M ^ d₂ * (L + 1) ^ d₂) := by simp only [mul_pow, mul_assoc]
      _ ≤ 3 ^ d₂ * (2 ^ (C * G.1) * (L + 1) ^ D) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hMd₂ (Nat.pow_le_pow_right hL1 (by omega)))
  have ht1 : L ≤ 2 ^ (C * G.1) * (L + 1) ^ D :=
    ((Nat.le_succ L).trans (Nat.le_self_pow (by omega : D ≠ 0) (L + 1))).trans
      (Nat.le_mul_of_pos_left _ hX1)
  have ht2 : (L + 1) ^ d₁ ≤ 2 ^ (C * G.1) * (L + 1) ^ D :=
    (Nat.pow_le_pow_right hL1 (by omega)).trans (Nat.le_mul_of_pos_left _ hX1)
  have ht3 : 2 ^ (2 * (6 * G.1)) ≤ 2 ^ (C * G.1) * (L + 1) ^ D :=
    (Nat.pow_le_pow_right two_pos (by simp only [C]; nlinarith)).trans
      (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hL1))
  generalize 2 ^ (C * G.1) * (L + 1) ^ D = W at ht1 ht2 ht3 hpow_pair ⊢
  generalize 3 ^ d₂ = K₃ at hpow_pair ⊢
  nlinarith

/-- Unconditional `2^{O(n)}`-time computability of `ilangoBPReduction` under unary threshold
encoding (`PartialMCSP.enc`). -/
theorem exists_computableInO_ilangoBPReduction :
    ∃ C D : ℕ, ComputableInO ilangoBPReduction
      encBipartitePermutationGraph PartialMCSP.enc
      (fun G => 2 ^ (C * G.1) * ((encBipartitePermutationGraph G).length + 1) ^ D)
      (fun G => 2 ^ (C * G.1) * ((encBipartitePermutationGraph G).length + 1) ^ D) := by
  obtain ⟨d₁, _, hd₁⟩ := computableInPolyTime_sixMulFst.exists_degree
  obtain ⟨d₂, _, hd₂⟩ := computableInPolyTime_ilangoBPRawFromFuel.exists_degree
  have hId : ComputableInO (fun G : BipartitePermutationGraph => G)
      encBipartitePermutationGraph encBipartitePermutationGraph
      (fun G => (encBipartitePermutationGraph G).length)
      (fun G => (encBipartitePermutationGraph G).length) :=
    ComputableInO.of_eq (encIn := encBipartitePermutationGraph)
      (encMid := encBipartitePermutationGraph) fun _ => rfl
  have hFuel : ComputableInO (fun G : BipartitePermutationGraph => 2 ^ (6 * G.1))
      encBipartitePermutationGraph encUnary
      (fun G => ((encBipartitePermutationGraph G).length + 1) ^ d₁ + 2 ^ (2 * (6 * G.1)))
      (fun G => ((encBipartitePermutationGraph G).length + 1) ^ d₁ + 2 ^ (2 * (6 * G.1))) :=
    computableInO_twoPow.comp hd₁.inO
  have hComp := hd₂.inO.comp (hId.prod hFuel)
  refine ⟨12 + 6 * d₂, d₁ + d₂ + 1, (hComp.mono (3 ^ d₂ + 3)
    (ilangoBPReduction_time_bound d₁ d₂)
    (ilangoBPReduction_time_bound d₁ d₂)).of_enc_eq fun G => ?_⟩
  rw [PartialMCSP.enc_apply, ← ilangoBPRawFromFuel_eq]
  rfl

private theorem arity_mul_log_ilangoBPReduction_le (G : BipartitePermutationGraph) :
    (ilangoBPReduction G).arity * Nat.log 2 (ilangoBPReduction G).arity ≤
      24 * (G.1 * Nat.log 2 G.1) + 2 := by
  unfold ilangoBPReduction
  split_ifs with hG _
  · simp [trivialYesBPInstance]
  · have : (trivialNoBPInstance).arity * Nat.log 2 (trivialNoBPInstance).arity = 2 := by decide
    rw [this]; omega
  · simp only [ilangoBPInstance]
    have hlog1 : 1 ≤ Nat.log 2 G.1 := Nat.log_pos Nat.one_lt_two (by omega)
    have hlog_le : Nat.log 2 (6 * G.1) ≤ 4 * Nat.log 2 G.1 := by
      have := Nat.log_mono_right (b := 2) (show 6 * G.1 ≤ G.1 * 2 * 2 * 2 by omega)
      rw [Nat.log_mul_base Nat.one_lt_two (by omega), Nat.log_mul_base Nat.one_lt_two (by omega),
        Nat.log_mul_base Nat.one_lt_two (by omega)] at this
      omega
    exact (Nat.mul_le_mul_left _ hlog_le).trans (by ring_nf; omega)

/-- Subexponential-time transfer along `ilangoBPReduction`. -/
theorem decidableInSubexpTime_bpis_of_ilangoBPReduction
    {B : Set PartialMCSP.Instance}
    (hiff : ∀ G, G ∈ BipartitePermutationIndependentSet ↔ ilangoBPReduction G ∈ B)
    (hsub : DecidableInSubexpTime B PartialMCSP.enc fun I => I.arity * Nat.log 2 I.arity) :
    DecidableInSubexpTime BipartitePermutationIndependentSet encBipartitePermutationGraph
      fun G => G.1 * Nat.log 2 G.1 :=
  hsub.of_expReduction exists_computableInO_ilangoBPReduction hiff
    (c := 24) fun G => (arity_mul_log_ilangoBPReduction_le G).trans (by omega)

private theorem decidableInSubexpTime_of_encBinary
    {B : Set PartialMCSP.Instance} {μ : PartialMCSP.Instance → ℕ}
    (h : DecidableInSubexpTime B PartialMCSP.encBinary μ) :
    DecidableInSubexpTime B PartialMCSP.enc μ :=
  h.of_reduction computableInPolyTime_id_enc_encBinary (fun _ => Iff.rfl) (c := 1) fun _ => by simp

/-! ### Theorems 1, 8, 9 and Corollaries 3, 26 -/

/-- **Theorem 8**: Under `ETH`, `(2n × 2n)`-BPIS cannot be solved in deterministic time
`2^{o(n log n)}`. -/
theorem theorem8_bpis_eth (h : ETH) :
    ¬DecidableInSubexpTime BipartitePermutationIndependentSet encBipartitePermutationGraph
      fun G => G.1 * Nat.log 2 G.1 :=
  h.not_decidableInSubexpTime_BipartitePermutationIndependentSet

/-- **Corollary 26**: If `hasSize` collapses to oaBP on `m`-variable all-essential functions at
size `m`, then under `ETH`, `PartialClassMCSP hasSize` cannot be decided in time
`2^{o(m log m)} = N^{o(log log N)}`. -/
theorem corollary26_collapsesToOaBP_eth (h : ETH)
    {hasSize : ∀ m, ℕ → BooleanFunction m → Prop} (hcol : CollapsesToOaBP hasSize) :
    ¬DecidableInSubexpTime (PartialClassMCSP hasSize) PartialMCSP.enc
      fun I => I.arity * Nat.log 2 I.arity :=
  fun hsub => (theorem8_bpis_eth h)
    (decidableInSubexpTime_bpis_of_ilangoBPReduction (mem_bpis_iff_ilangoBPReduction_mem hcol) hsub)

theorem corollary26_collapsesToOaBP_eth_encBinary (h : ETH)
    {hasSize : ∀ m, ℕ → BooleanFunction m → Prop} (hcol : CollapsesToOaBP hasSize) :
    ¬DecidableInSubexpTime (PartialClassMCSP hasSize) PartialMCSP.encBinary
      fun I => I.arity * Nat.log 2 I.arity :=
  fun hsub => corollary26_collapsesToOaBP_eth h hcol (decidableInSubexpTime_of_encBinary hsub)

theorem corollary26_collapsesToOaBP_eth_tableSize (h : ETH)
    {hasSize : ∀ m, ℕ → BooleanFunction m → Prop} (hcol : CollapsesToOaBP hasSize) :
    ¬DecidableInSubexpTime (PartialClassMCSP hasSize) PartialMCSP.enc
      fun I => Nat.log 2 I.tableSize * Nat.log 2 (Nat.log 2 I.tableSize) := by
  simpa only [PartialMCSP.Instance.log_tableSize] using corollary26_collapsesToOaBP_eth h hcol

theorem corollary26_collapsesToOaBP_eth_tableSize_encBinary (h : ETH)
    {hasSize : ∀ m, ℕ → BooleanFunction m → Prop} (hcol : CollapsesToOaBP hasSize) :
    ¬DecidableInSubexpTime (PartialClassMCSP hasSize) PartialMCSP.encBinary
      fun I => Nat.log 2 I.tableSize * Nat.log 2 (Nat.log 2 I.tableSize) :=
  fun hsub =>
    corollary26_collapsesToOaBP_eth_tableSize h hcol (decidableInSubexpTime_of_encBinary hsub)

/-- **Theorem 1 / Theorem 9**: Under `ETH`, `MBPSP*` (`PartialMBPSP`) requires time
`N^{\Omega(\log \log N)} = 2^{\Omega(m \log m)}` (unary threshold encoding). -/
theorem theorem1_partialMBPSP_eth (h : ETH) :
    ¬DecidableInSubexpTime PartialMBPSP PartialMCSP.enc
      fun I => I.arity * Nat.log 2 I.arity :=
  corollary26_collapsesToOaBP_eth h collapsesToOaBP_bp

/-- **Theorem 9 / Theorem 1 (binary threshold encoding)**. -/
theorem theorem9_partialMBPSP_eth_encBinary (h : ETH) :
    ¬DecidableInSubexpTime PartialMBPSP PartialMCSP.encBinary
      fun I => I.arity * Nat.log 2 I.arity :=
  corollary26_collapsesToOaBP_eth_encBinary h collapsesToOaBP_bp

/-- **Theorem 1 (truth-table size `N = 2^m`)**. -/
theorem theorem1_partialMBPSP_eth_tableSize (h : ETH) :
    ¬DecidableInSubexpTime PartialMBPSP PartialMCSP.enc
      fun I => Nat.log 2 I.tableSize * Nat.log 2 (Nat.log 2 I.tableSize) :=
  corollary26_collapsesToOaBP_eth_tableSize h collapsesToOaBP_bp

/-- **Corollary 3 (`OBDD-MCSP*`)**: Under `ETH`, `PartialOBDDMCSP` requires time
`N^{\Omega(\log \log N)}`. -/
theorem corollary3_obdd_eth (h : ETH) :
    ¬DecidableInSubexpTime PartialOBDDMCSP PartialMCSP.enc
      fun I => Nat.log 2 I.tableSize * Nat.log 2 (Nat.log 2 I.tableSize) :=
  corollary26_collapsesToOaBP_eth_tableSize h collapsesToOaBP_obdd

/-- **Corollary 3 (`(k-BP)-MCSP*`, `k ≥ 1`)**: Under `ETH`, `PartialReadKMCSP k` requires time
`N^{\Omega(\log \log N)}`. -/
theorem corollary3_readK_eth (h : ETH) {k : ℕ} (hk : 1 ≤ k) :
    ¬DecidableInSubexpTime (PartialReadKMCSP k) PartialMCSP.enc
      fun I => Nat.log 2 I.tableSize * Nat.log 2 (Nat.log 2 I.tableSize) :=
  corollary26_collapsesToOaBP_eth_tableSize h (collapsesToOaBP_readK hk)

end

end Papers.lipics_itcs_2025_54
