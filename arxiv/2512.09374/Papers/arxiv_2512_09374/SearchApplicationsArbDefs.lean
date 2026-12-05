module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.SearchApplicationsCommon
public import Papers.arxiv_2512_09374.SearchToDecisionCLP
public import CslibFrontier.Foundations.Combinatorics.Digraph.MatrixTree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Simps.Basic

/-!
# Minimum-Weight Arborescence Instances, Encodings, and Matrix-Tree Polynomial Bridge

Formalizes the weighted digraph instances, strictly-length-monotone fixed-width binary encoding,
`InputWeightSpec`, fixed-cardinality witness relation `ArbRel`, Tutte directed matrix-tree
polynomial determinant identity, and Chebyshev small-prime zero-testing criterion supporting
Corollary `cor:srchalgos` (Part 3) in `SearchApplicationsArb`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity Polynomial Matrix

/-! ### 1. Monotone Parameter Functions and Weighted Digraph Instances -/

section ArbParams

/-- Bit width of input arc weights for a `V`-vertex digraph with polynomial bound parameter `cW`. -/
@[expose] def arbInBits (cW V : ℕ) : ℕ := cW * (Nat.log2 (V + 1) + 1)

theorem arbInBits_eq (cW V : ℕ) : arbInBits cW V = cW * (Nat.log2 (V + 1) + 1) := rfl

theorem arbInBits_mono (cW : ℕ) : Monotone (arbInBits cW) := fun _ _ h =>
  Nat.mul_le_mul_left cW (Nat.add_le_add_right (ComputableInSpace.nat_log2_mono (by omega)) 1)

/-- Encoded bitstring length of a `V`-vertex weighted digraph instance. -/
@[expose] def arbInstLen (cW V : ℕ) : ℕ := V + V * V + V * V * arbInBits cW V

theorem arbInstLen_eq (cW V : ℕ) :
    arbInstLen cW V = V + V * V + V * V * arbInBits cW V := rfl

theorem arbInstLen_zero (cW : ℕ) : arbInstLen cW 0 = 0 := by simp [arbInstLen]

theorem arbInstLen_strictMono (cW : ℕ) : StrictMono (arbInstLen cW) := by
  intro a b hab
  unfold arbInstLen
  have h1 : a * a ≤ b * b := Nat.mul_le_mul hab.le hab.le
  have h2 : a * a * arbInBits cW a ≤ b * b * arbInBits cW b :=
    Nat.mul_le_mul h1 (arbInBits_mono cW hab.le)
  omega

/-- Encoded bitstring length of a `WeightedQuery` on a `V`-vertex digraph (`V ≥ 1`). -/
@[expose] def arbQueryLen (cW V : ℕ) : ℕ :=
  let bW := srchBFn (V * V) (arbInBits cW V)
  arbInstLen cW V + (V * V) * bW + bW

theorem arbQueryLen_eq (cW V : ℕ) :
    arbQueryLen cW V =
      let bW := srchBFn (V * V) (arbInBits cW V)
      arbInstLen cW V + (V * V) * bW + bW := rfl

/-- Zero-anchored strictly monotone length function matching `arbQueryLen cW V` for all `V ≥ 1`. -/
@[expose] def arbQLen0 (cW V : ℕ) : ℕ := if V = 0 then 0 else arbQueryLen cW V

theorem arbQLen0_zero (cW : ℕ) : arbQLen0 cW 0 = 0 := rfl

theorem arbQLen0_of_pos (cW : ℕ) {V : ℕ} (hV : 0 < V) : arbQLen0 cW V = arbQueryLen cW V := by
  simp [arbQLen0, Nat.ne_of_gt hV]

theorem arbQLen0_strictMono (cW : ℕ) : StrictMono (arbQLen0 cW) := by
  intro a b hab
  have hb0 : b ≠ 0 := by omega
  by_cases ha0 : a = 0
  · subst ha0
    simp only [arbQLen0, ↓reduceIte, hb0, arbQueryLen, arbInstLen]
    have h1 : 1 ≤ b := by omega
    omega
  · simp only [arbQLen0, ha0, hb0, ↓reduceIte, arbQueryLen]
    have h1 := arbInstLen_strictMono cW hab
    have h2 : a * a ≤ b * b := Nat.mul_le_mul hab.le hab.le
    have h3 : srchBFn (a * a) (arbInBits cW a) ≤ srchBFn (b * b) (arbInBits cW b) :=
      srchBFn_mono (fun _ _ h => Nat.mul_le_mul h h) (arbInBits_mono cW) hab.le
    have h4 := Nat.mul_le_mul h2 h3
    omega

/-- Vertex count recovered from encoded instance length `n`. -/
@[expose] def arbVFn (cW n : ℕ) : ℕ := strictMonoFloor (arbInstLen cW) n

/-- Arc-mask length `V^2` recovered from encoded instance length `n`. -/
@[expose] def arbMFn (cW n : ℕ) : ℕ := arbVFn cW n * arbVFn cW n

/-- Input arc-weight bit width recovered from encoded instance length `n`. -/
@[expose] def arbBInFn (cW n : ℕ) : ℕ := arbInBits cW (arbVFn cW n)

/-- Fixed arborescence cardinality `V - 1` recovered from encoded instance length `n`. -/
@[expose] def arbKFn (cW n : ℕ) : ℕ := arbVFn cW n - 1

/-- Query weight bit width `srchBFn (V^2) bIn` as a function of encoded instance length `n`. -/
@[expose] def arbBFn (cW n : ℕ) : ℕ := srchBFn (arbMFn cW n) (arbBInFn cW n)

theorem arbMFn_eq (cW n : ℕ) : arbMFn cW n = arbVFn cW n * arbVFn cW n := rfl
theorem arbBInFn_eq (cW n : ℕ) : arbBInFn cW n = arbInBits cW (arbVFn cW n) := rfl
theorem arbKFn_eq (cW n : ℕ) : arbKFn cW n = arbVFn cW n - 1 := rfl
theorem arbBFn_eq (cW n : ℕ) : arbBFn cW n = srchBFn (arbMFn cW n) (arbBInFn cW n) := rfl

theorem arbVFn_le (cW n : ℕ) : arbVFn cW n ≤ n :=
  strictMonoFloor_le (arbInstLen_strictMono cW) (arbInstLen_zero cW) n

theorem arbVFn_mono (cW : ℕ) : Monotone (arbVFn cW) :=
  strictMonoFloor_mono (arbInstLen_strictMono cW) (arbInstLen_zero cW)

theorem arbMFn_mono (cW : ℕ) : Monotone (arbMFn cW) := fun _ _ h =>
  Nat.mul_le_mul (arbVFn_mono cW h) (arbVFn_mono cW h)

theorem arbBInFn_mono (cW : ℕ) : Monotone (arbBInFn cW) := fun _ _ h =>
  arbInBits_mono cW (arbVFn_mono cW h)

theorem arbBFn_mono (cW : ℕ) : Monotone (arbBFn cW) :=
  srchBFn_mono (arbMFn_mono cW) (arbBInFn_mono cW)

theorem arbVFn_instLen (cW V : ℕ) : arbVFn cW (arbInstLen cW V) = V :=
  strictMonoFloor_self (arbInstLen_strictMono cW) (arbInstLen_zero cW) V

theorem budget_arbInBits (cW : ℕ) :
    ComputableInSpace (arbInBits cW) encNat encNat (fun V => (encNat V).length) := by
  have hid : ComputableInSpace (fun V : ℕ => V) encNat encNat (fun V => (encNat V).length) :=
    budget_id ⟨1, fun _ => by simp⟩
  exact (budget_natMul (budget_const (encB := encNat) cW)
    (budget_natSucc (budget_natLog2 (budget_natSucc hid)))).of_enc_eq fun _ => rfl

theorem budget_arbInstLen (cW : ℕ) :
    ComputableInSpace (arbInstLen cW) encNat encNat (fun V => (encNat V).length) := by
  have hid : ComputableInSpace (fun V : ℕ => V) encNat encNat (fun V => (encNat V).length) :=
    budget_id ⟨1, fun _ => by simp⟩
  have hv2 := budget_natMul hid hid
  exact (budget_natAdd (budget_natAdd hid hv2) (budget_natMul hv2 (budget_arbInBits cW))).of_enc_eq
    fun _ => rfl

theorem budget_arbVFn (cW : ℕ) :
    ComputableInSpace (arbVFn cW) encNat encNat (fun n => (encNat n).length) :=
  budget_strictMonoFloor (budget_arbInstLen cW)

theorem budget_arbMFn (cW : ℕ) :
    ComputableInSpace (arbMFn cW) encNat encNat (fun n => (encNat n).length) :=
  (budget_natMul (budget_arbVFn cW) (budget_arbVFn cW)).of_enc_eq fun _ => rfl

theorem budget_arbBInFn (cW : ℕ) :
    ComputableInSpace (arbBInFn cW) encNat encNat (fun n => (encNat n).length) :=
  (budget_comp_linear (budget_arbInBits cW) (budget_arbVFn cW)).of_enc_eq fun _ => rfl

theorem budget_arbKFn (cW : ℕ) :
    ComputableInSpace (arbKFn cW) encNat encNat (fun n => (encNat n).length) :=
  (budget_natPred (budget_arbVFn cW)).of_enc_eq fun _ => rfl

theorem budget_arbQueryLen (cW : ℕ) :
    ComputableInSpace (arbQueryLen cW) encNat encNat (fun V => (encNat V).length) := by
  have hid : ComputableInSpace (fun V : ℕ => V) encNat encNat (fun V => (encNat V).length) :=
    budget_id ⟨1, fun _ => by simp⟩
  have hv2 := budget_natMul hid hid
  have hbIdx := budget_natSucc (budget_natLog2 (budget_natSucc hv2))
  have hbCat := budget_natSucc hbIdx
  have hbShift := budget_natSucc (budget_natAdd hbCat hbIdx)
  have heHi := budget_natAdd (budget_natAdd hbIdx (budget_arbInBits cW)) hbShift
  have hbW := budget_natSucc heHi
  exact (budget_natAdd (budget_natAdd (budget_arbInstLen cW) (budget_natMul hv2 hbW)) hbW).of_enc_eq
    fun _ => rfl

theorem budget_arbQLen0 (cW : ℕ) :
    ComputableInSpace (arbQLen0 cW) encNat encNat (fun V => (encNat V).length) := by
  have hid : ComputableInSpace (fun V : ℕ => V) encNat encNat (fun V => (encNat V).length) :=
    budget_id ⟨1, fun _ => by simp⟩
  exact (budget_ite (budget_natIsZero hid) (budget_const (encB := encNat) 0)
    (budget_arbQueryLen cW)).of_enc_eq fun V => congrArg encNat <| by
      unfold arbQLen0; simp only [decide_eq_true_eq]

/-- Rooted polynomially weighted digraph instance (`V ≥ 1` vertices, weights
`< 2^(arbInBits cW V)`). -/
@[ext] structure WeightedDigraphInst (cW : ℕ) where
  /-- Number of vertices in the directed graph. -/
  V : ℕ
  hV : 1 ≤ V
  /-- Designated root vertex for spanning arborescences. -/
  root : Fin V
  /-- Boolean directed adjacency matrix. -/
  adj : Fin V → Fin V → Bool
  /-- Nonnegative integer arc weight matrix. -/
  wIn : Fin V → Fin V → ℕ
  hwIn : ∀ u v, wIn u v < 2 ^ arbInBits cW V

/-- Underlying `Digraph (Fin inst.V)` of a weighted digraph instance. -/
@[expose] def WeightedDigraphInst.digraph {cW : ℕ} (inst : WeightedDigraphInst cW) :
    Digraph (Fin inst.V) where
  Adj u v := inst.adj u v = true

/-- Arc-reversed weighted digraph instance (swaps in-arborescences and out-arborescences). -/
@[simps -isSimp, expose] def WeightedDigraphInst.reverse {cW : ℕ} (inst : WeightedDigraphInst cW) :
    WeightedDigraphInst cW where
  V := inst.V
  hV := inst.hV
  root := inst.root
  adj u v := inst.adj v u
  wIn u v := inst.wIn v u
  hwIn u v := inst.hwIn v u

/-- Arc-indexed input weight function `Fin (V * V) → ℕ`. -/
@[expose] def WeightedDigraphInst.arcWeight {cW : ℕ} (inst : WeightedDigraphInst cW)
    (e : Fin (inst.V * inst.V)) : ℕ :=
  inst.wIn ⟨e.val / inst.V, Nat.div_lt_of_lt_mul e.isLt⟩
    ⟨e.val % inst.V, Nat.mod_lt _ inst.hV⟩

theorem WeightedDigraphInst.arcWeight_eq {cW : ℕ} (inst : WeightedDigraphInst cW)
    (e : Fin (inst.V * inst.V)) :
    inst.arcWeight e = inst.wIn ⟨e.val / inst.V, Nat.div_lt_of_lt_mul e.isLt⟩
      ⟨e.val % inst.V, Nat.mod_lt _ inst.hV⟩ := rfl

theorem WeightedDigraphInst.arcWeight_lt {cW : ℕ} (inst : WeightedDigraphInst cW)
    (e : Fin (inst.V * inst.V)) : inst.arcWeight e < 2 ^ arbInBits cW inst.V :=
  inst.hwIn _ _

/-- Fixed-width binary encoding of `WeightedDigraphInst cW`:
one-hot root (`V` bits), row-major adjacency (`V^2` bits), fixed-width arc weights (`V^2 * bIn`
bits). -/
@[expose] def encWeightedDigraphFun (cW : ℕ) (inst : WeightedDigraphInst cW) : List Bool :=
  let V := inst.V
  let bIn := arbInBits cW V
  List.ofFn (fun r : Fin V => decide (r = inst.root)) ++
  List.ofFn (fun e : Fin (V * V) =>
    inst.adj ⟨e.val / V, Nat.div_lt_of_lt_mul e.isLt⟩
      ⟨e.val % V, Nat.mod_lt _ inst.hV⟩) ++
  (List.ofFn fun e : Fin (V * V) => encFixedBits bIn (inst.arcWeight e)).flatten

theorem length_encWeightedDigraphFun (cW : ℕ) (inst : WeightedDigraphInst cW) :
    (encWeightedDigraphFun cW inst).length = arbInstLen cW inst.V := by
  unfold encWeightedDigraphFun arbInstLen
  simp only [List.length_append, List.length_ofFn, List.length_flatten, List.map_ofFn,
    Function.comp_def, length_encFixedBits]
  have hsum : (List.ofFn fun _ : Fin (inst.V * inst.V) => arbInBits cW inst.V).sum =
      inst.V * inst.V * arbInBits cW inst.V := by
    rw [show (List.ofFn fun _ : Fin (inst.V * inst.V) => arbInBits cW inst.V) =
        List.replicate (inst.V * inst.V) (arbInBits cW inst.V) by
          refine List.ext_getElem (by simp) fun _ _ _ => by simp]
    simp [List.sum_replicate, smul_eq_mul]
  rw [hsum]

private theorem getElem?_flatten_fixedBits {k b : ℕ} (hb : 0 < b) (f : Fin k → ℕ) {idx : ℕ}
    (hidx : idx < k * b) :
    ((List.ofFn fun e : Fin k => encFixedBits b (f e)).flatten)[idx]? =
      some (Nat.testBit (f ⟨idx / b, Nat.div_lt_of_lt_mul (mul_comm k b ▸ hidx)⟩) (idx % b)) := by
  induction k generalizing idx with
  | zero => simp at hidx
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    by_cases hi : idx < b
    · rw [List.getElem?_append_left (by rw [length_encFixedBits]; exact hi),
        List.getElem?_eq_getElem (by rw [length_encFixedBits]; exact hi),
        getElem_encFixedBits hi]
      simp [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
    · rw [List.getElem?_append_right (by rw [length_encFixedBits]; omega), length_encFixedBits]
      have hidx' : idx - b < k * b := by rw [Nat.succ_mul] at hidx; omega
      rw [ih (fun e => f e.succ) hidx']
      have hdiv : idx / b = (idx - b) / b + 1 := by
        have h1 : idx = (idx - b) + b := by omega
        conv_lhs => rw [h1, Nat.add_div_right _ hb]
      have hmod : idx % b = (idx - b) % b := by
        have h1 : idx = (idx - b) + b := by omega
        conv_lhs => rw [h1, Nat.add_mod_right]
      congr 1; congr 1
      · exact congrArg f (Fin.ext (by dsimp; omega))
      · exact hmod.symm

theorem getElem?_encWeightedDigraphFun (cW : ℕ) (inst : WeightedDigraphInst cW) (pos : ℕ) :
    let V := inst.V
    let bIn := arbInBits cW V
    (encWeightedDigraphFun cW inst)[pos]? =
      if h1 : pos < V then some (decide (pos = inst.root.val))
      else if h2 : pos < V + V * V then
        let e := pos - V
        some (inst.adj ⟨e / V, Nat.div_lt_of_lt_mul (show e < V * V by dsimp only [e]; omega)⟩
          ⟨e % V, Nat.mod_lt _ inst.hV⟩)
      else if h3 : pos < V + V * V + V * V * bIn then
        if _ : 0 < bIn then
          let rel := pos - (V + V * V)
          some (Nat.testBit (inst.arcWeight ⟨rel / bIn, Nat.div_lt_of_lt_mul (by
            have : rel < V * V * bIn := by dsimp only [rel]; omega
            rwa [mul_comm])⟩) (rel % bIn))
        else none
      else none := by
  intro V bIn
  let l1 := List.ofFn (fun r : Fin V => decide (r = inst.root))
  let l2 := List.ofFn (fun e : Fin (V * V) =>
    inst.adj ⟨e.val / V, Nat.div_lt_of_lt_mul e.isLt⟩
      ⟨e.val % V, Nat.mod_lt _ inst.hV⟩)
  let l3 := (List.ofFn fun e : Fin (V * V) => encFixedBits bIn (inst.arcWeight e)).flatten
  change (l1 ++ l2 ++ l3)[pos]? = _
  have hl1 : l1.length = V := by simp [l1]
  have hl2 : l2.length = V * V := by simp [l2]
  have hl3 : l3.length = V * V * bIn := by
    simp only [l3, List.length_flatten, List.map_ofFn, Function.comp_def, length_encFixedBits]
    rw [show (List.ofFn fun _ : Fin (V * V) => bIn) = List.replicate (V * V) bIn by
      refine List.ext_getElem (by simp) fun _ _ _ => by simp]
    simp [List.sum_replicate, smul_eq_mul]
  by_cases h1 : pos < V
  · simp only [h1, ↓reduceDIte]
    rw [List.append_assoc, List.getElem?_append_left (by omega),
      List.getElem?_eq_getElem (by omega)]
    simp [l1, Fin.ext_iff]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : pos < V + V * V
    · simp only [h2, ↓reduceDIte]
      rw [List.getElem?_append_left (by simp only [List.length_append, hl1, hl2]; omega),
        List.getElem?_append_right (by omega), hl1, List.getElem?_eq_getElem (by omega)]
      simp [l2]
    · simp only [h2, ↓reduceDIte]
      rw [List.getElem?_append_right (by simp only [List.length_append, hl1, hl2]; omega)]
      simp only [List.length_append, hl1, hl2]
      by_cases h3 : pos < V + V * V + V * V * bIn
      · simp only [h3, ↓reduceDIte]
        have hb : 0 < bIn := by
          by_contra hb0
          have heq : bIn = 0 := by omega
          rw [heq, mul_zero, add_zero] at h3; omega
        simp only [hb, ↓reduceDIte]
        have h3' : pos - (V + V * V) < inst.V * inst.V * arbInBits cW inst.V := by
          change pos - (inst.V + inst.V * inst.V) < inst.V * inst.V * arbInBits cW inst.V
          have h2' : ¬ pos < inst.V + inst.V * inst.V := h2
          have h3'' : pos < inst.V + inst.V * inst.V + inst.V * inst.V * arbInBits cW inst.V := h3
          omega
        exact getElem?_flatten_fixedBits hb inst.arcWeight h3'
      · simp only [h3, ↓reduceDIte]
        exact List.getElem?_eq_none (by omega)

/-- Injectivity of `encWeightedDigraphFun`, packaged as an `Embedding`. -/
@[expose] def encWeightedDigraph (cW : ℕ) : WeightedDigraphInst cW ↪ List Bool where
  toFun := encWeightedDigraphFun cW
  inj' a b h := by
    have hlen := congrArg List.length h
    rw [length_encWeightedDigraphFun, length_encWeightedDigraphFun] at hlen
    have hV : a.V = b.V := (arbInstLen_strictMono cW).injective hlen
    rcases a with ⟨Va, hVa, ra, adja, wa, hwa⟩
    rcases b with ⟨Vb, hVb, rb, adjb, wb, hwb⟩
    dsimp only at hV; subst hV
    have hr : ra = rb := by
      have hg := congrArg (fun l : List Bool => l[ra.val]?) h
      rw [getElem?_encWeightedDigraphFun, getElem?_encWeightedDigraphFun] at hg
      simp only [ra.isLt, ↓reduceDIte, decide_true, Option.some.injEq] at hg
      exact Fin.ext (of_decide_eq_true hg.symm)
    have hadj : adja = adjb := by
      funext u v
      have hpos : Va + (u.val * Va + v.val) < Va + Va * Va := by
        have h1 : (u.val + 1) * Va ≤ Va * Va := Nat.mul_le_mul_right _ u.isLt
        rw [Nat.add_mul, one_mul] at h1; omega
      have hge : ¬ Va + (u.val * Va + v.val) < Va := by omega
      have hg := congrArg (fun l : List Bool => l[Va + (u.val * Va + v.val)]?) h
      rw [getElem?_encWeightedDigraphFun, getElem?_encWeightedDigraphFun] at hg
      simp only [hge, hpos, ↓reduceDIte, Nat.add_sub_cancel_left, Option.some.injEq] at hg
      have hd : (u.val * Va + v.val) / Va = u.val := by
        rw [mul_comm u.val Va, Nat.mul_add_div hVa, Nat.div_eq_of_lt v.isLt, add_zero]
      have hm : (u.val * Va + v.val) % Va = v.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.isLt]
      simpa [hd, hm] using hg
    have hw : wa = wb := by
      funext u v
      refine encFixedBits_injective (hwa u v) (hwb u v) ?_
      refine List.ext_getElem (by simp [length_encFixedBits]) fun bit hb _ => ?_
      rw [length_encFixedBits] at hb
      have hb0 : 0 < arbInBits cW Va := by omega
      set e := u.val * Va + v.val
      have he_lt : e < Va * Va := by
        have h1 : (u.val + 1) * Va ≤ Va * Va := Nat.mul_le_mul_right _ u.isLt
        rw [Nat.add_mul, one_mul] at h1; omega
      set pos := Va + Va * Va + (e * arbInBits cW Va + bit)
      have hge1 : ¬ pos < Va := by omega
      have hge2 : ¬ pos < Va + Va * Va := by omega
      have hlt3 : pos < Va + Va * Va + Va * Va * arbInBits cW Va := by
        have h1 : (e + 1) * arbInBits cW Va ≤ Va * Va * arbInBits cW Va :=
          Nat.mul_le_mul_right _ he_lt
        rw [Nat.add_mul, one_mul] at h1; omega
      have hg := congrArg (fun l : List Bool => l[pos]?) h
      rw [getElem?_encWeightedDigraphFun, getElem?_encWeightedDigraphFun] at hg
      simp only [hge1, hge2, hlt3, hb0, ↓reduceDIte, Option.some.injEq] at hg
      have hsub : pos - (Va + Va * Va) = e * arbInBits cW Va + bit := by omega
      have hdiv : (e * arbInBits cW Va + bit) / arbInBits cW Va = e := by
        rw [mul_comm e, Nat.mul_add_div hb0, Nat.div_eq_of_lt hb, add_zero]
      have hmod : (e * arbInBits cW Va + bit) % arbInBits cW Va = bit := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
      have hdu : e / Va = u.val := by
        dsimp only [e]
        rw [mul_comm u.val Va, Nat.mul_add_div hVa, Nat.div_eq_of_lt v.isLt, add_zero]
      have hmv : e % Va = v.val := by
        dsimp only [e]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.isLt]
      rw [getElem_encFixedBits hb, getElem_encFixedBits hb]
      simpa [WeightedDigraphInst.arcWeight, hsub, hdiv, hmod, hdu, hmv] using hg
    subst hr hadj hw; rfl

theorem arbVFn_enc_eq (cW : ℕ) (inst : WeightedDigraphInst cW) :
    arbVFn cW (encWeightedDigraph cW inst).length = inst.V := by
  change arbVFn cW (encWeightedDigraphFun cW inst).length = inst.V
  rw [length_encWeightedDigraphFun, arbVFn_instLen]

/-- Logspace-addressable `InputWeightSpec` for `WeightedDigraphInst cW`. -/
@[expose] def arbWeightSpec (cW : ℕ) :
    InputWeightSpec (WeightedDigraphInst cW) (encWeightedDigraph cW) (arbMFn cW) (arbBInFn cW) where
  wIn inst e := inst.arcWeight ⟨e.val, by
    have hV := arbVFn_enc_eq cW inst
    simpa only [arbMFn, hV] using e.isLt⟩
  wIn_lt inst e := by
    have hV := arbVFn_enc_eq cW inst
    unfold arbBInFn; rw [hV]; exact inst.arcWeight_lt _
  bitPos p :=
    let V := arbVFn cW p.1
    let bIn := arbInBits cW V
    if p.2.1 < V * V ∧ p.2.2 < bIn then some (V + V * V + p.2.1 * bIn + p.2.2) else none
  bitPos_inSpace := by
    have hn := fst encNat (encPair encNat encNat)
    have he := budget_comp_linear (fst encNat encNat) (snd encNat (encPair encNat encNat))
    have hbit := budget_comp_linear (snd encNat encNat) (snd encNat (encPair encNat encNat))
    have hV := budget_comp_linear (budget_arbVFn cW) hn
    have hV2 := budget_natMul hV hV
    have hbIn := budget_comp_linear (budget_arbInBits cW) hV
    have hcond := budget_boolAnd (budget_natLt he hV2) (budget_natLt hbit hbIn)
    have haddr := budget_natAdd (budget_natAdd (budget_natAdd hV hV2) (budget_natMul he hbIn)) hbit
    exact (budget_ite hcond (budget_optionSome haddr) (budget_const none)).of_enc_eq fun _ => by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
  bitPos_spec inst e bit hbit := by
    have hV := arbVFn_enc_eq cW inst
    have hlen : (encWeightedDigraph cW inst).length = arbInstLen cW inst.V :=
      length_encWeightedDigraphFun cW inst
    have he_lt : e.val < inst.V * inst.V := by
      simpa only [arbMFn, hV] using e.isLt
    have hb_lt : bit < arbInBits cW inst.V := by
      unfold arbBInFn at hbit; rwa [hV] at hbit
    have hb0 : 0 < arbInBits cW inst.V := by omega
    dsimp only
    simp only [hV, he_lt, hb_lt, and_self, ↓reduceIte]
    have hlt3 : inst.V + inst.V * inst.V + e.val * arbInBits cW inst.V + bit <
        inst.V + inst.V * inst.V + inst.V * inst.V * arbInBits cW inst.V := by
      have h1 : (e.val + 1) * arbInBits cW inst.V ≤ inst.V * inst.V * arbInBits cW inst.V :=
        Nat.mul_le_mul_right _ he_lt
      rw [Nat.add_mul, one_mul] at h1; omega
    have hpos_lt : inst.V + inst.V * inst.V + e.val * arbInBits cW inst.V + bit <
        (encWeightedDigraph cW inst).length :=
      lt_of_lt_of_eq hlt3 hlen.symm
    refine ⟨hpos_lt, ?_⟩
    have hg : (encWeightedDigraph cW inst)[inst.V + inst.V * inst.V +
        e.val * arbInBits cW inst.V + bit]? =
        some ((encWeightedDigraph cW inst)[inst.V + inst.V * inst.V +
          e.val * arbInBits cW inst.V + bit]'hpos_lt) := List.getElem?_eq_getElem hpos_lt
    change (encWeightedDigraphFun cW inst)[_]? = _ at hg
    rw [getElem?_encWeightedDigraphFun] at hg
    have hge1 : ¬ inst.V + inst.V * inst.V + e.val * arbInBits cW inst.V + bit < inst.V := by omega
    have hge2 : ¬ inst.V + inst.V * inst.V + e.val * arbInBits cW inst.V + bit <
        inst.V + inst.V * inst.V := by omega
    simp only [hge1, hge2, hlt3, hb0, ↓reduceDIte, Option.some.injEq] at hg
    have hsub : inst.V + inst.V * inst.V + e.val * arbInBits cW inst.V + bit -
        (inst.V + inst.V * inst.V) = e.val * arbInBits cW inst.V + bit := by omega
    have hdiv : (e.val * arbInBits cW inst.V + bit) / arbInBits cW inst.V = e.val := by
      rw [mul_comm e.val, Nat.mul_add_div hb0, Nat.div_eq_of_lt hb_lt, add_zero]
    have hmod : (e.val * arbInBits cW inst.V + bit) % arbInBits cW inst.V = bit := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb_lt]
    simpa [hsub, hdiv, hmod] using hg.symm

end ArbParams

/-! ### 2. Arborescence Relation, Fixed Cardinality, and Matrix-Tree Polynomial Bridge -/

section ArbMatrixTree

/-- Digraph on `Fin V` defined by an arc-indicator mask `y : Fin (V * V) → Bool`. -/
@[simps -isSimp, expose] def digraphOfArcMask (V : ℕ) (y : Fin (V * V) → Bool) :
    Digraph (Fin V) where
  Adj u v :=
    y ⟨u.val * V + v.val, by
      have h1 : (u.val + 1) * V ≤ V * V := Nat.mul_le_mul_right V u.isLt
      rw [Nat.add_mul, one_mul] at h1; omega⟩ = true

/-- Spanning in-arborescence witness relation on `WeightedDigraphInst cW`:
`y` encodes a spanning in-arborescence `T ≤ inst.digraph` rooted at `inst.root`. -/
@[expose] def ArbRel (cW : ℕ) : WeightedDigraphInst cW × List Bool → Prop :=
  fun p => ∃ y : Fin (p.1.V * p.1.V) → Bool,
    p.2 = List.ofFn y ∧
    digraphOfArcMask p.1.V y ≤ p.1.digraph ∧
    (digraphOfArcMask p.1.V y).IsInArborescence p.1.root

/-- Reversed digraph (all arcs flipped). -/
@[simps -isSimp, expose] def digraphReverse {V : Type*} (G : Digraph V) : Digraph V where
  Adj u v := G.Adj v u

/-- Spanning out-arborescence witness relation on `WeightedDigraphInst cW` (all arcs directed away
from `inst.root`, i.e., `digraphReverse T` is a spanning in-arborescence of `inst.reverse`). -/
@[expose] def ArbOutRel (cW : ℕ) : WeightedDigraphInst cW × List Bool → Prop :=
  fun p => ∃ y : Fin (p.1.V * p.1.V) → Bool,
    p.2 = List.ofFn y ∧
    digraphOfArcMask p.1.V y ≤ p.1.digraph ∧
    (digraphReverse (digraphOfArcMask p.1.V y)).IsInArborescence p.1.root

/-- Every spanning in-arborescence on `V` vertices has exactly `V - 1` arcs. -/
theorem hammingWeight_of_isInArborescence {V : ℕ} (hV : 1 ≤ V) (r : Fin V)
    (y : Fin (V * V) → Bool) (harb : (digraphOfArcMask V y).IsInArborescence r) :
    hammingWeight y = V - 1 := by
  classical
  dsimp only [hammingWeight_eq]
  rw [← Finset.card_filter]
  obtain ⟨p, hpr, hpEq⟩ := harb.exists_parentDigraph_eq
  have hbij : (Finset.univ.filter fun e : Fin (V * V) => y e = true).card =
      (Finset.univ.filter fun u : Fin V => u ≠ r).card := by
    refine Finset.card_bij
      (fun e _ => (⟨e.val / V, Nat.div_lt_of_lt_mul e.isLt⟩ : Fin V))
      (fun e he => ?_) (fun e₁ he₁ e₂ he₂ hdiv => ?_) (fun u hu => ?_)
    · have hyt : y e = true := (Finset.mem_filter.mp he).2
      let u : Fin V := ⟨e.val / V, Nat.div_lt_of_lt_mul e.isLt⟩
      let v : Fin V := ⟨e.val % V, Nat.mod_lt _ hV⟩
      have heq : u.val * V + v.val = e.val := by
        dsimp only [u, v]; rw [mul_comm]; exact Nat.div_add_mod e.val V
      have hadj : (digraphOfArcMask V y).Adj u v := by
        unfold digraphOfArcMask; convert hyt using 2; exact Fin.ext heq
      rw [← hpEq, Digraph.parentDigraph_adj] at hadj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.1⟩
    · have hy1 : y e₁ = true := (Finset.mem_filter.mp he₁).2
      have hy2 : y e₂ = true := (Finset.mem_filter.mp he₂).2
      let u₁ : Fin V := ⟨e₁.val / V, Nat.div_lt_of_lt_mul e₁.isLt⟩
      let v₁ : Fin V := ⟨e₁.val % V, Nat.mod_lt _ hV⟩
      let u₂ : Fin V := ⟨e₂.val / V, Nat.div_lt_of_lt_mul e₂.isLt⟩
      let v₂ : Fin V := ⟨e₂.val % V, Nat.mod_lt _ hV⟩
      have hu : u₁ = u₂ := hdiv
      have ha1 : (digraphOfArcMask V y).Adj u₁ v₁ := by
        unfold digraphOfArcMask; convert hy1 using 2
        exact Fin.ext (by dsimp only [u₁, v₁]; rw [mul_comm]; exact Nat.div_add_mod e₁.val V)
      have ha2 : (digraphOfArcMask V y).Adj u₂ v₂ := by
        unfold digraphOfArcMask; convert hy2 using 2
        exact Fin.ext (by dsimp only [u₂, v₂]; rw [mul_comm]; exact Nat.div_add_mod e₂.val V)
      rw [← hpEq, Digraph.parentDigraph_adj] at ha1 ha2
      have hv : v₁ = v₂ := ha1.2.symm.trans (by rw [hu]; exact ha2.2)
      apply Fin.ext
      have h1 := Nat.div_add_mod e₁.val V
      have h2 := Nat.div_add_mod e₂.val V
      have huval : e₁.val / V = e₂.val / V := congrArg Fin.val hu
      have hvval : e₁.val % V = e₂.val % V := congrArg Fin.val hv
      rw [← h1, ← h2, huval, hvval]
    · have hur : u ≠ r := (Finset.mem_filter.mp hu).2
      have hadj : (digraphOfArcMask V y).Adj u (p u) := by
        rw [← hpEq, Digraph.parentDigraph_adj]; exact ⟨hur, rfl⟩
      have hlt : u.val * V + (p u).val < V * V := by
        have h1 : (u.val + 1) * V ≤ V * V := Nat.mul_le_mul_right V u.isLt
        have h2 : (p u).val < V := (p u).isLt
        rw [Nat.add_mul, one_mul] at h1; omega
      refine ⟨⟨u.val * V + (p u).val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
      apply Fin.ext; dsimp only
      rw [mul_comm u.val V, Nat.mul_add_div hV, Nat.div_eq_of_lt (p u).isLt, add_zero]
  rw [hbij]
  have hcomp : (Finset.univ.filter fun u : Fin V => u ≠ r) = Finset.univ.erase r := by
    ext u; simp [Finset.mem_erase]
  rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]

theorem arbRel_hammingWeight (cW : ℕ) (inst : WeightedDigraphInst cW)
    (y : Fin (arbMFn cW (encWeightedDigraph cW inst).length) → Bool)
    (hR : ArbRel cW (inst, List.ofFn y)) :
    hammingWeight y = arbKFn cW (encWeightedDigraph cW inst).length := by
  have hV := arbVFn_enc_eq cW inst
  have hK : arbKFn cW (encWeightedDigraph cW inst).length = inst.V - 1 := by
    unfold arbKFn; rw [hV]
  rw [hK]
  obtain ⟨y', hyEq, _, harb⟩ := hR
  dsimp only at hyEq
  have hhw : hammingWeight y = hammingWeight y' := by
    dsimp only [hammingWeight_eq]
    have h1 : ∀ {k : ℕ} (f : Fin k → Bool),
        (∑ e : Fin k, if f e = true then 1 else 0) = (List.ofFn f).count true := by
      intro k f
      rw [← Finset.card_filter, List.count_eq_length_filter]
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.ofFn_succ, List.filter_cons, Fin.card_filter_univ_succ]
        cases f 0 <;> simp [ih (fun i => f i.succ)]
    rw [h1 y, h1 y', hyEq]
  rw [hhw]
  exact hammingWeight_of_isInArborescence inst.hV inst.root y' harb

/-- Order-preserving embedding `Fin (V - 1) → Fin V` skipping the root vertex `r`. -/
@[expose] def skipRoot {V : ℕ} (r : Fin V) (i : Fin (V - 1)) : Fin V :=
  ⟨if i.val < r.val then i.val else i.val + 1, by
    have hi := i.isLt; have hr := r.isLt; split_ifs <;> omega⟩

theorem skipRoot_ne {V : ℕ} (r : Fin V) (i : Fin (V - 1)) : skipRoot r i ≠ r := by
  intro h; have hv := congrArg Fin.val h; unfold skipRoot at hv; dsimp only at hv
  split_ifs at hv <;> omega

/-- Equivalence between `Fin (V - 1)` and `{v : Fin V // v ≠ r}`. -/
@[expose] def skipRootEquiv {V : ℕ} (r : Fin V) : Fin (V - 1) ≃ {v : Fin V // v ≠ r} where
  toFun i := ⟨skipRoot r i, skipRoot_ne r i⟩
  invFun v := ⟨if v.1.val < r.val then v.1.val else v.1.val - 1, by
    have hne : v.1.val ≠ r.val := fun h => v.2 (Fin.ext h)
    have := v.1.isLt; have := r.isLt
    split_ifs <;> omega⟩
  left_inv i := by
    apply Fin.ext; dsimp only [skipRoot]
    split_ifs <;> omega
  right_inv v := by
    apply Subtype.ext; apply Fin.ext; dsimp only [skipRoot]
    have hne : v.1.val ≠ r.val := fun h => v.2 (Fin.ext h)
    split_ifs <;> omega

/-- Weighted polynomial adjacency matrix `B(u, v) = if adj u v then X ^ W(u, v) else 0`. -/
noncomputable def arbWeightPolyMat {V : ℕ} (R : Type*) [CommRing R]
    (adj : Fin V → Fin V → Bool) (W : Fin (V * V) → ℕ) : Matrix (Fin V) (Fin V) R[X] :=
  Matrix.of fun u v =>
    if adj u v then
      X ^ W ⟨u.val * V + v.val, by
        have h1 : (u.val + 1) * V ≤ V * V := Nat.mul_le_mul_right V u.isLt
        rw [Nat.add_mul, one_mul] at h1; omega⟩
    else 0

/-- Reduced polynomial Laplacian on `Fin (V - 1)` skipping root `r`. -/
noncomputable def arbPolyMat {V : ℕ} (R : Type*) [CommRing R]
    (adj : Fin V → Fin V → Bool) (W : Fin (V * V) → ℕ) (r : Fin V) :
    Matrix (Fin (V - 1)) (Fin (V - 1)) R[X] :=
  (arbWeightPolyMat R adj W).laplacian.submatrix (skipRoot r) (skipRoot r)

/-- Exact coefficient of `arbPolyMat`: off-diagonal entries are `-X^W(u,v)` when `adj u v`,
and diagonal entries are `∑_{v ≠ u, adj u v} X^W(u,v)`. -/
theorem arbPolyMat_coeff {V : ℕ} (R : Type*) [CommRing R] (adj : Fin V → Fin V → Bool)
    (W : Fin (V * V) → ℕ) (r : Fin V) (i j : Fin (V - 1)) (d : ℕ) :
    let u := skipRoot r i
    let v := skipRoot r j
    ((arbPolyMat R adj W r i j).coeff d) =
      if i = j then
        ((Finset.univ.filter fun w : Fin V => w ≠ u ∧ adj u w = true ∧
          W ⟨u.val * V + w.val, by
            have h1 : (u.val + 1) * V ≤ V * V := Nat.mul_le_mul_right V u.isLt
            rw [Nat.add_mul, one_mul] at h1; omega⟩ = d).card : R)
      else
        if adj u v = true ∧
            W ⟨u.val * V + v.val, by
              have h1 : (u.val + 1) * V ≤ V * V := Nat.mul_le_mul_right V u.isLt
              rw [Nat.add_mul, one_mul] at h1; omega⟩ = d
        then (-1 : R) else 0 := by
  intro u v
  unfold arbPolyMat
  rw [Matrix.submatrix_apply, Matrix.laplacian_apply]
  have huv : u = v ↔ i = j := ⟨fun h => (skipRootEquiv r).injective (Subtype.ext h),
    fun h => by dsimp only [u, v]; rw [h]⟩
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun w : Fin V => (arbWeightPolyMat R adj W u w).coeff d) (Finset.mem_univ u)
    rw [← hsplit, add_sub_cancel_left]
    have herase : Finset.univ.erase u = Finset.univ.filter (fun w : Fin V => w ≠ u) := by
      ext w; simp [Finset.mem_erase]
    rw [herase, Finset.sum_filter]
    have hterm : ∀ w : Fin V,
        (if w ≠ u then (arbWeightPolyMat R adj W u w).coeff d else 0) =
        if w ≠ u ∧ adj u w = true ∧
            W ⟨u.val * V + w.val, by
              have h1 : (u.val + 1) * V ≤ V * V := Nat.mul_le_mul_right V u.isLt
              rw [Nat.add_mul, one_mul] at h1; omega⟩ = d
        then (1 : R) else 0 := by
      intro w
      by_cases hne : w ≠ u
      · rw [ite_eq_left hne]
        simp only [ne_eq, hne, not_false_eq_true, true_and, arbWeightPolyMat, Matrix.of_apply]
        by_cases ha : adj u w = true
        · simp only [ha, true_and, ↓reduceIte, Polynomial.coeff_X_pow]
          by_cases hd : W ⟨u.val * V + w.val, by
              have h1 : (u.val + 1) * V ≤ V * V := Nat.mul_le_mul_right V u.isLt
              rw [Nat.add_mul, one_mul] at h1; omega⟩ = d
          · simp [hd]
          · simp [hd, Ne.symm hd]
        · simp [ha]
      · simp [hne]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  · have hne : u ≠ v := mt huv.mp hij
    dsimp only [u, v] at hne ⊢
    simp only [hij, hne, ↓reduceIte, zero_sub, Polynomial.coeff_neg, arbWeightPolyMat,
      Matrix.of_apply]
    by_cases ha : adj (skipRoot r i) (skipRoot r j) = true
    · simp only [ha, true_and, ↓reduceIte, Polynomial.coeff_X_pow]
      by_cases hd : W ⟨(skipRoot r i).val * V + (skipRoot r j).val, by
          have h1 : ((skipRoot r i).val + 1) * V ≤ V * V :=
            Nat.mul_le_mul_right V (skipRoot r i).isLt
          rw [Nat.add_mul, one_mul] at h1; omega⟩ = d
      · simp [hd]
      · simp [hd, Ne.symm hd]
    · simp [ha]

/-- **Directed Matrix-Tree Polynomial Coefficient Identity**: for any commutative ring `R`, the
coefficient of `X^d` in `(arbPolyMat R adj W r).det` equals the number of spanning in-arborescences
of `adj` rooted at `r` whose total `W`-weight equals `d`. -/
theorem arbPolyMat_det_coeff_eq_count {V : ℕ} (hV : 1 ≤ V) (R : Type*) [CommRing R]
    (adj : Fin V → Fin V → Bool) (W : Fin (V * V) → ℕ) (r : Fin V) (d : ℕ) :
    ((arbPolyMat R adj W r).det).coeff d =
      ((@Finset.filter _ (fun y : Fin (V * V) → Bool =>
        digraphOfArcMask V y ≤ ({ Adj := fun u v => adj u v = true } : Digraph (Fin V)) ∧
        (digraphOfArcMask V y).IsInArborescence r ∧
        subsetWeight W y = d) (fun _ => Classical.propDecidable _) Finset.univ).card : R) := by
  classical
  let G : Digraph (Fin V) := { Adj := fun u v => adj u v = true }
  -- Reindex `Fin (V - 1)` to `{v : Fin V // v ≠ r}` and apply Tutte's directed matrix-tree theorem.
  have hdet : (arbPolyMat R adj W r).det =
      ((arbWeightPolyMat R adj W).laplacian.submatrix
        (Subtype.val : {v : Fin V // v ≠ r} → Fin V) Subtype.val).det := by
    have heq : arbPolyMat R adj W r =
        Matrix.reindex (skipRootEquiv r).symm (skipRootEquiv r).symm
          ((arbWeightPolyMat R adj W).laplacian.submatrix
            (Subtype.val : {v : Fin V // v ≠ r} → Fin V) Subtype.val) := by
      ext i j; simp [arbPolyMat, skipRootEquiv]
    rw [heq, Matrix.det_reindex_self]
  rw [hdet, Digraph.det_laplacian_submatrix_eq_finsum_isInArborescence]
  -- Biject `T : Digraph (Fin V)` with `y : Fin (V * V) → Bool`.
  let eMask : (Fin (V * V) → Bool) ≃ Digraph (Fin V) :=
    { toFun := digraphOfArcMask V
      invFun := fun T e => decide (T.Adj
        ⟨e.val / V, Nat.div_lt_of_lt_mul e.isLt⟩
        ⟨e.val % V, Nat.mod_lt _ hV⟩)
      left_inv := fun y => by
        funext e; dsimp only [digraphOfArcMask]
        have heq : (e.val / V) * V + e.val % V = e.val := by
          rw [mul_comm]; exact Nat.div_add_mod e.val V
        have hfin : (⟨(e.val / V) * V + e.val % V, by
            have h1 : (e.val / V + 1) * V ≤ V * V :=
              Nat.mul_le_mul_right V (Nat.div_lt_of_lt_mul e.isLt)
            rw [Nat.add_mul, one_mul] at h1; omega⟩ : Fin (V * V)) = e := Fin.ext heq
        simp [hfin]
      right_inv := fun T => by
        ext u v; dsimp only [digraphOfArcMask]
        have hd : (u.val * V + v.val) / V = u.val := by
          rw [mul_comm u.val V, Nat.mul_add_div hV, Nat.div_eq_of_lt v.isLt, add_zero]
        have hm : (u.val * V + v.val) % V = v.val := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.isLt]
        simp [hd, hm] }
  rw [← finsum_comp_equiv eMask, finsum_eq_sum_of_fintype]
  have hprod : ∀ y : Fin (V * V) → Bool,
      (∏ᶠ (p : Fin V × Fin V) (_ : (digraphOfArcMask V y).Adj p.1 p.2),
        arbWeightPolyMat R adj W p.1 p.2) =
      if digraphOfArcMask V y ≤ G then (X : R[X]) ^ subsetWeight W y else 0 := by
    intro y
    rw [finprod_eq_prod_of_fintype]
    let eArc : Fin V × Fin V ≃ Fin (V * V) :=
      { toFun := fun p => ⟨p.1.val * V + p.2.val, by
          have h1 : (p.1.val + 1) * V ≤ V * V := Nat.mul_le_mul_right V p.1.isLt
          rw [Nat.add_mul, one_mul] at h1; omega⟩
        invFun := fun e => (⟨e.val / V, Nat.div_lt_of_lt_mul e.isLt⟩,
          ⟨e.val % V, Nat.mod_lt _ hV⟩)
        left_inv := fun ⟨u, v⟩ => Prod.ext
          (Fin.ext (by
            dsimp; rw [mul_comm u.val V, Nat.mul_add_div hV, Nat.div_eq_of_lt v.isLt, add_zero]))
          (Fin.ext (by dsimp; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.isLt]))
        right_inv := fun e => Fin.ext (by dsimp; rw [mul_comm]; exact Nat.div_add_mod e.val V) }
    rw [← Equiv.prod_comp eArc.symm]
    have hterm : ∀ e : Fin (V * V),
        (∏ᶠ (_ : (digraphOfArcMask V y).Adj (eArc.symm e).1 (eArc.symm e).2),
          arbWeightPolyMat R adj W (eArc.symm e).1 (eArc.symm e).2) =
        if y e = true then
          if adj (eArc.symm e).1 (eArc.symm e).2 = true then (X : R[X]) ^ W e else 0
        else 1 := by
      intro e
      have hdivmod : e.val / V * V + e.val % V = e.val := by
        rw [mul_comm]; exact Nat.div_add_mod e.val V
      have hadj : (digraphOfArcMask V y).Adj (eArc.symm e).1 (eArc.symm e).2 ↔ y e = true := by
        dsimp only [digraphOfArcMask, eArc]
        exact Iff.of_eq (congrArg (· = true) (congrArg y (Fin.ext hdivmod)))
      by_cases hy : y e = true
      · have htrue : (digraphOfArcMask V y).Adj (eArc.symm e).1 (eArc.symm e).2 := hadj.mpr hy
        simp only [htrue, hy, finprod_true, ↓reduceIte, arbWeightPolyMat, Matrix.of_apply]
        simp only [eArc, Equiv.coe_fn_symm_mk]
        by_cases ha : adj ⟨e.val / V, Nat.div_lt_of_lt_mul e.isLt⟩
            ⟨e.val % V, Nat.mod_lt _ hV⟩ = true
        · simp only [ha, ↓reduceIte]; congr 1; exact congrArg W (Fin.ext hdivmod)
        · simp [ha]
      · have hfalse : ¬ (digraphOfArcMask V y).Adj (eArc.symm e).1 (eArc.symm e).2 :=
          mt hadj.mp hy
        simp [hfalse, hy]
    simp_rw [hterm]
    by_cases hle : digraphOfArcMask V y ≤ G
    · simp only [hle, ↓reduceIte]
      have hpow : ∀ e : Fin (V * V),
          (if y e = true then
            if adj (eArc.symm e).1 (eArc.symm e).2 = true then (X : R[X]) ^ W e else 0
          else 1) = (X : R[X]) ^ (if y e = true then W e else 0) := by
        intro e
        by_cases hy : y e = true
        · have hadj : adj (eArc.symm e).1 (eArc.symm e).2 = true := by
            apply hle
            dsimp only [digraphOfArcMask, eArc]
            have hdivmod : e.val / V * V + e.val % V = e.val := by
              rw [mul_comm]; exact Nat.div_add_mod e.val V
            exact (congrArg y (Fin.ext hdivmod)).trans hy
          simp [hy, hadj]
        · simp [hy]
      simp_rw [hpow]
      rw [Finset.prod_pow_eq_pow_sum]; rfl
    · simp only [hle, ↓reduceIte]
      have hex : ∃ u v : Fin V, (digraphOfArcMask V y).Adj u v ∧ ¬ G.Adj u v := by
        by_contra hall; push Not at hall; exact hle hall
      obtain ⟨u, v, huv, hnot⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ (eArc (u, v))) ?_
      have h1 : eArc.symm (eArc (u, v)) = (u, v) := eArc.symm_apply_apply (u, v)
      rw [h1]
      have hye : y (eArc (u, v)) = true := huv
      have hna : ¬ adj u v = true := hnot
      simp [hye, hna]
  have hsum_eq : (∑ y : Fin (V * V) → Bool,
        ∑ᶠ (_ : (digraphOfArcMask V y).IsInArborescence r),
          ∏ᶠ (p : Fin V × Fin V) (_ : (digraphOfArcMask V y).Adj p.1 p.2),
            arbWeightPolyMat R adj W p.1 p.2) =
      ∑ y : Fin (V * V) → Bool,
        if digraphOfArcMask V y ≤ G ∧ (digraphOfArcMask V y).IsInArborescence r then
          (X : R[X]) ^ subsetWeight W y
        else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hprod y, finsum_eq_if]
    by_cases h1 : digraphOfArcMask V y ≤ G <;>
      by_cases h2 : (digraphOfArcMask V y).IsInArborescence r <;> simp [h1, h2]
  change (∑ y : Fin (V * V) → Bool,
        ∑ᶠ (_ : (digraphOfArcMask V y).IsInArborescence r),
          ∏ᶠ (p : Fin V × Fin V) (_ : (digraphOfArcMask V y).Adj p.1 p.2),
            arbWeightPolyMat R adj W p.1 p.2).coeff d = _
  rw [hsum_eq, Polynomial.finsetSum_coeff]
  have hct : ∀ y : Fin (V * V) → Bool,
      (if digraphOfArcMask V y ≤ G ∧ (digraphOfArcMask V y).IsInArborescence r then
        (X : R[X]) ^ subsetWeight W y else 0).coeff d =
      if digraphOfArcMask V y ≤ G ∧ (digraphOfArcMask V y).IsInArborescence r ∧
          subsetWeight W y = d then (1 : R) else 0 := by
    intro y
    by_cases h1 : digraphOfArcMask V y ≤ G ∧ (digraphOfArcMask V y).IsInArborescence r
    · simp only [h1, true_and, ↓reduceIte, Polynomial.coeff_X_pow]
      by_cases hd : subsetWeight W y = d
      · simp [hd]
      · simp [hd, Ne.symm hd]
    · have hnot : ¬ (digraphOfArcMask V y ≤ G ∧ (digraphOfArcMask V y).IsInArborescence r ∧
          subsetWeight W y = d) := fun h => h1 ⟨h.1, h.2.1⟩
      simp [h1, hnot]
  simp_rw [hct, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact congrArg (fun s : Finset _ => (s.card : R))
    (@Finset.filter_congr_decidable _ Finset.univ _ _ (fun _ => Classical.propDecidable _))

/-- Prime bound `chebyshevPrimeBound (V * (Nat.log2 V + 1) + 1) 0` sufficient to witness any
nonzero count of spanning in-arborescences on `V` vertices. -/
@[expose] def arbPrimeBound (V : ℕ) : ℕ :=
  chebyshevPrimeBound (V * (Nat.log2 V + 1) + 1) 0

/-- Cardinality of spanning in-arborescences on `V` vertices is strictly below
`2 ^ (V * (Nat.log2 V + 1) + 1)`. -/
theorem card_isInArborescence_lt_two_pow {V : ℕ} (hV : 1 ≤ V) (r : Fin V) :
    (@Finset.filter _ (fun y : Fin (V * V) → Bool =>
      (digraphOfArcMask V y).IsInArborescence r)
      (fun _ => Classical.propDecidable _) Finset.univ).card <
      2 ^ (V * (Nat.log2 V + 1) + 1) := by
  classical
  have hfc : (@Finset.filter _ (fun y : Fin (V * V) → Bool =>
      (digraphOfArcMask V y).IsInArborescence r)
      (fun _ => Classical.propDecidable _) Finset.univ) =
      Finset.univ.filter fun y : Fin (V * V) → Bool =>
        (digraphOfArcMask V y).IsInArborescence r :=
    (@Finset.filter_congr_decidable _ Finset.univ _ _ (fun _ => Classical.propDecidable _)).symm
  rw [hfc]
  have hle : (Finset.univ.filter fun y : Fin (V * V) → Bool =>
      (digraphOfArcMask V y).IsInArborescence r).card ≤ Fintype.card (Fin V → Fin V) := by
    let toParent : {y : Fin (V * V) → Bool // (digraphOfArcMask V y).IsInArborescence r} →
        (Fin V → Fin V) := fun y => (y.2.exists_parentDigraph_eq).choose
    have hinj : Function.Injective toParent := by
      intro y₁ y₂ heq
      apply Subtype.ext
      have h1 := (y₁.2.exists_parentDigraph_eq).choose_spec.2
      have h2 := (y₂.2.exists_parentDigraph_eq).choose_spec.2
      have hdg : digraphOfArcMask V y₁.1 = digraphOfArcMask V y₂.1 := by
        rw [← h1, ← h2]; exact congrArg (Digraph.parentDigraph r) heq
      funext e
      let u : Fin V := ⟨e.val / V, Nat.div_lt_of_lt_mul e.isLt⟩
      let v : Fin V := ⟨e.val % V, Nat.mod_lt _ hV⟩
      have hfin : (⟨u.val * V + v.val, by
          have h1' : (u.val + 1) * V ≤ V * V := Nat.mul_le_mul_right V u.isLt
          rw [Nat.add_mul, one_mul] at h1'; omega⟩ : Fin (V * V)) = e :=
        Fin.ext (by dsimp only [u, v]; rw [mul_comm]; exact Nat.div_add_mod e.val V)
      have ha : (digraphOfArcMask V y₁.1).Adj u v ↔ (digraphOfArcMask V y₂.1).Adj u v := by
        rw [hdg]
      dsimp only [digraphOfArcMask] at ha
      rw [hfin] at ha
      cases h1' : y₁.1 e <;> cases h2' : y₂.1 e <;> simp_all
    rw [← Fintype.card_subtype]
    exact Fintype.card_le_of_injective toParent hinj
  have hcard : Fintype.card (Fin V → Fin V) = V ^ V := by simp
  have hV_lt : V < 2 ^ (Nat.log2 V + 1) := Nat.lt_log2_self
  have hpow_le : V ^ V ≤ (2 ^ (Nat.log2 V + 1)) ^ V := Nat.pow_le_pow_left hV_lt.le V
  rw [← pow_mul, mul_comm (Nat.log2 V + 1) V] at hpow_le
  have hlt : 2 ^ (V * (Nat.log2 V + 1)) < 2 ^ (V * (Nat.log2 V + 1) + 1) :=
    Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
  omega

/-- **Small-Prime Detection Criterion for Weighted Arborescence Decision**:
there exists a spanning in-arborescence of weight `≤ thr` iff for some prime `p ≤ arbPrimeBound V`
and some `d ≤ thr`, the `X^d` coefficient of `(-1)^(V - 1) * (arbPolyMat (ZMod p) adj W r).det`
is nonzero in `ZMod p`. -/
theorem arbWeightedDecision_iff_exists_prime {V : ℕ} (hV : 1 ≤ V)
    (adj : Fin V → Fin V → Bool) (W : Fin (V * V) → ℕ) (r : Fin V) (thr : ℕ) :
    (∃ y : Fin (V * V) → Bool,
      digraphOfArcMask V y ≤ { Adj := fun u v => adj u v = true } ∧
      (digraphOfArcMask V y).IsInArborescence r ∧
      subsetWeight W y ≤ thr) ↔
    ∃ p ≤ arbPrimeBound V, p.Prime ∧ ∃ d ≤ thr,
      (((-1 : (ZMod p)[X]) ^ (V - 1) * (arbPolyMat (ZMod p) adj W r).det).coeff d).val ≠ 0 := by
  classical
  let cnt (d : ℕ) : ℕ :=
    (Finset.univ.filter fun y : Fin (V * V) → Bool =>
      digraphOfArcMask V y ≤ ({ Adj := fun u v => adj u v = true } : Digraph (Fin V)) ∧
      (digraphOfArcMask V y).IsInArborescence r ∧ subsetWeight W y = d).card
  have hcoeff_ne : ∀ (p : ℕ) (_ : p.Prime) (d : ℕ),
      ((((-1 : (ZMod p)[X]) ^ (V - 1) * (arbPolyMat (ZMod p) adj W r).det).coeff d).val ≠ 0) ↔
      ¬ p ∣ cnt d := by
    intro p hp d
    have : Fact p.Prime := ⟨hp⟩
    have hsign : ((-1 : (ZMod p)[X]) ^ (V - 1) * (arbPolyMat (ZMod p) adj W r).det).coeff d =
        (-1 : ZMod p) ^ (V - 1) * ((arbPolyMat (ZMod p) adj W r).det).coeff d := by
      have hC : (-1 : (ZMod p)[X]) ^ (V - 1) = Polynomial.C ((-1 : ZMod p) ^ (V - 1)) := by
        simp
      rw [hC, Polynomial.coeff_C_mul]
    have hfc1 : (@Finset.filter _ (fun y : Fin (V * V) → Bool =>
        digraphOfArcMask V y ≤ ({ Adj := fun u v => adj u v = true } : Digraph (Fin V)) ∧
        (digraphOfArcMask V y).IsInArborescence r ∧ subsetWeight W y = d)
        (fun _ => Classical.propDecidable _) Finset.univ) =
        Finset.univ.filter fun y : Fin (V * V) → Bool =>
          digraphOfArcMask V y ≤ ({ Adj := fun u v => adj u v = true } : Digraph (Fin V)) ∧
          (digraphOfArcMask V y).IsInArborescence r ∧ subsetWeight W y = d :=
      (@Finset.filter_congr_decidable _ Finset.univ _ _ (fun _ => Classical.propDecidable _)).symm
    rw [hsign, arbPolyMat_det_coeff_eq_count hV (ZMod p) adj W r d, hfc1]
    have hunit : (-1 : ZMod p) ^ (V - 1) ≠ 0 := pow_ne_zero _ (by simp)
    have hval0 : ∀ z : ZMod p, z.val ≠ 0 ↔ z ≠ 0 := fun z => by
      constructor
      · intro h hz; subst hz; simp at h
      · intro h hv; exact h (by rw [← ZMod.natCast_zmod_val z, hv]; simp)
    rw [hval0, mul_ne_zero_iff, and_iff_right hunit, ne_eq, ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨y, hle, harb, hw⟩
    set d := subsetWeight W y
    have hpos : 0 < cnt d := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hle, harb, rfl⟩⟩
    have hsub : cnt d ≤ (Finset.univ.filter fun y : Fin (V * V) → Bool =>
        (digraphOfArcMask V y).IsInArborescence r).card :=
      Finset.card_le_card fun z hz => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.2.1⟩
    have hlt : cnt d < 2 ^ (V * (Nat.log2 V + 1) + 1) := by
      have hfc2 : (Finset.univ.filter fun y : Fin (V * V) → Bool =>
          (digraphOfArcMask V y).IsInArborescence r) =
          @Finset.filter _ (fun y : Fin (V * V) → Bool =>
            (digraphOfArcMask V y).IsInArborescence r)
            (fun _ => Classical.propDecidable _) Finset.univ :=
        @Finset.filter_congr_decidable _ Finset.univ _ _ (fun _ => Classical.propDecidable _)
      exact lt_of_le_of_lt hsub (hfc2 ▸ card_isInArborescence_lt_two_pow hV r)
    obtain ⟨p, hp, _, hp_le, hndvd⟩ := exists_prime_not_dvd_of_lt_two_pow (D := 0) hpos hlt
    exact ⟨p, hp_le, hp, d, hw, (hcoeff_ne p hp d).mpr hndvd⟩
  · rintro ⟨p, _, hp, d, hd_le, hnz⟩
    have hndvd : ¬ p ∣ cnt d := (hcoeff_ne p hp d).mp hnz
    have hpos : 0 < cnt d := by
      by_contra h0; have heq : cnt d = 0 := by omega
      exact hndvd (heq ▸ dvd_zero p)
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    have hmf := (Finset.mem_filter.mp hy).2
    exact ⟨y, hmf.1, hmf.2.1, hmf.2.2 ▸ hd_le⟩

/-- Exact characterization of bitstrings in the range of `encWeightedQuery (encWeightedDigraph cW)`:
a bitstring `w` of length `L` encodes a valid `WeightedQuery` iff `1 ≤ V`, `L = arbQueryLen cW V`,
and the first `V` bits are one-hot (`∑ r : Fin V, (w[r]).toNat = 1`). -/
theorem decodeWeightedDigraphQuery (cW : ℕ) (w : List Bool) :
    let V := strictMonoFloor (arbQLen0 cW) w.length
    (∃ q : WeightedQuery (WeightedDigraphInst cW) (encWeightedDigraph cW)
        (arbMFn cW) (arbBFn cW) (arbBFn cW),
      encWeightedQuery (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW) (arbBFn cW)
        (arbMFn_mono cW) (arbBFn_mono cW) (arbBFn_mono cW) q = w) ↔
    1 ≤ V ∧ w.length = arbQueryLen cW V ∧
      (∑ r : Fin V, (w[r.val]'(by
        have h1 : V ≤ arbInstLen cW V := by dsimp only [arbInstLen]; omega
        have h2 : arbInstLen cW V ≤ arbQueryLen cW V := by dsimp only [arbQueryLen]; omega
        have h3 : arbQLen0 cW V ≤ w.length :=
          (strictMonoFloor_spec (arbQLen0_strictMono cW) (arbQLen0_zero cW) w.length).2.1
        have hVpos : 0 < V := lt_of_le_of_lt (Nat.zero_le _) r.isLt
        rw [arbQLen0_of_pos cW hVpos] at h3; omega)).toNat) = 1 := by
  intro V
  constructor
  · rintro ⟨q, rfl⟩
    have hlen : (encWeightedQuery (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW) (arbBFn cW)
        (arbMFn_mono cW) (arbBFn_mono cW) (arbBFn_mono cW) q).length = arbQueryLen cW q.inst.V := by
      change (encWeightedQueryFun (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW) (arbBFn cW)
        q).length = _
      rw [length_encWeightedQueryFun]
      have h1 : (encWeightedDigraph cW q.inst).length = arbInstLen cW q.inst.V :=
        length_encWeightedDigraphFun cW q.inst
      have hV' := arbVFn_enc_eq cW q.inst
      dsimp only [arbQueryLen, arbMFn, arbBFn, arbBInFn]; rw [hV', h1]
    have hVeq : V = q.inst.V := by
      dsimp only [V]; rw [hlen, ← arbQLen0_of_pos cW q.inst.hV]
      exact strictMonoFloor_self (arbQLen0_strictMono cW) (arbQLen0_zero cW) q.inst.V
    have hVge1 : 1 ≤ V := by rw [hVeq]; exact q.inst.hV
    have hlenV : (encWeightedQuery (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW) (arbBFn cW)
        (arbMFn_mono cW) (arbBFn_mono cW) (arbBFn_mono cW) q).length = arbQueryLen cW V := by
      rw [hVeq]; exact hlen
    refine ⟨hVge1, hlenV, ?_⟩
    have hbit : ∀ r : Fin V,
        (encWeightedQuery (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW) (arbBFn cW)
          (arbMFn_mono cW) (arbBFn_mono cW) (arbBFn_mono cW) q)[r.val]'(by
            rw [hlenV]; dsimp only [arbQueryLen, arbInstLen]; omega) =
        decide (r.val = q.inst.root.val) := by
      intro r
      have hrV : r.val < q.inst.V := by rw [← hVeq]; exact r.isLt
      have hlt_inst : r.val < (encWeightedDigraph cW q.inst).length := by
        change r.val < (encWeightedDigraphFun cW q.inst).length
        rw [length_encWeightedDigraphFun]; dsimp only [arbInstLen]; omega
      have hlt_q : r.val < (encWeightedQuery (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW)
          (arbBFn cW) (arbMFn_mono cW) (arbBFn_mono cW) (arbBFn_mono cW) q).length := by
        rw [hlenV]; dsimp only [arbQueryLen, arbInstLen]; omega
      have hg := List.getElem?_eq_getElem hlt_q
      change (encWeightedQueryFun _ _ _ _ q)[r.val]? = _ at hg
      rw [getElem?_encWeightedQueryFun] at hg
      simp only [hlt_inst, ↓reduceDIte, Option.some.injEq] at hg
      have hg2 := List.getElem?_eq_getElem hlt_inst
      change (encWeightedDigraphFun cW q.inst)[r.val]? = _ at hg2
      rw [getElem?_encWeightedDigraphFun] at hg2
      simp only [hrV, ↓reduceDIte, Option.some.injEq] at hg2
      exact hg.symm.trans hg2.symm
    let rootV : Fin V := ⟨q.inst.root.val, by rw [hVeq]; exact q.inst.root.isLt⟩
    have hsum : ∀ r : Fin V, (if r = rootV then 1 else 0) =
        ((encWeightedQuery (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW) (arbBFn cW)
          (arbMFn_mono cW) (arbBFn_mono cW) (arbBFn_mono cW) q)[r.val]'(by
            rw [hlenV]; dsimp only [arbQueryLen, arbInstLen]; omega)).toNat := by
      intro r; rw [hbit r]
      by_cases hr : r.val = q.inst.root.val
      · have hfin : r = rootV := Fin.ext hr
        simp [hfin, rootV]
      · have hfin : r ≠ rootV := fun h => hr (congrArg Fin.val h)
        simp [hr, hfin]
    simp_rw [← hsum]
    simp
  · rintro ⟨hV, hlen, hsum⟩
    have hV_le_len : V ≤ w.length := by rw [hlen]; dsimp only [arbQueryLen, arbInstLen]; omega
    have h1 : 0 < (Finset.univ.filter fun r : Fin V => w[r.val]'(by omega) = true).card := by
      have hsc : (Finset.univ.filter fun r : Fin V => w[r.val]'(by omega) = true).card =
          ∑ r : Fin V, (w[r.val]'(by omega)).toNat := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun r _ => by cases w[r.val]'(by omega) <;> rfl
      omega
    obtain ⟨r0, hr0⟩ := Finset.card_pos.mp h1
    have hr0_true : w[r0.val]'(by omega) = true := (Finset.mem_filter.mp hr0).2
    have hr0_uniq : ∀ r : Fin V, w[r.val]'(by omega) = true → r = r0 := by
      intro r hr
      by_contra hne
      have hcard2 : 2 ≤ (Finset.univ.filter fun r : Fin V => w[r.val]'(by omega) = true).card := by
        have hsub : ({r, r0} : Finset (Fin V)) ⊆
            Finset.univ.filter fun r : Fin V => w[r.val]'(by omega) = true := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;>
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at h2; exact h2
      have hsc : (Finset.univ.filter fun r : Fin V => w[r.val]'(by omega) = true).card =
          ∑ r : Fin V, (w[r.val]'(by omega)).toNat := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun r _ => by cases w[r.val]'(by omega) <;> rfl
      omega
    let readNat (off b : ℕ) : ℕ :=
      ∑ i ∈ Finset.range b, if h : off + i < w.length then if w[off + i]'h then 2 ^ i else 0 else 0
    have hread_lt : ∀ off b, readNat off b < 2 ^ b := fun off b => by
      induction b with
      | zero => simp [readNat]
      | succ b ih =>
        dsimp only [readNat] at ih ⊢
        rw [Finset.sum_range_succ, pow_succ]
        split_ifs <;> omega
    have hread_tb : ∀ off b i (hi : i < b) (hb : off + b ≤ w.length),
        Nat.testBit (readNat off b) i = w[off + i]'(by omega) := fun off b i hi hb => by
      have heq : readNat off b = readCatNat (fun p : Fin w.length => w[p.val]'p.isLt) off b := rfl
      rw [heq]
      exact testBit_readCatNat (fun p : Fin w.length => w[p.val]'p.isLt) off b i hi hb
    let bIn := arbInBits cW V
    let bW := srchBFn (V * V) bIn
    let nInst := arbInstLen cW V
    let inst : WeightedDigraphInst cW :=
      { V := V
        hV := hV
        root := r0
        adj := fun u v => w[V + u.val * V + v.val]'(by
          have h1 : (u.val + 1) * V ≤ V * V := Nat.mul_le_mul_right V u.isLt
          have h2v : v.val < V := v.isLt
          rw [Nat.add_mul, one_mul] at h1
          rw [hlen]; dsimp only [arbQueryLen, arbInstLen]; omega)
        wIn := fun u v => readNat (V + V * V + (u.val * V + v.val) * bIn) bIn
        hwIn := fun u v => hread_lt _ _ }
    have hinstLen : (encWeightedDigraph cW inst).length = nInst :=
      length_encWeightedDigraphFun cW inst
    have hVinst : arbVFn cW (encWeightedDigraph cW inst).length = V := arbVFn_enc_eq cW inst
    have hMinst : arbMFn cW (encWeightedDigraph cW inst).length = V * V := by
      unfold arbMFn; rw [hVinst]
    have hBinst : arbBFn cW (encWeightedDigraph cW inst).length = bW := by
      unfold arbBFn arbMFn arbBInFn; rw [hVinst]
    let q : WeightedQuery (WeightedDigraphInst cW) (encWeightedDigraph cW)
        (arbMFn cW) (arbBFn cW) (arbBFn cW) :=
      { inst := inst
        weights := fun e => readNat (nInst + e.val * bW) bW
        threshold := readNat (nInst + (V * V) * bW) bW
        weights_lt := fun e => by rw [hBinst]; exact hread_lt _ _
        threshold_lt := by rw [hBinst]; exact hread_lt _ _ }
    refine ⟨q, List.ext_getElem ?_ fun i h1 h2 => ?_⟩
    · change (encWeightedQueryFun _ _ _ _ q).length = w.length
      rw [length_encWeightedQueryFun]
      dsimp only [q]
      rw [hMinst, hBinst, hinstLen, hlen]; rfl
    · have hg := List.getElem?_eq_getElem h1
      change (encWeightedQueryFun _ _ _ _ q)[i]? = _ at hg
      rw [getElem?_encWeightedQueryFun] at hg
      by_cases hi1 : i < (encWeightedDigraph cW q.inst).length
      · simp only [hi1, ↓reduceDIte, Option.some.injEq] at hg
        have hi1' : i < nInst := by dsimp only [q] at hi1; rwa [hinstLen] at hi1
        have hg2 := List.getElem?_eq_getElem hi1
        change (encWeightedDigraphFun cW inst)[i]? = _ at hg2
        rw [getElem?_encWeightedDigraphFun] at hg2
        dsimp only [inst] at hg2
        rw [← hg]
        by_cases ha : i < V
        · simp only [ha, ↓reduceDIte, Option.some.injEq] at hg2
          rw [← hg2]
          by_cases hwi : w[i]'h2 = true
          · have hr : i = r0.val := congrArg Fin.val (hr0_uniq ⟨i, ha⟩ hwi)
            simp [hr, hr0_true]
          · have hne : i ≠ r0.val := fun heq => hwi (by simpa [heq] using hr0_true)
            simp [hne, Bool.eq_false_iff.mpr hwi]
        · simp only [ha, ↓reduceDIte] at hg2
          by_cases hb : i < V + V * V
          · simp only [hb, ↓reduceDIte, Option.some.injEq] at hg2
            rw [← hg2]
            congr 1
            have hdm := Nat.div_add_mod (i - V) V
            rw [mul_comm] at hdm; omega
          · simp only [hb, ↓reduceDIte] at hg2
            have hc : i < V + V * V + V * V * arbInBits cW V := hi1'
            have hb0 : 0 < arbInBits cW V := by
              by_contra h0; have : arbInBits cW V = 0 := by omega
              rw [this, mul_zero, add_zero] at hc; omega
            simp only [hc, hb0, ↓reduceDIte, Option.some.injEq] at hg2
            rw [← hg2]; dsimp only [WeightedDigraphInst.arcWeight]
            have hrel_lt : i - (V + V * V) < V * V * bIn := by
              change i - (V + V * V) < V * V * arbInBits cW V; omega
            let rel := i - (V + V * V)
            have he_lt : rel / bIn < V * V :=
              Nat.div_lt_of_lt_mul (mul_comm (V * V) bIn ▸ hrel_lt)
            have hdu : (rel / bIn) / V * V + (rel / bIn) % V = rel / bIn := by
              rw [mul_comm]; exact Nat.div_add_mod (rel / bIn) V
            have hrb_le : V + V * V + rel / bIn * bIn + bIn ≤ w.length := by
              have hle1 : (rel / bIn + 1) * bIn ≤ V * V * bIn := Nat.mul_le_mul_right _ he_lt
              rw [Nat.add_mul, one_mul] at hle1
              rw [hlen]; dsimp only [arbQueryLen, arbInstLen, bIn] at hle1 ⊢; omega
            change Nat.testBit (readNat (V + V * V + ((rel / bIn) / V * V + (rel / bIn) % V) * bIn)
              bIn) (rel % bIn) = w[i]'h2
            rw [hdu, hread_tb _ bIn (rel % bIn) (Nat.mod_lt _ hb0) hrb_le]
            congr 1
            have hdm := Nat.div_add_mod rel bIn
            rw [mul_comm] at hdm; dsimp only [rel] at hdm ⊢; omega
      · simp only [hi1, ↓reduceDIte] at hg
        by_cases hi2 : i < (encWeightedDigraph cW q.inst).length +
            arbMFn cW (encWeightedDigraph cW q.inst).length *
              arbBFn cW (encWeightedDigraph cW q.inst).length
        · have hbW0 : 0 < arbBFn cW (encWeightedDigraph cW q.inst).length := by
            dsimp only [q]; rw [hBinst]; dsimp only [bW, srchBFn_eq]; omega
          simp only [hi2, hbW0, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hg
          rw [← hg]; dsimp only [q] at hi1 hi2 ⊢
          rw [hinstLen] at hi1
          rw [hMinst, hBinst, hinstLen] at hi2
          have hbW0' : 0 < bW := by dsimp only [bW, srchBFn_eq]; omega
          let rel := i - nInst
          have hrel_lt : rel < V * V * bW := by dsimp only [rel]; omega
          have he_lt : rel / bW < V * V :=
            Nat.div_lt_of_lt_mul (mul_comm (V * V) bW ▸ hrel_lt)
          have hrb_le : nInst + rel / bW * bW + bW ≤ w.length := by
            have hle1 : (rel / bW + 1) * bW ≤ V * V * bW := Nat.mul_le_mul_right _ he_lt
            rw [Nat.add_mul, one_mul] at hle1
            rw [hlen]; dsimp only [arbQueryLen, nInst, bW, bIn] at hle1 ⊢; omega
          have hgoal : Nat.testBit (readNat (nInst +
                (i - (encWeightedDigraph cW inst).length) /
                  arbBFn cW (encWeightedDigraph cW inst).length * bW) bW)
                ((i - (encWeightedDigraph cW inst).length) %
                  arbBFn cW (encWeightedDigraph cW inst).length) =
              Nat.testBit (readNat (nInst + rel / bW * bW) bW) (rel % bW) := by
            rw [hBinst, hinstLen]
          rw [hgoal, hread_tb _ bW (rel % bW) (Nat.mod_lt _ hbW0') hrb_le]
          congr 1
          have hdm := Nat.div_add_mod rel bW
          rw [mul_comm] at hdm; dsimp only [rel] at hdm ⊢; omega
        · have hi3 : i < (encWeightedDigraph cW q.inst).length +
              arbMFn cW (encWeightedDigraph cW q.inst).length *
                arbBFn cW (encWeightedDigraph cW q.inst).length +
              arbBFn cW (encWeightedDigraph cW q.inst).length := by
            dsimp only [q]; rw [hMinst, hBinst, hinstLen]; rw [hlen] at h2; exact h2
          simp only [hi2, hi3, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hg
          rw [← hg]; dsimp only [q] at hi1 hi2 ⊢
          rw [hMinst, hBinst, hinstLen] at hi2
          have hbit_lt : i - nInst - V * V * bW < bW := by
            rw [hlen] at h2; dsimp only [arbQueryLen, nInst, bW, bIn] at h2 hi2 ⊢; omega
          have hrb_le : nInst + V * V * bW + bW ≤ w.length := by
            rw [hlen]; dsimp only [arbQueryLen, nInst, bW, bIn]; omega
          have hgoal : Nat.testBit (readNat (nInst + V * V * bW) bW)
                (i - (encWeightedDigraph cW inst).length -
                  arbMFn cW (encWeightedDigraph cW inst).length *
                    arbBFn cW (encWeightedDigraph cW inst).length) =
              Nat.testBit (readNat (nInst + V * V * bW) bW) (i - nInst - V * V * bW) := by
            rw [hMinst, hBinst, hinstLen]
          rw [hgoal, hread_tb _ bW (i - nInst - V * V * bW) hbit_lt hrb_le]
          congr 1; omega

end ArbMatrixTree

end Papers.arxiv_2512_09374
