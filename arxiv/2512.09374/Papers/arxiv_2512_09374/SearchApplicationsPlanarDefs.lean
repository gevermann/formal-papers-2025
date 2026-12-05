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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Weighted Planar Perfect Matching & Red-Blue Exact Matching Instances and Pfaffian Bridge

Formalizes the polynomially weighted genus-zero planar graph instances (`WeightedPlanarInst cW`
and `WeightedPlanarRedBlueInst cW`), their strictly-length-monotone fixed-width binary encodings
(`encWeightedPlanar cW`, `encWeightedPlanarRB cW`), logspace `InputWeightSpec`s, fixed-cardinality
witness relations (`PlanarMatchRel cW`, `PlanarRedBlueRel cW`), and the Kasteleyn–Pfaffian
small-prime polynomial detection criterion supporting Corollary `cor:srchalgos` (Parts 1 & 2).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity Cslib.Complexity.Graph Polynomial Matrix TauCeti

/-! ### 1. Monotone Parameter Functions and Weighted Planar Graph Instances -/

section PlanarParams

/-- Vertex count `2 * m` for a `2 * m`-vertex planar matching instance. -/
@[expose] def planarV (m : ℕ) : ℕ := 2 * m

/-- Simple-graph edge capacity `4 * m * m` for a `2 * m`-vertex simple graph. -/
@[expose] def planarEcap (m : ℕ) : ℕ := 4 * m * m

/-- Bit width of input edge weights with polynomial bound parameter `cW`. -/
@[expose] def planarInBits (cW m : ℕ) : ℕ := cW * (Nat.log2 (m + 1) + 1)

theorem planarV_eq (m : ℕ) : planarV m = 2 * m := rfl
theorem planarEcap_eq (m : ℕ) : planarEcap m = 4 * m * m := rfl
theorem planarInBits_eq (cW m : ℕ) :
    planarInBits cW m = cW * (Nat.log2 (m + 1) + 1) := rfl

theorem planarInBits_mono (cW : ℕ) : Monotone (planarInBits cW) := fun _ _ h =>
  Nat.mul_le_mul_left cW (Nat.add_le_add_right (ComputableInSpace.nat_log2_mono (by omega)) 1)

/-- Base instance bitstring length for `WeightedPlanarInst cW` (`edgePres`, `u`, `v`, `faceNext`,
and `wIn`). -/
@[expose] def planarInstLen (cW m : ℕ) : ℕ :=
  let V := planarV m
  let Ecap := planarEcap m
  let D := kasD Ecap
  Ecap + Ecap * V + Ecap * V + D * D + Ecap * planarInBits cW m

/-- Instance bitstring length for `WeightedPlanarRedBlueInst cW` (base + `isRed` + one-hot `kRed`).
-/
@[expose] def planarRBInstLen (cW m : ℕ) : ℕ :=
  planarInstLen cW m + planarEcap m + (m + 1)

/-- Parameterized instance length (`isRB = false` for Part 1, `true` for Part 2). -/
@[expose] def planarGenInstLen (cW : ℕ) (isRB : Bool) (m : ℕ) : ℕ :=
  if isRB then planarRBInstLen cW m else planarInstLen cW m

theorem planarInstLen_eq (cW m : ℕ) :
    planarInstLen cW m =
      let V := planarV m; let Ecap := planarEcap m; let D := kasD Ecap
      Ecap + Ecap * V + Ecap * V + D * D + Ecap * planarInBits cW m := rfl

theorem planarRBInstLen_eq (cW m : ℕ) :
    planarRBInstLen cW m = planarInstLen cW m + planarEcap m + (m + 1) := rfl

theorem planarGenInstLen_eq (cW : ℕ) (isRB : Bool) (m : ℕ) :
    planarGenInstLen cW isRB m = if isRB then planarRBInstLen cW m else planarInstLen cW m := rfl

/-- Zero-anchored strictly monotone instance length (`0` at `m = 0`, else `planarGenInstLen`). -/
@[expose] def planarGenInstLen0 (cW : ℕ) (isRB : Bool) (m : ℕ) : ℕ :=
  if m = 0 then 0 else planarGenInstLen cW isRB m

theorem planarInstLen_strictMono (cW : ℕ) : StrictMono (planarInstLen cW) := by
  intro a b hab
  unfold planarInstLen planarV planarEcap; dsimp only [kasD_eq]
  have h1 : a * a < b * b := by nlinarith
  have h2 : 4 * a * a < 4 * b * b := by nlinarith
  have h3 : (4 * a * a) * (2 * a) ≤ (4 * b * b) * (2 * b) :=
    Nat.mul_le_mul h2.le (by omega)
  have h4 : (2 * (4 * a * a)) * (2 * (4 * a * a)) ≤ (2 * (4 * b * b)) * (2 * (4 * b * b)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h5 : (4 * a * a) * planarInBits cW a ≤ (4 * b * b) * planarInBits cW b :=
    Nat.mul_le_mul h2.le (planarInBits_mono cW hab.le)
  linarith

theorem planarGenInstLen0_zero (cW : ℕ) (isRB : Bool) : planarGenInstLen0 cW isRB 0 = 0 := rfl

theorem planarGenInstLen0_of_pos (cW : ℕ) (isRB : Bool) {m : ℕ} (hm : 0 < m) :
    planarGenInstLen0 cW isRB m = planarGenInstLen cW isRB m := by
  simp [planarGenInstLen0, Nat.ne_of_gt hm]

theorem planarGenInstLen0_strictMono (cW : ℕ) (isRB : Bool) :
    StrictMono (planarGenInstLen0 cW isRB) := by
  intro a b hab
  have hb0 : b ≠ 0 := by omega
  by_cases ha0 : a = 0
  · subst ha0
    simp only [planarGenInstLen0, ↓reduceIte, hb0, planarGenInstLen, planarRBInstLen,
      planarInstLen, planarEcap]
    have hb4 : 0 < 4 * b * b := by nlinarith
    split_ifs <;> omega
  · simp only [planarGenInstLen0, ha0, hb0, ↓reduceIte, planarGenInstLen, planarRBInstLen]
    have h1 := planarInstLen_strictMono cW hab
    have h2 : planarEcap a ≤ planarEcap b := by unfold planarEcap; nlinarith
    split_ifs <;> omega

/-- Encoded bitstring length of a `WeightedQuery` on a `2 * m`-vertex planar instance (`m ≥ 1`). -/
@[expose] def planarQueryLen (cW : ℕ) (isRB : Bool) (m : ℕ) : ℕ :=
  let Ecap := planarEcap m
  let bW := srchBFn Ecap (planarInBits cW m)
  planarGenInstLen cW isRB m + Ecap * bW + bW

theorem planarQueryLen_eq (cW : ℕ) (isRB : Bool) (m : ℕ) :
    planarQueryLen cW isRB m =
      let Ecap := planarEcap m; let bW := srchBFn Ecap (planarInBits cW m)
      planarGenInstLen cW isRB m + Ecap * bW + bW := rfl

/-- Zero-anchored strictly monotone query length function. -/
@[expose] def planarQLen0 (cW : ℕ) (isRB : Bool) (m : ℕ) : ℕ :=
  if m = 0 then 0 else planarQueryLen cW isRB m

theorem planarQLen0_zero (cW : ℕ) (isRB : Bool) : planarQLen0 cW isRB 0 = 0 := rfl

theorem planarQLen0_of_pos (cW : ℕ) (isRB : Bool) {m : ℕ} (hm : 0 < m) :
    planarQLen0 cW isRB m = planarQueryLen cW isRB m := by
  simp [planarQLen0, Nat.ne_of_gt hm]

theorem planarQLen0_strictMono (cW : ℕ) (isRB : Bool) : StrictMono (planarQLen0 cW isRB) := by
  intro a b hab
  have hb0 : b ≠ 0 := by omega
  by_cases ha0 : a = 0
  · subst ha0
    simp only [planarQLen0, ↓reduceIte, hb0, planarQueryLen, planarGenInstLen, planarRBInstLen,
      planarInstLen, planarEcap]
    have hb4 : 0 < 4 * b * b := by nlinarith
    split_ifs <;> omega
  · simp only [planarQLen0, ha0, hb0, ↓reduceIte, planarQueryLen]
    have h1 : planarGenInstLen cW isRB a < planarGenInstLen cW isRB b := by
      have := planarGenInstLen0_strictMono cW isRB hab
      rwa [planarGenInstLen0_of_pos cW isRB (by omega),
        planarGenInstLen0_of_pos cW isRB (by omega)] at this
    have h2 : planarEcap a ≤ planarEcap b := by unfold planarEcap; nlinarith
    have h3 : srchBFn (planarEcap a) (planarInBits cW a) ≤
        srchBFn (planarEcap b) (planarInBits cW b) :=
      srchBFn_mono (fun _ _ h => by unfold planarEcap; nlinarith) (planarInBits_mono cW) hab.le
    have h4 := Nat.mul_le_mul h2 h3
    omega

/-- Half-vertex parameter `m` recovered from encoded instance length `n`. -/
@[expose] def planarHalfVFn (cW : ℕ) (isRB : Bool) (n : ℕ) : ℕ :=
  strictMonoFloor (planarGenInstLen0 cW isRB) n

/-- Witness bit-vector length `Ecap = 4 * m^2` recovered from encoded instance length `n`. -/
@[expose] def planarMFn (cW : ℕ) (isRB : Bool) (n : ℕ) : ℕ :=
  planarEcap (planarHalfVFn cW isRB n)

/-- Input edge-weight bit width recovered from encoded instance length `n`. -/
@[expose] def planarBInFn (cW : ℕ) (isRB : Bool) (n : ℕ) : ℕ :=
  planarInBits cW (planarHalfVFn cW isRB n)

/-- Fixed perfect-matching cardinality `m` recovered from encoded instance length `n`. -/
@[expose] def planarKFn (cW : ℕ) (isRB : Bool) (n : ℕ) : ℕ :=
  planarHalfVFn cW isRB n

/-- Query weight bit width `srchBFn Ecap bIn` as a function of encoded instance length `n`. -/
@[expose] def planarBFn (cW : ℕ) (isRB : Bool) (n : ℕ) : ℕ :=
  srchBFn (planarMFn cW isRB n) (planarBInFn cW isRB n)

theorem planarMFn_eq (cW : ℕ) (isRB : Bool) (n : ℕ) :
    planarMFn cW isRB n = planarEcap (planarHalfVFn cW isRB n) := rfl

theorem planarBInFn_eq (cW : ℕ) (isRB : Bool) (n : ℕ) :
    planarBInFn cW isRB n = planarInBits cW (planarHalfVFn cW isRB n) := rfl

theorem planarBFn_eq (cW : ℕ) (isRB : Bool) (n : ℕ) :
    planarBFn cW isRB n = srchBFn (planarMFn cW isRB n) (planarBInFn cW isRB n) := rfl

theorem planarHalfVFn_le (cW : ℕ) (isRB : Bool) (n : ℕ) : planarHalfVFn cW isRB n ≤ n :=
  strictMonoFloor_le (planarGenInstLen0_strictMono cW isRB) (planarGenInstLen0_zero cW isRB) n

theorem planarHalfVFn_mono (cW : ℕ) (isRB : Bool) : Monotone (planarHalfVFn cW isRB) :=
  strictMonoFloor_mono (planarGenInstLen0_strictMono cW isRB) (planarGenInstLen0_zero cW isRB)

theorem planarMFn_mono (cW : ℕ) (isRB : Bool) : Monotone (planarMFn cW isRB) := fun _ _ h => by
  unfold planarMFn planarEcap
  have := planarHalfVFn_mono cW isRB h
  nlinarith

theorem planarBInFn_mono (cW : ℕ) (isRB : Bool) : Monotone (planarBInFn cW isRB) := fun _ _ h =>
  planarInBits_mono cW (planarHalfVFn_mono cW isRB h)

theorem planarBFn_mono (cW : ℕ) (isRB : Bool) : Monotone (planarBFn cW isRB) :=
  srchBFn_mono (planarMFn_mono cW isRB) (planarBInFn_mono cW isRB)

theorem planarHalfVFn_instLen (cW : ℕ) (isRB : Bool) {m : ℕ} (hm : 1 ≤ m) :
    planarHalfVFn cW isRB (planarGenInstLen cW isRB m) = m := by
  unfold planarHalfVFn
  rw [← planarGenInstLen0_of_pos cW isRB hm]
  exact strictMonoFloor_self (planarGenInstLen0_strictMono cW isRB)
    (planarGenInstLen0_zero cW isRB) m

theorem budget_planarInBits (cW : ℕ) :
    ComputableInSpace (planarInBits cW) encNat encNat (fun m => (encNat m).length) := by
  have hid : ComputableInSpace (fun m : ℕ => m) encNat encNat (fun m => (encNat m).length) :=
    budget_id ⟨1, fun _ => by simp⟩
  exact (budget_natMul (budget_const (encB := encNat) cW)
    (budget_natSucc (budget_natLog2 (budget_natSucc hid)))).of_enc_eq fun _ => rfl

theorem budget_planarEcap :
    ComputableInSpace planarEcap encNat encNat (fun m => (encNat m).length) := by
  have hid : ComputableInSpace (fun m : ℕ => m) encNat encNat (fun m => (encNat m).length) :=
    budget_id ⟨1, fun _ => by simp⟩
  exact (budget_natMul (budget_natMul (budget_const (encB := encNat) 4) hid) hid).of_enc_eq
    fun _ => rfl

theorem budget_planarInstLen (cW : ℕ) :
    ComputableInSpace (planarInstLen cW) encNat encNat (fun m => (encNat m).length) := by
  have hid : ComputableInSpace (fun m : ℕ => m) encNat encNat (fun m => (encNat m).length) :=
    budget_id ⟨1, fun _ => by simp⟩
  have hV := budget_natMul (budget_const (encB := encNat) 2) hid
  have hE := budget_planarEcap
  have hD := budget_natMul (budget_const (encB := encNat) 2) hE
  have hEV := budget_natMul hE hV
  exact (budget_natAdd (budget_natAdd (budget_natAdd (budget_natAdd hE hEV) hEV)
    (budget_natMul hD hD)) (budget_natMul hE (budget_planarInBits cW))).of_enc_eq fun _ => rfl

theorem budget_planarGenInstLen (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (planarGenInstLen cW isRB) encNat encNat (fun m => (encNat m).length) := by
  cases isRB
  · exact (budget_planarInstLen cW).of_enc_eq fun _ => rfl
  · have hid : ComputableInSpace (fun m : ℕ => m) encNat encNat (fun m => (encNat m).length) :=
      budget_id ⟨1, fun _ => by simp⟩
    exact (budget_natAdd (budget_natAdd (budget_planarInstLen cW) budget_planarEcap)
      (budget_natSucc hid)).of_enc_eq fun _ => rfl

theorem budget_planarGenInstLen0 (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (planarGenInstLen0 cW isRB) encNat encNat (fun m => (encNat m).length) := by
  have hid : ComputableInSpace (fun m : ℕ => m) encNat encNat (fun m => (encNat m).length) :=
    budget_id ⟨1, fun _ => by simp⟩
  exact (budget_ite (budget_natIsZero hid) (budget_const (encB := encNat) 0)
    (budget_planarGenInstLen cW isRB)).of_enc_eq fun m => congrArg encNat <| by
      unfold planarGenInstLen0; simp only [decide_eq_true_eq]

theorem budget_planarHalfVFn (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (planarHalfVFn cW isRB) encNat encNat (fun n => (encNat n).length) :=
  budget_strictMonoFloor (budget_planarGenInstLen0 cW isRB)

theorem budget_planarMFn (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (planarMFn cW isRB) encNat encNat (fun n => (encNat n).length) :=
  (budget_comp_linear budget_planarEcap (budget_planarHalfVFn cW isRB)).of_enc_eq fun _ => rfl

theorem budget_planarBInFn (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (planarBInFn cW isRB) encNat encNat (fun n => (encNat n).length) :=
  (budget_comp_linear (budget_planarInBits cW) (budget_planarHalfVFn cW isRB)).of_enc_eq
    fun _ => rfl

theorem budget_planarKFn (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (planarKFn cW isRB) encNat encNat (fun n => (encNat n).length) :=
  budget_planarHalfVFn cW isRB

theorem budget_planarQueryLen (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (planarQueryLen cW isRB) encNat encNat (fun m => (encNat m).length) := by
  have hE := budget_planarEcap
  have hbIdx := budget_natSucc (budget_natLog2 (budget_natSucc hE))
  have hbCat := budget_natSucc hbIdx
  have hbShift := budget_natSucc (budget_natAdd hbCat hbIdx)
  have heHi := budget_natAdd (budget_natAdd hbIdx (budget_planarInBits cW)) hbShift
  have hbW := budget_natSucc heHi
  exact (budget_natAdd (budget_natAdd (budget_planarGenInstLen cW isRB)
    (budget_natMul hE hbW)) hbW).of_enc_eq fun _ => rfl

theorem budget_planarQLen0 (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (planarQLen0 cW isRB) encNat encNat (fun m => (encNat m).length) := by
  have hid : ComputableInSpace (fun m : ℕ => m) encNat encNat (fun m => (encNat m).length) :=
    budget_id ⟨1, fun _ => by simp⟩
  exact (budget_ite (budget_natIsZero hid) (budget_const (encB := encNat) 0)
    (budget_planarQueryLen cW isRB)).of_enc_eq fun m => congrArg encNat <| by
      unfold planarQLen0; simp only [decide_eq_true_eq]

/-- Any `SimplePlanarGraph m` has at most `planarEcap m = 4 * m * m` edges. -/
theorem SimplePlanarGraph.edges_length_le_ecap {m : ℕ} (P : SimplePlanarGraph m) :
    P.graph.edges.length ≤ planarEcap m := by
  let f : Fin P.graph.edges.length → Fin (2 * m) × Fin (2 * m) := fun i =>
    (⟨(P.graph.edges[i]).1, (P.endpoints_lt i).1⟩, ⟨(P.graph.edges[i]).2, (P.endpoints_lt i).2⟩)
  have hinj : Function.Injective f := fun i j h => by
    have h1 := congrArg (fun p => p.1.val) h
    have h2 := congrArg (fun p => p.2.val) h
    dsimp only [f] at h1 h2
    exact P.no_parallel i j (by rw [h1, h2])
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin, Fintype.card_prod] at hc
  unfold planarEcap; nlinarith

/-- Polynomially weighted genus-zero planar graph instance on `2 * m` vertices (`m ≥ 1`). -/
structure WeightedPlanarInst (cW : ℕ) where
  /-- Half-vertex parameter (`2 * m` total vertices). -/
  m : ℕ
  hm : 1 ≤ m
  /-- Underlying simple planar graph with combinatorial rotation system. -/
  P : SimplePlanarGraph m
  /-- Nonnegative integer weight assigned to each edge. -/
  wIn : Fin P.graph.edges.length → ℕ
  hwIn : ∀ e, wIn e < 2 ^ planarInBits cW m

/-- Polynomially weighted red-blue colored genus-zero planar graph instance on `2 * m` vertices
with target red-edge count `kRed : Fin (m + 1)`. -/
structure WeightedPlanarRedBlueInst (cW : ℕ) where
  /-- Underlying weighted simple planar graph instance. -/
  base : WeightedPlanarInst cW
  /-- Boolean indicator marking red edges. -/
  isRed : Fin base.P.graph.edges.length → Bool
  /-- Target count of red edges in the exact perfect matching. -/
  kRed : Fin (base.m + 1)

/-- Padded edge-weight function `Fin (planarEcap inst.m) → ℕ` (`0` beyond `edges.length`). -/
@[expose] def WeightedPlanarInst.padWeight {cW : ℕ} (inst : WeightedPlanarInst cW)
    (e : Fin (planarEcap inst.m)) : ℕ :=
  if h : e.val < inst.P.graph.edges.length then inst.wIn ⟨e.val, h⟩ else 0

theorem WeightedPlanarInst.padWeight_lt {cW : ℕ} (inst : WeightedPlanarInst cW)
    (e : Fin (planarEcap inst.m)) : inst.padWeight e < 2 ^ planarInBits cW inst.m := by
  unfold padWeight; split_ifs with h
  · exact inst.hwIn ⟨e.val, h⟩
  · exact Nat.two_pow_pos _

/-- Fixed-width binary encoding of `WeightedPlanarInst cW`. -/
@[expose] def encWeightedPlanarFun (cW : ℕ) (inst : WeightedPlanarInst cW) : List Bool :=
  let m := inst.m
  let V := planarV m
  let Ecap := planarEcap m
  let D := kasD Ecap
  let bIn := planarInBits cW m
  let E := inst.P.graph.edges.length
  List.ofFn (fun e : Fin Ecap => decide (e.val < E)) ++
  List.ofFn (fun idx : Fin (Ecap * V) =>
    let e := idx.val / V; let u := idx.val % V
    if h : e < E then decide ((inst.P.graph.edges[e]'h).1 = u) else false) ++
  List.ofFn (fun idx : Fin (Ecap * V) =>
    let e := idx.val / V; let v := idx.val % V
    if h : e < E then decide ((inst.P.graph.edges[e]'h).2 = v) else false) ++
  List.ofFn (fun idx : Fin (D * D) =>
    let d := idx.val / D; let d' := idx.val % D
    decide (∃ hd : d < 2 * E, (inst.P.rot.faceNext (dartOfIdx hd)).index = d')) ++
  (List.ofFn fun e : Fin Ecap => encFixedBits bIn (inst.padWeight e)).flatten

/-- Fixed-width binary encoding of `WeightedPlanarRedBlueInst cW`. -/
@[expose] def encWeightedPlanarRBFun (cW : ℕ) (inst : WeightedPlanarRedBlueInst cW) : List Bool :=
  let m := inst.base.m
  let Ecap := planarEcap m
  let E := inst.base.P.graph.edges.length
  encWeightedPlanarFun cW inst.base ++
  List.ofFn (fun e : Fin Ecap => if h : e.val < E then inst.isRed ⟨e.val, h⟩ else false) ++
  List.ofFn (fun r : Fin (m + 1) => decide (r = inst.kRed))

theorem encWeightedPlanarRBFun_eq (cW : ℕ) (inst : WeightedPlanarRedBlueInst cW) :
    encWeightedPlanarRBFun cW inst =
      let m := inst.base.m; let Ecap := planarEcap m; let E := inst.base.P.graph.edges.length
      encWeightedPlanarFun cW inst.base ++
        List.ofFn (fun e : Fin Ecap => if h : e.val < E then inst.isRed ⟨e.val, h⟩ else false) ++
        List.ofFn (fun r : Fin (m + 1) => decide (r = inst.kRed)) := rfl

private theorem length_flatten_fixedBits {k b : ℕ} (f : Fin k → ℕ) :
    ((List.ofFn fun e : Fin k => encFixedBits b (f e)).flatten).length = k * b := by
  simp only [List.length_flatten, List.map_ofFn, Function.comp_def, length_encFixedBits]
  rw [show (List.ofFn fun _ : Fin k => b) = List.replicate k b by
    refine List.ext_getElem (by simp) fun _ _ _ => by simp]
  simp [List.sum_replicate, smul_eq_mul]

private theorem getElem?_flatten_fixedBits' {k b : ℕ} (hb : 0 < b) (f : Fin k → ℕ) {idx : ℕ}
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

theorem length_encWeightedPlanarFun (cW : ℕ) (inst : WeightedPlanarInst cW) :
    (encWeightedPlanarFun cW inst).length = planarInstLen cW inst.m := by
  unfold encWeightedPlanarFun planarInstLen
  simp only [List.length_append, List.length_ofFn, length_flatten_fixedBits]

theorem length_encWeightedPlanarRBFun (cW : ℕ) (inst : WeightedPlanarRedBlueInst cW) :
    (encWeightedPlanarRBFun cW inst).length = planarRBInstLen cW inst.base.m := by
  unfold encWeightedPlanarRBFun planarRBInstLen
  simp only [List.length_append, List.length_ofFn, length_encWeightedPlanarFun]

/-- Exact bit-lookup characterization of `encWeightedPlanarFun`. -/
theorem getElem?_encWeightedPlanarFun (cW : ℕ) (inst : WeightedPlanarInst cW) (pos : ℕ) :
    let m := inst.m; let V := planarV m; let Ecap := planarEcap m; let D := kasD Ecap
    let bIn := planarInBits cW m; let E := inst.P.graph.edges.length
    (encWeightedPlanarFun cW inst)[pos]? =
      if pos < Ecap then some (decide (pos < E))
      else if pos < Ecap + Ecap * V then
        let rel := pos - Ecap
        some (if h : rel / V < E then decide ((inst.P.graph.edges[rel / V]'h).1 = rel % V)
          else false)
      else if pos < Ecap + Ecap * V + Ecap * V then
        let rel := pos - (Ecap + Ecap * V)
        some (if h : rel / V < E then decide ((inst.P.graph.edges[rel / V]'h).2 = rel % V)
          else false)
      else if h4 : pos < Ecap + Ecap * V + Ecap * V + D * D then
        let rel := pos - (Ecap + Ecap * V + Ecap * V)
        some (decide (∃ hd : rel / D < 2 * E,
          (inst.P.rot.faceNext (dartOfIdx hd)).index = rel % D))
      else if h5 : pos < planarInstLen cW m then
        if _ : 0 < bIn then
          let rel := pos - (Ecap + Ecap * V + Ecap * V + D * D)
          some (Nat.testBit (inst.padWeight ⟨rel / bIn, Nat.div_lt_of_lt_mul (by
            have h5' : pos < Ecap + Ecap * V + Ecap * V + D * D + Ecap * bIn := h5
            have hrel : pos - (Ecap + Ecap * V + Ecap * V + D * D) < Ecap * bIn := by omega
            change pos - (Ecap + Ecap * V + Ecap * V + D * D) < bIn * Ecap
            rw [mul_comm bIn Ecap]; exact hrel)⟩) (rel % bIn))
        else none
      else none := by
  intro m V Ecap D bIn E
  let l1 := List.ofFn (fun e : Fin Ecap => decide (e.val < E))
  let l2 := List.ofFn (fun idx : Fin (Ecap * V) =>
    if h : idx.val / V < E then decide ((inst.P.graph.edges[idx.val / V]'h).1 = idx.val % V)
    else false)
  let l3 := List.ofFn (fun idx : Fin (Ecap * V) =>
    if h : idx.val / V < E then decide ((inst.P.graph.edges[idx.val / V]'h).2 = idx.val % V)
    else false)
  let l4 := List.ofFn (fun idx : Fin (D * D) =>
    decide (∃ hd : idx.val / D < 2 * E, (inst.P.rot.faceNext (dartOfIdx hd)).index = idx.val % D))
  let l5 := (List.ofFn fun e : Fin Ecap => encFixedBits bIn (inst.padWeight e)).flatten
  change (l1 ++ l2 ++ l3 ++ l4 ++ l5)[pos]? = _
  have hl1 : l1.length = Ecap := by simp [l1]
  have hl2 : l2.length = Ecap * V := by simp [l2]
  have hl3 : l3.length = Ecap * V := by simp [l3]
  have hl4 : l4.length = D * D := by simp [l4]
  have hl5 : l5.length = Ecap * bIn := length_flatten_fixedBits _
  by_cases h1 : pos < Ecap
  · simp only [h1, ↓reduceIte]
    rw [List.getElem?_append_left (by simp only [List.length_append, hl1, hl2, hl3, hl4]; omega),
      List.getElem?_append_left (by simp only [List.length_append, hl1, hl2, hl3]; omega),
      List.getElem?_append_left (by simp only [List.length_append, hl1, hl2]; omega),
      List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
    simp [l1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : pos < Ecap + Ecap * V
    · simp only [h2, ↓reduceIte]
      rw [List.getElem?_append_left (by simp only [List.length_append, hl1, hl2, hl3, hl4]; omega),
        List.getElem?_append_left (by simp only [List.length_append, hl1, hl2, hl3]; omega),
        List.getElem?_append_left (by simp only [List.length_append, hl1, hl2]; omega),
        List.getElem?_append_right (by omega), hl1, List.getElem?_eq_getElem (by omega)]
      simp [l2]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : pos < Ecap + Ecap * V + Ecap * V
      · simp only [h3, ↓reduceIte]
        rw [List.getElem?_append_left
            (by simp only [List.length_append, hl1, hl2, hl3, hl4]; omega),
          List.getElem?_append_left (by simp only [List.length_append, hl1, hl2, hl3]; omega),
          List.getElem?_append_right (by simp only [List.length_append, hl1, hl2]; omega),
          List.length_append, hl1, hl2, List.getElem?_eq_getElem (by omega)]
        simp [l3]
      · simp only [h3, ↓reduceIte]
        by_cases h4 : pos < Ecap + Ecap * V + Ecap * V + D * D
        · simp only [h4, ↓reduceDIte]
          rw [List.getElem?_append_left
              (by simp only [List.length_append, hl1, hl2, hl3, hl4]; omega),
            List.getElem?_append_right (by simp only [List.length_append, hl1, hl2, hl3]; omega),
            List.length_append, List.length_append, hl1, hl2, hl3,
            List.getElem?_eq_getElem (by omega)]
          simp [l4]
        · simp only [h4, ↓reduceDIte]
          rw [List.getElem?_append_right
              (by simp only [List.length_append, hl1, hl2, hl3, hl4]; omega),
            List.length_append, List.length_append, List.length_append, hl1, hl2, hl3, hl4]
          by_cases h5 : pos < planarInstLen cW m
          · simp only [h5, ↓reduceDIte]
            have h5' : pos < Ecap + Ecap * V + Ecap * V + D * D + Ecap * bIn := h5
            have hrel_lt : pos - (Ecap + Ecap * V + Ecap * V + D * D) < Ecap * bIn := by omega
            have hb : 0 < bIn := by
              by_contra hb0; have heq : bIn = 0 := by omega
              rw [heq, mul_zero] at hrel_lt; omega
            simp only [hb, ↓reduceDIte]
            exact getElem?_flatten_fixedBits' hb inst.padWeight hrel_lt
          · simp only [h5, ↓reduceDIte]
            have h5' : ¬ pos < Ecap + Ecap * V + Ecap * V + D * D + Ecap * bIn := h5
            exact List.getElem?_eq_none (by omega)

private theorem simplePlanarGraph_ext {m : ℕ} {P₁ P₂ : SimplePlanarGraph m}
    (hE : P₁.graph.edges = P₂.graph.edges)
    (hfn : ∀ (d : ℕ) (hd₁ : d < 2 * P₁.graph.edges.length) (hd₂ : d < 2 * P₂.graph.edges.length),
      (P₁.rot.faceNext (dartOfIdx hd₁)).index = (P₂.rot.faceNext (dartOfIdx hd₂)).index) :
    P₁ = P₂ := by
  have hG : P₁.graph = P₂.graph := by
    cases P₁ with | mk g1 r1 gz1 veq1 e1 nl1 np1 =>
    cases P₂ with | mk g2 r2 gz2 veq2 e2 nl2 np2 =>
    dsimp only at hE
    cases g1; cases g2; dsimp only at veq1 veq2 hE
    simp only [Graph.mk.injEq]
    exact ⟨veq1.trans veq2.symm, hE⟩
  cases P₁ with | mk g1 r1 gz1 veq1 e1 nl1 np1 =>
  cases P₂ with | mk g2 r2 gz2 veq2 e2 nl2 np2 =>
  dsimp only at hG hfn
  subst hG
  have hrot : r1 = r2 := by
    have hfn_eq : r1.faceNext = r2.faceNext := by
      refine Equiv.ext fun d => ?_
      have hd := dart_index_lt d
      have heq := hfn d.index hd hd
      rw [dartOfIdx_eq_of_index d] at heq
      have hidx : Dart.indexEquiv g1 (r1.faceNext d) = Dart.indexEquiv g1 (r2.faceNext d) :=
        Fin.ext heq
      exact (Dart.indexEquiv g1).injective hidx
    cases r1 with | mk rot1 sc1 =>
    cases r2 with | mk rot2 sc2 =>
    congr 1
    have hsym : rot1.symm = rot2.symm := by
      refine Equiv.ext fun x => ?_
      have hx := Equiv.congr_fun hfn_eq (Dart.reversal g1 x)
      simp only [RotationSystem.faceNext, Equiv.trans_apply] at hx
      have hrev : Dart.reversal g1 (Dart.reversal g1 x) = x := Dart.reverse_reverse x
      rw [hrev] at hx
      exact hx
    exact Equiv.symm_bijective.injective hsym
  subst hrot; rfl

theorem encWeightedPlanarFun_injective (cW : ℕ) :
    Function.Injective (encWeightedPlanarFun cW) := by
  intro a b h
  have hlen := congrArg List.length h
  rw [length_encWeightedPlanarFun, length_encWeightedPlanarFun] at hlen
  have hm : a.m = b.m := (planarInstLen_strictMono cW).injective hlen
  rcases a with ⟨ma, hma, Pa, wa, hwa⟩
  rcases b with ⟨mb, hmb, Pb, wb, hwb⟩
  dsimp only at hm; subst hm
  let V := planarV ma; let Ecap := planarEcap ma; let D := kasD Ecap; let bIn := planarInBits cW ma
  have hEa_le : Pa.graph.edges.length ≤ Ecap := Pa.edges_length_le_ecap
  have hEb_le : Pb.graph.edges.length ≤ Ecap := Pb.edges_length_le_ecap
  have hElen : Pa.graph.edges.length = Pb.graph.edges.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hg := congrArg (fun l : List Bool => l[Pa.graph.edges.length]?) h
      rw [getElem?_encWeightedPlanarFun, getElem?_encWeightedPlanarFun] at hg
      have hpos : Pa.graph.edges.length < Ecap := lt_of_lt_of_le hlt hEb_le
      dsimp only [Ecap] at hpos
      simp [hpos, hlt] at hg
    · have hg := congrArg (fun l : List Bool => l[Pb.graph.edges.length]?) h
      rw [getElem?_encWeightedPlanarFun, getElem?_encWeightedPlanarFun] at hg
      have hpos : Pb.graph.edges.length < Ecap := lt_of_lt_of_le hgt hEa_le
      dsimp only [Ecap] at hpos
      simp [hpos, hgt] at hg
  have hVpos : 0 < V := by dsimp only [V, planarV]; omega
  have hEdges : Pa.graph.edges = Pb.graph.edges := by
    refine List.ext_getElem hElen fun e h1 h2 => Prod.ext ?_ ?_
    · set u := (Pa.graph.edges[e]'h1).1
      have hu : u < V := (Pa.endpoints_lt ⟨e, h1⟩).1
      let pos := Ecap + (e * V + u)
      have he_lt : e < Ecap := lt_of_lt_of_le h1 hEa_le
      have hpos_lt : pos < Ecap + Ecap * V := by
        have hm1 : (e + 1) * V ≤ Ecap * V := Nat.mul_le_mul_right V he_lt
        rw [Nat.add_mul, one_mul] at hm1; dsimp only [pos]; omega
      have hge1 : ¬ pos < Ecap := by dsimp only [pos]; omega
      have hg := congrArg (fun l : List Bool => l[pos]?) h
      rw [getElem?_encWeightedPlanarFun, getElem?_encWeightedPlanarFun] at hg
      dsimp only at hg
      dsimp only [pos, V, Ecap] at hge1 hpos_lt hg ⊢
      simp only [hge1, hpos_lt, ↓reduceIte, Option.some.injEq] at hg
      have hsub : pos - Ecap = e * V + u := by dsimp only [pos]; omega
      have hd : (e * V + u) / V = e := by
        rw [mul_comm e V, Nat.mul_add_div hVpos, Nat.div_eq_of_lt hu, add_zero]
      have hm1 : (e * V + u) % V = u := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu]
      dsimp only [pos, V, Ecap] at hsub hd hm1
      rw [hsub, hd, hm1, dite_eq_left h1, dite_eq_left h2] at hg
      have heqB : decide ((Pb.graph.edges[e]'h2).1 = u) = true :=
        hg.symm.trans (decide_eq_true rfl)
      exact (of_decide_eq_true heqB).symm
    · set v := (Pa.graph.edges[e]'h1).2
      have hv : v < V := (Pa.endpoints_lt ⟨e, h1⟩).2
      let pos := Ecap + Ecap * V + (e * V + v)
      have he_lt : e < Ecap := lt_of_lt_of_le h1 hEa_le
      have hpos_lt : pos < Ecap + Ecap * V + Ecap * V := by
        have hm1 : (e + 1) * V ≤ Ecap * V := Nat.mul_le_mul_right V he_lt
        rw [Nat.add_mul, one_mul] at hm1; dsimp only [pos]; omega
      have hge1 : ¬ pos < Ecap := by dsimp only [pos]; omega
      have hge2 : ¬ pos < Ecap + Ecap * V := by dsimp only [pos]; omega
      have hg := congrArg (fun l : List Bool => l[pos]?) h
      rw [getElem?_encWeightedPlanarFun, getElem?_encWeightedPlanarFun] at hg
      dsimp only at hg
      dsimp only [pos, V, Ecap] at hge1 hge2 hpos_lt hg ⊢
      simp only [hge1, hge2, hpos_lt, ↓reduceIte, Option.some.injEq] at hg
      have hsub : pos - (Ecap + Ecap * V) = e * V + v := by dsimp only [pos]; omega
      have hd : (e * V + v) / V = e := by
        rw [mul_comm e V, Nat.mul_add_div hVpos, Nat.div_eq_of_lt hv, add_zero]
      have hm1 : (e * V + v) % V = v := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv]
      dsimp only [pos, V, Ecap] at hsub hd hm1
      rw [hsub, hd, hm1, dite_eq_left h1, dite_eq_left h2] at hg
      have heqB : decide ((Pb.graph.edges[e]'h2).2 = v) = true :=
        hg.symm.trans (decide_eq_true rfl)
      exact (of_decide_eq_true heqB).symm
  have hP : Pa = Pb := simplePlanarGraph_ext hEdges fun d hd₁ hd₂ => by
    set d' := (Pa.rot.faceNext (dartOfIdx hd₁)).index
    have hd_lt : d < D := lt_of_lt_of_le hd₁ (by dsimp only [D, kasD_eq]; omega)
    have hd'_lt : d' < D := lt_of_lt_of_le (dart_index_lt _) (by dsimp only [D, kasD_eq]; omega)
    have hDpos : 0 < D := by dsimp only [D, kasD_eq, Ecap, planarEcap]; nlinarith
    let pos := Ecap + Ecap * V + Ecap * V + (d * D + d')
    have hpos_lt : pos < Ecap + Ecap * V + Ecap * V + D * D := by
      have hm1 : (d + 1) * D ≤ D * D := Nat.mul_le_mul_right D hd_lt
      rw [Nat.add_mul, one_mul] at hm1; dsimp only [pos]; omega
    have hge1 : ¬ pos < Ecap := by dsimp only [pos]; omega
    have hge2 : ¬ pos < Ecap + Ecap * V := by dsimp only [pos]; omega
    have hge3 : ¬ pos < Ecap + Ecap * V + Ecap * V := by dsimp only [pos]; omega
    have hg := congrArg (fun l : List Bool => l[pos]?) h
    rw [getElem?_encWeightedPlanarFun, getElem?_encWeightedPlanarFun] at hg
    dsimp only at hg
    dsimp only [pos, V, Ecap, D] at hge1 hge2 hge3 hpos_lt hg ⊢
    simp only [hge1, hge2, hge3, hpos_lt, ↓reduceIte, ↓reduceDIte, Option.some.injEq] at hg
    have hsub : pos - (Ecap + Ecap * V + Ecap * V) = d * D + d' := by dsimp only [pos]; omega
    have hdiv : (d * D + d') / D = d := by
      rw [mul_comm d D, Nat.mul_add_div hDpos, Nat.div_eq_of_lt hd'_lt, add_zero]
    have hmod : (d * D + d') % D = d' := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hd'_lt]
    dsimp only [pos, V, Ecap, D] at hsub hdiv hmod
    rw [hsub, hdiv, hmod] at hg
    have hex : ∃ hd : d < 2 * Pb.graph.edges.length, (Pb.rot.faceNext (dartOfIdx hd)).index = d' :=
      of_decide_eq_true (hg.symm.trans (decide_eq_true ⟨hd₁, rfl⟩))
    obtain ⟨_, heq⟩ := hex
    exact heq.symm
  subst hP
  have hw : wa = wb := by
    funext e
    refine encFixedBits_injective (hwa e) (hwb e) ?_
    refine List.ext_getElem (by simp [length_encFixedBits]) fun bit hb _ => ?_
    rw [length_encFixedBits] at hb
    have hb0 : 0 < bIn := by omega
    have he_lt : e.val < Ecap := lt_of_lt_of_le e.isLt hEa_le
    let pos := Ecap + Ecap * V + Ecap * V + D * D + (e.val * bIn + bit)
    have hpos_lt : pos < planarInstLen cW ma := by
      have hm1 : (e.val + 1) * bIn ≤ Ecap * bIn := Nat.mul_le_mul_right bIn he_lt
      rw [Nat.add_mul, one_mul] at hm1
      change Ecap + Ecap * V + Ecap * V + D * D + (e.val * bIn + bit) <
        Ecap + Ecap * V + Ecap * V + D * D + Ecap * bIn
      omega
    have hge1 : ¬ pos < Ecap := by dsimp only [pos]; omega
    have hge2 : ¬ pos < Ecap + Ecap * V := by dsimp only [pos]; omega
    have hge3 : ¬ pos < Ecap + Ecap * V + Ecap * V := by dsimp only [pos]; omega
    have hge4 : ¬ pos < Ecap + Ecap * V + Ecap * V + D * D := by dsimp only [pos]; omega
    have hg := congrArg (fun l : List Bool => l[pos]?) h
    rw [getElem?_encWeightedPlanarFun, getElem?_encWeightedPlanarFun] at hg
    dsimp only at hg
    dsimp only [pos, V, Ecap, D, bIn] at hge1 hge2 hge3 hge4 hpos_lt hb0 hg ⊢
    simp only [hge1, hge2, hge3, hge4, hpos_lt, hb0, ↓reduceIte, ↓reduceDIte,
      Option.some.injEq] at hg
    have hsub : pos - (Ecap + Ecap * V + Ecap * V + D * D) = e.val * bIn + bit := by
      dsimp only [pos]; omega
    have hdiv : (e.val * bIn + bit) / bIn = e.val := by
      rw [mul_comm e.val bIn, Nat.mul_add_div hb0, Nat.div_eq_of_lt hb, add_zero]
    have hmod : (e.val * bIn + bit) % bIn = bit := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
    dsimp only [pos, V, Ecap, D, bIn] at hsub hdiv hmod
    rw [getElem_encFixedBits hb, getElem_encFixedBits hb]
    simpa [WeightedPlanarInst.padWeight, hsub, hdiv, hmod, e.isLt] using hg
  subst hw; rfl

/-- Injective binary encoding `WeightedPlanarInst cW ↪ List Bool`. -/
@[expose] def encWeightedPlanar (cW : ℕ) : WeightedPlanarInst cW ↪ List Bool where
  toFun := encWeightedPlanarFun cW
  inj' := encWeightedPlanarFun_injective cW

/-- Injective binary encoding `WeightedPlanarRedBlueInst cW ↪ List Bool`. -/
@[expose] def encWeightedPlanarRB (cW : ℕ) : WeightedPlanarRedBlueInst cW ↪ List Bool where
  toFun := encWeightedPlanarRBFun cW
  inj' a b h := by
    have hlen := congrArg List.length h
    rw [length_encWeightedPlanarRBFun, length_encWeightedPlanarRBFun] at hlen
    have hm : a.base.m = b.base.m := by
      have := (planarGenInstLen0_strictMono cW true).injective
      have ha : planarGenInstLen0 cW true a.base.m = planarRBInstLen cW a.base.m := by
        rw [planarGenInstLen0_of_pos cW true a.base.hm]; rfl
      have hb : planarGenInstLen0 cW true b.base.m = planarRBInstLen cW b.base.m := by
        rw [planarGenInstLen0_of_pos cW true b.base.hm]; rfl
      exact this (ha.trans (hlen.trans hb.symm))
    have hbase_len : (encWeightedPlanarFun cW a.base).length =
        (encWeightedPlanarFun cW b.base).length := by
      rw [length_encWeightedPlanarFun, length_encWeightedPlanarFun, hm]
    unfold encWeightedPlanarRBFun at h
    rw [List.append_assoc, List.append_assoc] at h
    have hbase_eq : encWeightedPlanarFun cW a.base = encWeightedPlanarFun cW b.base :=
      (List.append_inj h hbase_len).1
    have htail_eq := (List.append_inj h hbase_len).2
    have hbase : a.base = b.base := encWeightedPlanarFun_injective cW hbase_eq
    rcases a with ⟨ba, ra, ka⟩
    rcases b with ⟨bb, rb, kb⟩
    dsimp only at hbase; subst hbase
    have hred_len : (List.ofFn fun e : Fin (planarEcap ba.m) =>
        if h : e.val < ba.P.graph.edges.length then ra ⟨e.val, h⟩ else false).length =
        (List.ofFn fun e : Fin (planarEcap ba.m) =>
        if h : e.val < ba.P.graph.edges.length then rb ⟨e.val, h⟩ else false).length := by simp
    have hred_eq := (List.append_inj htail_eq hred_len).1
    have hk_eq := (List.append_inj htail_eq hred_len).2
    have hr : ra = rb := by
      funext e
      have he_lt : e.val < planarEcap ba.m := lt_of_lt_of_le e.isLt ba.P.edges_length_le_ecap
      have hg := congrArg (fun l : List Bool => l[e.val]?) hred_eq
      simpa [he_lt, e.isLt] using hg
    have hk : ka = kb := by
      have hg := congrArg (fun l : List Bool => l[ka.val]?) hk_eq
      simp only [List.getElem?_ofFn, ka.isLt, ↓reduceDIte, Option.some.injEq] at hg
      have h1 : (⟨ka.val, ka.isLt⟩ : Fin (ba.m + 1)) = ka := rfl
      rw [h1, decide_true] at hg
      exact of_decide_eq_true hg.symm
    subst hr hk; rfl

theorem planarHalfVFn_enc_eq (cW : ℕ) (inst : WeightedPlanarInst cW) :
    planarHalfVFn cW false (encWeightedPlanar cW inst).length = inst.m := by
  change planarHalfVFn cW false (encWeightedPlanarFun cW inst).length = inst.m
  rw [length_encWeightedPlanarFun]
  exact planarHalfVFn_instLen cW false inst.hm

theorem planarHalfVFn_encRB_eq (cW : ℕ) (inst : WeightedPlanarRedBlueInst cW) :
    planarHalfVFn cW true (encWeightedPlanarRB cW inst).length = inst.base.m := by
  change planarHalfVFn cW true (encWeightedPlanarRBFun cW inst).length = inst.base.m
  rw [length_encWeightedPlanarRBFun]
  exact planarHalfVFn_instLen cW true inst.base.hm

theorem planarBitPos_inSpace (cW : ℕ) (isRB : Bool) :
    ComputableInSpace
      (fun p : ℕ × ℕ × ℕ =>
        let m := planarHalfVFn cW isRB p.1
        let V := planarV m; let Ecap := planarEcap m; let D := kasD Ecap
        let bIn := planarInBits cW m
        if p.2.1 < Ecap ∧ p.2.2 < bIn then
          some (Ecap + Ecap * V + Ecap * V + D * D + p.2.1 * bIn + p.2.2)
        else none)
      (encPair encNat (encPair encNat encNat)) (encOption encNat)
      (fun p => (encPair encNat (encPair encNat encNat) p).length) := by
  have hn := fst encNat (encPair encNat encNat)
  have he := budget_comp_linear (fst encNat encNat) (snd encNat (encPair encNat encNat))
  have hbit := budget_comp_linear (snd encNat encNat) (snd encNat (encPair encNat encNat))
  have hm := budget_comp_linear (budget_planarHalfVFn cW isRB) hn
  have hV := budget_natMul (budget_const (encB := encNat) 2) hm
  have hE := budget_comp_linear budget_planarEcap hm
  have hD := budget_natMul (budget_const (encB := encNat) 2) hE
  have hbIn := budget_comp_linear (budget_planarInBits cW) hm
  have hEV := budget_natMul hE hV
  have hbase := budget_natAdd (budget_natAdd (budget_natAdd hE hEV) hEV) (budget_natMul hD hD)
  have hcond := budget_boolAnd (budget_natLt he hE) (budget_natLt hbit hbIn)
  have haddr := budget_natAdd (budget_natAdd hbase (budget_natMul he hbIn)) hbit
  exact (budget_ite hcond (budget_optionSome haddr) (budget_const none)).of_enc_eq fun p =>
    congrArg (encOption encNat) <| by
      dsimp only [planarV, kasD_eq]
      simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- Logspace-addressable `InputWeightSpec` for `WeightedPlanarInst cW`. -/
@[expose] def planarWeightSpec (cW : ℕ) :
    InputWeightSpec (WeightedPlanarInst cW) (encWeightedPlanar cW)
      (planarMFn cW false) (planarBInFn cW false) where
  wIn inst e := inst.padWeight ⟨e.val, by
    have hm := planarHalfVFn_enc_eq cW inst
    simpa only [planarMFn, hm] using e.isLt⟩
  wIn_lt inst e := by
    have hm := planarHalfVFn_enc_eq cW inst
    unfold planarBInFn; rw [hm]; exact inst.padWeight_lt _
  bitPos p :=
    let m := planarHalfVFn cW false p.1
    let V := planarV m; let Ecap := planarEcap m; let D := kasD Ecap
    let bIn := planarInBits cW m
    if p.2.1 < Ecap ∧ p.2.2 < bIn then
      some (Ecap + Ecap * V + Ecap * V + D * D + p.2.1 * bIn + p.2.2)
    else none
  bitPos_inSpace := planarBitPos_inSpace cW false
  bitPos_spec inst e bit hbit := by
    have hm := planarHalfVFn_enc_eq cW inst
    have hlen : (encWeightedPlanar cW inst).length = planarInstLen cW inst.m :=
      length_encWeightedPlanarFun cW inst
    have he_lt : e.val < planarEcap inst.m := by
      simpa only [planarMFn, hm] using e.isLt
    have hb_lt : bit < planarInBits cW inst.m := by
      unfold planarBInFn at hbit; rwa [hm] at hbit
    have hb0 : 0 < planarInBits cW inst.m := by omega
    dsimp only
    simp only [hm, he_lt, hb_lt, and_self, ↓reduceIte]
    let V := planarV inst.m; let Ecap := planarEcap inst.m; let D := kasD Ecap
    let bIn := planarInBits cW inst.m
    let pos := Ecap + Ecap * V + Ecap * V + D * D + e.val * bIn + bit
    have h5 : pos < planarInstLen cW inst.m := by
      have h1 : (e.val + 1) * bIn ≤ Ecap * bIn := Nat.mul_le_mul_right bIn he_lt
      rw [Nat.add_mul, one_mul] at h1
      change Ecap + Ecap * V + Ecap * V + D * D + e.val * bIn + bit <
        Ecap + Ecap * V + Ecap * V + D * D + Ecap * bIn
      omega
    have hpos_lt : pos < (encWeightedPlanar cW inst).length :=
      lt_of_lt_of_eq h5 hlen.symm
    refine ⟨hpos_lt, ?_⟩
    have hg := List.getElem?_eq_getElem hpos_lt
    change (encWeightedPlanarFun cW inst)[pos]? = _ at hg
    rw [getElem?_encWeightedPlanarFun] at hg
    dsimp only at hg
    have hge1 : ¬ pos < Ecap := by dsimp only [pos]; omega
    have hge2 : ¬ pos < Ecap + Ecap * V := by dsimp only [pos]; omega
    have hge3 : ¬ pos < Ecap + Ecap * V + Ecap * V := by dsimp only [pos]; omega
    have hge4 : ¬ pos < Ecap + Ecap * V + Ecap * V + D * D := by dsimp only [pos]; omega
    dsimp only [pos, V, Ecap, D, bIn] at hge1 hge2 hge3 hge4 h5 hg ⊢
    simp only [hge1, hge2, hge3, hge4, h5, hb0, ↓reduceIte, ↓reduceDIte,
      Option.some.injEq] at hg
    have hsub : pos - (Ecap + Ecap * V + Ecap * V + D * D) = e.val * bIn + bit := by
      dsimp only [pos]; omega
    have hdiv : (e.val * bIn + bit) / bIn = e.val := by
      rw [mul_comm e.val bIn, Nat.mul_add_div hb0, Nat.div_eq_of_lt hb_lt, add_zero]
    have hmod : (e.val * bIn + bit) % bIn = bit := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb_lt]
    dsimp only [pos, V, Ecap, D, bIn] at hsub hdiv hmod
    simpa [hsub, hdiv, hmod] using hg.symm

/-- Logspace-addressable `InputWeightSpec` for `WeightedPlanarRedBlueInst cW`. -/
@[expose] def planarRBWeightSpec (cW : ℕ) :
    InputWeightSpec (WeightedPlanarRedBlueInst cW) (encWeightedPlanarRB cW)
      (planarMFn cW true) (planarBInFn cW true) where
  wIn inst e := inst.base.padWeight ⟨e.val, by
    have hm := planarHalfVFn_encRB_eq cW inst
    simpa only [planarMFn, hm] using e.isLt⟩
  wIn_lt inst e := by
    have hm := planarHalfVFn_encRB_eq cW inst
    unfold planarBInFn; rw [hm]; exact inst.base.padWeight_lt _
  bitPos p :=
    let m := planarHalfVFn cW true p.1
    let V := planarV m; let Ecap := planarEcap m; let D := kasD Ecap
    let bIn := planarInBits cW m
    if p.2.1 < Ecap ∧ p.2.2 < bIn then
      some (Ecap + Ecap * V + Ecap * V + D * D + p.2.1 * bIn + p.2.2)
    else none
  bitPos_inSpace := planarBitPos_inSpace cW true
  bitPos_spec inst e bit hbit := by
    have hm := planarHalfVFn_encRB_eq cW inst
    have hlen : (encWeightedPlanarRB cW inst).length = planarRBInstLen cW inst.base.m :=
      length_encWeightedPlanarRBFun cW inst
    have he_lt : e.val < planarEcap inst.base.m := by
      simpa only [planarMFn, hm] using e.isLt
    have hb_lt : bit < planarInBits cW inst.base.m := by
      unfold planarBInFn at hbit; rwa [hm] at hbit
    have hb0 : 0 < planarInBits cW inst.base.m := by omega
    dsimp only
    simp only [hm, he_lt, hb_lt, and_self, ↓reduceIte]
    let V := planarV inst.base.m; let Ecap := planarEcap inst.base.m; let D := kasD Ecap
    let bIn := planarInBits cW inst.base.m
    let pos := Ecap + Ecap * V + Ecap * V + D * D + e.val * bIn + bit
    have hpos_base : pos < planarInstLen cW inst.base.m := by
      have h1 : (e.val + 1) * bIn ≤ Ecap * bIn := Nat.mul_le_mul_right bIn he_lt
      rw [Nat.add_mul, one_mul] at h1
      change Ecap + Ecap * V + Ecap * V + D * D + e.val * bIn + bit <
        Ecap + Ecap * V + Ecap * V + D * D + Ecap * bIn
      omega
    have hpos_lt : pos < (encWeightedPlanarRB cW inst).length :=
      lt_of_lt_of_eq (by unfold planarRBInstLen; omega) hlen.symm
    refine ⟨hpos_lt, ?_⟩
    have hg := List.getElem?_eq_getElem hpos_lt
    change (encWeightedPlanarRBFun cW inst)[pos]? = _ at hg
    unfold encWeightedPlanarRBFun at hg
    rw [List.append_assoc,
      List.getElem?_append_left (by rw [length_encWeightedPlanarFun]; exact hpos_base),
      getElem?_encWeightedPlanarFun] at hg
    dsimp only at hg
    have hge1 : ¬ pos < Ecap := by dsimp only [pos]; omega
    have hge2 : ¬ pos < Ecap + Ecap * V := by dsimp only [pos]; omega
    have hge3 : ¬ pos < Ecap + Ecap * V + Ecap * V := by dsimp only [pos]; omega
    have hge4 : ¬ pos < Ecap + Ecap * V + Ecap * V + D * D := by dsimp only [pos]; omega
    dsimp only [pos, V, Ecap, D, bIn] at hge1 hge2 hge3 hge4 hpos_base hg ⊢
    simp only [hge1, hge2, hge3, hge4, hpos_base, hb0, ↓reduceIte, ↓reduceDIte,
      Option.some.injEq] at hg
    have hsub : pos - (Ecap + Ecap * V + Ecap * V + D * D) = e.val * bIn + bit := by
      dsimp only [pos]; omega
    have hdiv : (e.val * bIn + bit) / bIn = e.val := by
      rw [mul_comm e.val bIn, Nat.mul_add_div hb0, Nat.div_eq_of_lt hb_lt, add_zero]
    have hmod : (e.val * bIn + bit) % bIn = bit := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb_lt]
    dsimp only [pos, V, Ecap, D, bIn] at hsub hdiv hmod
    simpa [hsub, hdiv, hmod] using hg.symm

end PlanarParams

/-! ### 2. Matching Relations, Fixed Cardinality, and Pfaffian Small-Prime Criterion -/

section PlanarPfaffianBridge

/-- Indicator vector `Fin (planarEcap m) → Bool` of a graph perfect matching `M`. -/
noncomputable def matchingIndicator {m : ℕ} (P : SimplePlanarGraph m)
    (M : PerfectMatching (Fin (2 * m))) : Fin (planarEcap m) → Bool :=
  fun e => decide (∃ h : e.val < P.graph.edges.length, ⟨e.val, h⟩ ∈ matchingEdgeSet P M)

/-- Every graph perfect matching of `SimplePlanarGraph m` uses exactly `m` edges. -/
theorem card_matchingEdgeSet_eq {m : ℕ} (P : SimplePlanarGraph m)
    {M : PerfectMatching (Fin (2 * m))} (hM : IsGraphMatching P M) :
    (matchingEdgeSet P M).card = m := by
  classical
  let ori : Fin P.graph.edges.length → Bool := fun _ => false
  let wX : Fin P.graph.edges.length → ℤ[X] := fun _ => X
  obtain ⟨hpf, hsgn⟩ := pfaffianTerm_kasteleynMatrix_of_mem P ori wX hM
  obtain ⟨π, hπ⟩ := matchingOfPerm_surjective M
  have hdir := pfaffianTerm_eq_dirTerm (kasteleynMatrix_isSkewSymm P ori wX) hπ
  have hLHS : (pfaffianTerm (kasteleynMatrix P ori wX) M).natDegree = m := by
    rw [hdir]; dsimp only [dirTerm_eq]
    have hfac : ∀ r : Fin m, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        kasteleynMatrix P ori wX (π ⟨2 * r.val, by omega⟩) (π ⟨2 * r.val + 1, by omega⟩) =
          ε • (X : ℤ[X]) := by
      intro r
      have h1 := hM (π ⟨2 * r.val, by omega⟩)
      rw [← hπ, matchingOfPerm_apply_even] at h1
      obtain ⟨d, hd1, hd2⟩ := h1
      refine ⟨if dartFwd ori d then 1 else -1, by split_ifs <;> simp, ?_⟩
      simpa [wX] using kasteleynMatrix_apply_of_dart P ori wX hd1 hd2
    choose ε hε hmat using hfac
    simp_rw [hmat, zsmul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have hprod_nz : (∏ r : Fin m, (ε r : ℤ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ => by rcases hε r with h | h <;> simp [h]
    have hsign_nz : (Equiv.Perm.sign π : ℤ) ≠ 0 := by
      cases Int.units_eq_one_or (Equiv.Perm.sign π) with
      | inl h => simp [h]
      | inr h => simp [h]
    have hcoeff : ((Equiv.Perm.sign π : ℤ) * ∏ r : Fin m, (ε r : ℤ) : ℤ) ≠ 0 :=
      mul_ne_zero hsign_nz hprod_nz
    have hrew : ((Equiv.Perm.sign π : ℤ) : ℤ[X]) * ((∏ r : Fin m, (ε r : ℤ[X])) * X ^ m) =
        Polynomial.C ((Equiv.Perm.sign π : ℤ) * ∏ r : Fin m, (ε r : ℤ)) * X ^ m := by
      rw [← mul_assoc, map_mul, map_prod]; simp
    rw [hrew, Polynomial.natDegree_C_mul hcoeff, Polynomial.natDegree_X_pow]
  have hRHS : (pfaffianTerm (kasteleynMatrix P ori wX) M).natDegree =
      (matchingEdgeSet P M).card := by
    rw [hpf, Finset.prod_const]
    have hnz : kasteleynSign P ori M ≠ 0 := by rcases hsgn with h | h <;> simp [h]
    rw [zsmul_eq_mul, show (kasteleynSign P ori M : ℤ[X]) = Polynomial.C (kasteleynSign P ori M)
      by simp, Polynomial.natDegree_C_mul hnz, Polynomial.natDegree_X_pow]
  exact hRHS.symm.trans hLHS

theorem hammingWeight_matchingIndicator {m : ℕ} (P : SimplePlanarGraph m)
    {M : PerfectMatching (Fin (2 * m))} (hM : IsGraphMatching P M) :
    hammingWeight (matchingIndicator P M) = m := by
  classical
  unfold matchingIndicator; dsimp only [hammingWeight_eq]
  rw [← Finset.card_filter]
  have hbij : (Finset.univ.filter fun e : Fin (planarEcap m) =>
      decide (∃ h : e.val < P.graph.edges.length, ⟨e.val, h⟩ ∈ matchingEdgeSet P M) = true).card =
      (matchingEdgeSet P M).card := by
    refine Finset.card_bij (fun e he =>
      ⟨e.val, (of_decide_eq_true (Finset.mem_filter.mp he).2).choose⟩) ?_ ?_ ?_
    · intro e he; exact (of_decide_eq_true (Finset.mem_filter.mp he).2).choose_spec
    · intro e₁ _ e₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro i hi
      refine ⟨⟨i.val, lt_of_lt_of_le i.isLt P.edges_length_le_ecap⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true ⟨i.isLt, hi⟩⟩, Fin.ext rfl⟩
  rw [hbij, card_matchingEdgeSet_eq P hM]

/-- Perfect-matching witness relation on `WeightedPlanarInst cW` (`cor:srchalgos` Part 1). -/
@[expose] def PlanarMatchRel (cW : ℕ) : WeightedPlanarInst cW × List Bool → Prop :=
  fun p => ∃ M : PerfectMatching (Fin (2 * p.1.m)),
    IsGraphMatching p.1.P M ∧ p.2 = List.ofFn (matchingIndicator p.1.P M)

/-- Red-blue exact-matching witness relation on `WeightedPlanarRedBlueInst cW`
(`cor:srchalgos` Part 2): perfect matching `M` with exactly `kRed` red edges. -/
@[expose] def PlanarRedBlueRel (cW : ℕ) : WeightedPlanarRedBlueInst cW × List Bool → Prop :=
  fun p => ∃ M : PerfectMatching (Fin (2 * p.1.base.m)),
    IsGraphMatching p.1.base.P M ∧
    (matchingEdgeSet p.1.base.P M |>.filter fun e => p.1.isRed e = true).card = p.1.kRed.val ∧
    p.2 = List.ofFn (matchingIndicator p.1.base.P M)

theorem planarMatchRel_hammingWeight (cW : ℕ) (inst : WeightedPlanarInst cW)
    (y : Fin (planarMFn cW false (encWeightedPlanar cW inst).length) → Bool)
    (hR : PlanarMatchRel cW (inst, List.ofFn y)) :
    hammingWeight y = planarKFn cW false (encWeightedPlanar cW inst).length := by
  have hm := planarHalfVFn_enc_eq cW inst
  have hK : planarKFn cW false (encWeightedPlanar cW inst).length = inst.m := hm
  rw [hK]
  obtain ⟨M, hM, hyEq⟩ := hR
  dsimp only at hyEq
  have h1 : ∀ {k : ℕ} (f : Fin k → Bool),
      hammingWeight f = (List.ofFn f).count true := by
    intro k f; dsimp only [hammingWeight_eq]
    rw [← Finset.card_filter, List.count_eq_length_filter]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.ofFn_succ, List.filter_cons, Fin.card_filter_univ_succ]
      cases f 0 <;> simp [ih (fun i => f i.succ)]
  rw [h1 y, hyEq, ← h1 (matchingIndicator inst.P M)]
  exact hammingWeight_matchingIndicator inst.P hM

theorem planarRedBlueRel_hammingWeight (cW : ℕ) (inst : WeightedPlanarRedBlueInst cW)
    (y : Fin (planarMFn cW true (encWeightedPlanarRB cW inst).length) → Bool)
    (hR : PlanarRedBlueRel cW (inst, List.ofFn y)) :
    hammingWeight y = planarKFn cW true (encWeightedPlanarRB cW inst).length := by
  have hm := planarHalfVFn_encRB_eq cW inst
  have hK : planarKFn cW true (encWeightedPlanarRB cW inst).length = inst.base.m := hm
  rw [hK]
  obtain ⟨M, hM, _, hyEq⟩ := hR
  dsimp only at hyEq
  have h1 : ∀ {k : ℕ} (f : Fin k → Bool),
      hammingWeight f = (List.ofFn f).count true := by
    intro k f; dsimp only [hammingWeight_eq]
    rw [← Finset.card_filter, List.count_eq_length_filter]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.ofFn_succ, List.filter_cons, Fin.card_filter_univ_succ]
      cases f 0 <;> simp [ih (fun i => f i.succ)]
  rw [h1 y, hyEq, ← h1 (matchingIndicator inst.base.P M)]
  exact hammingWeight_matchingIndicator inst.base.P hM

/-- Upper bound on the number of perfect matchings of `Fin (2 * m)`:
`Fintype.card (PerfectMatching (Fin (2 * m))) < 2 ^ ((2 * m) * (Nat.log2 (2 * m) + 1) + 1)`. -/
theorem card_perfectMatching_lt_two_pow (m : ℕ) :
    Fintype.card (PerfectMatching (Fin (2 * m))) <
      2 ^ ((2 * m) * (Nat.log2 (2 * m) + 1) + 1) := by
  have hc1 : Fintype.card (PerfectMatching (Fin (2 * m))) ≤ (2 * m).factorial := by
    have hle := Fintype.card_le_of_injective
      (fun M : PerfectMatching (Fin (2 * m)) => M.val) Subtype.val_injective
    simpa [Fintype.card_perm, Fintype.card_fin] using hle
  have hfac : (2 * m).factorial ≤ (2 * m) ^ (2 * m) := Nat.factorial_le_pow (2 * m)
  have hlt_v : 2 * m < 2 ^ (Nat.log2 (2 * m) + 1) := Nat.lt_log2_self
  have hpow : (2 * m) ^ (2 * m) ≤ (2 ^ (Nat.log2 (2 * m) + 1)) ^ (2 * m) :=
    Nat.pow_le_pow_left hlt_v.le (2 * m)
  rw [← pow_mul, mul_comm (Nat.log2 (2 * m) + 1) (2 * m)] at hpow
  have hlt2 : 2 ^ ((2 * m) * (Nat.log2 (2 * m) + 1)) <
      2 ^ ((2 * m) * (Nat.log2 (2 * m) + 1) + 1) :=
    Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
  exact lt_of_le_of_lt (hc1.trans (hfac.trans hpow)) hlt2

/-- Chebyshev prime bound for planar matching / red-blue exact matching with truncation degree `D`.
-/
@[expose] def planarPrimeBound (m D : ℕ) : ℕ :=
  chebyshevPrimeBound ((2 * m) * (Nat.log2 (2 * m) + 1) + 1) D

/-- **Unified Kasteleyn–Pfaffian Small-Prime Detection Criterion** (handles both Part 1 with
`mult = 1, isRed = fun _ => false, kRed = 0` and Part 2 with `mult = m + 1`):
assuming `1 ≤ m`, `mult = 1 ∨ (mult = m + 1 ∧ kRed ≤ m)`, `W : Fin Ecap → ℕ`, and `thr < B`,
set `D := mult * B - 1` and `wPoly e := X ^ (mult * W e + if isRed e then 1 else 0)`.
Then there exists a graph perfect matching `M` of `P` with weight `≤ thr` and (when `mult = m + 1`)
red-edge count `kRed` iff:
1. every connected component of `P` has even vertex count (`heven`), AND
2. for some prime `p` with `2 * D < p ≤ planarPrimeBound m D` and some `d ≤ D` with
   `d / mult ≤ thr ∧ d % mult = kRed`, the `X^d` coefficient of
   `pfaffian (kasteleynMatrix P (kasteleynOriOfForest P (detBfsDualSpanningForest P)) wPoly)`
   is nonzero in `ZMod p`. -/
theorem planarWeightedDecision_iff_exists_prime {m B mult kRed thr : ℕ}
    (hm : 1 ≤ m) (hB : 0 < B) (hthr : thr < B)
    (hmult : (mult = 1 ∧ kRed = 0) ∨ (mult = m + 1 ∧ kRed ≤ m))
    (P : SimplePlanarGraph m) (W : Fin (planarEcap m) → ℕ)
    (isRed : Fin P.graph.edges.length → Bool)
    (hred0 : mult = 1 → ∀ e, isRed e = false) :
    let ori := kasteleynOriOfForest P (detBfsDualSpanningForest P)
    let D := mult * B - 1
    let wExp (e : Fin P.graph.edges.length) : ℕ :=
      mult * W ⟨e.val, lt_of_lt_of_le e.isLt P.edges_length_le_ecap⟩ +
        if isRed e = true then 1 else 0
    (∃ M : PerfectMatching (Fin (2 * m)),
      IsGraphMatching P M ∧
      (mult = m + 1 → (matchingEdgeSet P M |>.filter fun e => isRed e = true).card = kRed) ∧
      subsetWeight W (matchingIndicator P M) ≤ thr) ↔
    (∀ d : Dart P.graph, Even (P.graph.componentVertexSet d.vertex).card) ∧
    ∃ p ≤ planarPrimeBound m D, p.Prime ∧ 2 * D < p ∧
      ∃ d ≤ D, d / mult ≤ thr ∧ d % mult = kRed ∧
        (pfaffian (kasteleynMatrix P ori (fun e => (X : (ZMod p)[X]) ^ wExp e))).coeff d ≠ 0 := by
  classical
  intro ori D wExp
  have hmult_pos : 0 < mult := by rcases hmult with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hD1 : D + 1 = mult * B := by
    have : 0 < mult * B := Nat.mul_pos hmult_pos hB
    dsimp only [D]; omega
  have hsubW : ∀ M : PerfectMatching (Fin (2 * m)),
      subsetWeight W (matchingIndicator P M) =
      ∑ e ∈ matchingEdgeSet P M, W ⟨e.val, lt_of_lt_of_le e.isLt P.edges_length_le_ecap⟩ := by
    intro M; unfold matchingIndicator; dsimp only [subsetWeight_eq]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun e he =>
      ⟨e.val, (of_decide_eq_true (Finset.mem_filter.mp he).2).choose⟩) ?_ ?_ ?_ ?_
    · intro e he; exact (of_decide_eq_true (Finset.mem_filter.mp he).2).choose_spec
    · intro e₁ _ e₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro i hi
      refine ⟨⟨i.val, lt_of_lt_of_le i.isLt P.edges_length_le_ecap⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true ⟨i.isLt, hi⟩⟩, Fin.ext rfl⟩
    · intro _ _; rfl
  have hexp_sum : ∀ M : PerfectMatching (Fin (2 * m)),
      (∑ e ∈ matchingEdgeSet P M, wExp e) =
      mult * subsetWeight W (matchingIndicator P M) +
        (matchingEdgeSet P M |>.filter fun e => isRed e = true).card := by
    intro M
    rw [hsubW M, Finset.mul_sum, Finset.card_filter, ← Finset.sum_add_distrib]
  have hred_lt : ∀ {M : PerfectMatching (Fin (2 * m))}, IsGraphMatching P M →
      (matchingEdgeSet P M |>.filter fun e => isRed e = true).card < mult := by
    intro M hM
    rcases hmult with ⟨h1, _⟩ | ⟨hm1, _⟩
    · have hemp : (matchingEdgeSet P M |>.filter fun e => isRed e = true) = ∅ := by
        ext e; simp [hred0 h1 e]
      rw [hemp, Finset.card_empty]; omega
    · have hle := Finset.card_filter_le (matchingEdgeSet P M) (fun e => isRed e = true)
      rw [card_matchingEdgeSet_eq P hM] at hle; omega
  let cnt (d : ℕ) : ℕ :=
    (Finset.univ.filter fun M : PerfectMatching (Fin (2 * m)) =>
      IsGraphMatching P M ∧ (∑ e ∈ matchingEdgeSet P M, wExp e) = d).card
  have hpf_coeff : ∀ (heven : ∀ d : Dart P.graph, Even (P.graph.componentVertexSet d.vertex).card)
      (p : ℕ) (hp : p.Prime) (d : ℕ),
      (pfaffian (kasteleynMatrix P ori (fun e => (X : (ZMod p)[X]) ^ wExp e))).coeff d ≠ 0 ↔
      ¬ p ∣ cnt d := by
    intro heven p hp d
    have : Fact p.Prime := ⟨hp⟩
    have hori : IsKasteleynOrientation P.rot ori :=
      isKasteleynOrientation_of_dualSpanningForest P (detBfsDualSpanningForest P) heven
    obtain ⟨ε, hε, hpf⟩ := pfaffian_kasteleynMatrix P ori hori
    rw [hpf (ZMod p)[X] (fun e => (X : (ZMod p)[X]) ^ wExp e)]
    have hsmul : (ε • ∑ M ∈ Finset.univ.filter (IsGraphMatching P),
        ∏ i ∈ matchingEdgeSet P M, (X : (ZMod p)[X]) ^ wExp i).coeff d =
        (ε : ZMod p) * (cnt d : ZMod p) := by
      have h1 : ∀ M, (∏ i ∈ matchingEdgeSet P M, (X : (ZMod p)[X]) ^ wExp i) =
          (X : (ZMod p)[X]) ^ (∑ i ∈ matchingEdgeSet P M, wExp i) := fun M =>
        Finset.prod_pow_eq_pow_sum _ _ _
      simp_rw [h1]
      rw [zsmul_eq_mul, show (ε : (ZMod p)[X]) = Polynomial.C (ε : ZMod p) by simp,
        Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
      congr 1
      have hct : ∀ M : PerfectMatching (Fin (2 * m)),
          ((X : (ZMod p)[X]) ^ (∑ i ∈ matchingEdgeSet P M, wExp i)).coeff d =
          if (∑ i ∈ matchingEdgeSet P M, wExp i) = d then (1 : ZMod p) else 0 := fun M => by
        rw [Polynomial.coeff_X_pow]
        by_cases h : (∑ i ∈ matchingEdgeSet P M, wExp i) = d
        · simp [h]
        · simp [h, Ne.symm h]
      simp_rw [hct]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; congr 1; ext M; simp
    rw [hsmul, mul_ne_zero_iff]
    have hε_nz : (ε : ZMod p) ≠ 0 := by rcases hε with rfl | rfl <;> simp
    rw [and_iff_right hε_nz, ne_eq, ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨M, hM, hkR, hwM⟩
    have heven : ∀ d : Dart P.graph, Even (P.graph.componentVertexSet d.vertex).card :=
      even_componentVertexSet_of_isGraphMatching P hM
    set d := ∑ e ∈ matchingEdgeSet P M, wExp e
    have hred_eq : (matchingEdgeSet P M |>.filter fun e => isRed e = true).card = kRed := by
      rcases hmult with ⟨h1, hk0⟩ | ⟨hm1, _⟩
      · have hemp : (matchingEdgeSet P M |>.filter fun e => isRed e = true) = ∅ := by
          ext e; simp [hred0 h1 e]
        rw [hemp, Finset.card_empty, hk0]
      · exact hkR hm1
    have hd_eq : d = mult * subsetWeight W (matchingIndicator P M) + kRed := by
      rw [← hred_eq]; exact hexp_sum M
    have hk_lt : kRed < mult := hred_eq ▸ hred_lt hM
    have hd_div : d / mult = subsetWeight W (matchingIndicator P M) := by
      rw [hd_eq, Nat.mul_add_div hmult_pos, Nat.div_eq_of_lt hk_lt, add_zero]
    have hd_mod : d % mult = kRed := by
      rw [hd_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hk_lt]
    have hd_le_D : d ≤ D := by
      have h1 : mult * subsetWeight W (matchingIndicator P M) + kRed < mult * B := by
        have h2 : subsetWeight W (matchingIndicator P M) + 1 ≤ B := by omega
        have h3 := Nat.mul_le_mul_left mult h2
        rw [Nat.mul_add, mul_one] at h3; omega
      omega
    have hpos : 0 < cnt d :=
      Finset.card_pos.mpr ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM, rfl⟩⟩
    have hlt_cnt : cnt d < 2 ^ ((2 * m) * (Nat.log2 (2 * m) + 1) + 1) :=
      lt_of_le_of_lt (Finset.card_le_univ _) (card_perfectMatching_lt_two_pow m)
    obtain ⟨p, hp, hpD, hp_le, hndvd⟩ := exists_prime_not_dvd_of_lt_two_pow (D := D) hpos hlt_cnt
    exact ⟨heven, p, hp_le, hp, hpD, d, hd_le_D, hd_div.symm ▸ hwM, hd_mod,
      (hpf_coeff heven p hp d).mpr hndvd⟩
  · rintro ⟨heven, p, _, hp, _, d, _, hd_div, hd_mod, hnz⟩
    have hndvd : ¬ p ∣ cnt d := (hpf_coeff heven p hp d).mp hnz
    have hpos : 0 < cnt d := by
      by_contra h0; have heq : cnt d = 0 := by omega
      exact hndvd (heq ▸ dvd_zero p)
    obtain ⟨M, hMf⟩ := Finset.card_pos.mp hpos
    obtain ⟨_, hM, hdM⟩ := Finset.mem_filter.mp hMf
    have hrl := hred_lt hM
    rw [hexp_sum M] at hdM
    have hdiv_eq : d / mult = subsetWeight W (matchingIndicator P M) := by
      rw [← hdM, Nat.mul_add_div hmult_pos, Nat.div_eq_of_lt hrl, add_zero]
    have hmod_eq : d % mult = (matchingEdgeSet P M |>.filter fun e => isRed e = true).card := by
      rw [← hdM, Nat.mul_add_mod, Nat.mod_eq_of_lt hrl]
    exact ⟨M, hM, fun _ => hmod_eq.symm.trans hd_mod, hdiv_eq ▸ hd_div⟩

end PlanarPfaffianBridge

end Papers.arxiv_2512_09374
