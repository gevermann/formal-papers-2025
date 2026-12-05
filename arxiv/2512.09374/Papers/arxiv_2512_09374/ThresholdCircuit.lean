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

public import Papers.arxiv_2512_09374.CatalyticZipper
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
import CslibFrontier.Computability.Circuit.Boolean.TC0
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logspace-Uniform Layered Threshold Circuits (`UniformTC1`) and Group-Shift Algebra

Defines logspace-uniform layered threshold circuits (`LayeredThresholdCircuit`, `UniformTC1`),
proves `UniformTC1 ⊆ TC 1` against `Cslib.Circuits.Boolean.TC`, and establishes the reversible
8-step group-shift identity over `ZMod (2^B)` used by `ThresholdCatalytic` to prove
`UniformTC1 ⊆ CLP ⊆ CL`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing.MultiTapeTM Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Layered Threshold Circuits and `UniformTC1` -/

/-- A layered weighted threshold circuit on `n` Boolean inputs with `depth` gate layers and
`width` wires per layer. Each gate computes a (possibly negated) threshold of a non-negative
integer-weighted sum of the previous layer, with per-gate total wire weight bounded by
`fanInBound`. -/
structure LayeredThresholdCircuit (n : ℕ) where
  /-- Number of threshold layers above the input layer. -/
  depth : ℕ
  /-- Number of gates per layer. -/
  width : ℕ
  /-- Nonnegative integer wire weight from `src` to `dst` at layer `ℓ`. -/
  wireWeight : Fin depth → Fin width → Fin width → ℕ
  /-- Threshold value of gate `dst` at layer `ℓ`. -/
  thresh : Fin depth → Fin width → ℕ
  /-- Whether gate `dst` at layer `ℓ` outputs the negated threshold test. -/
  neg : Fin depth → Fin width → Bool
  /-- Designated output gate at the top layer. -/
  outputGate : Fin width
  /-- Uniform upper bound on the sum of incoming wire weights per gate. -/
  fanInBound : ℕ
  fanIn_le : ∀ ℓ dst, ∑ src : Fin width, wireWeight ℓ dst src ≤ fanInBound

namespace LayeredThresholdCircuit

/-- Value of wire `r` at layer `ℓ` on Boolean input `x : Fin n → Bool`. Layer `0` exposes the
input bits padded by `false`. -/
@[expose] def layerVal {n : ℕ} (C : LayeredThresholdCircuit n) (x : Fin n → Bool) :
    ℕ → Fin C.width → Bool
  | 0, r => if h : r.val < n then x ⟨r.val, h⟩ else false
  | ℓ + 1, r =>
    if h : ℓ < C.depth then
      xor (C.neg ⟨ℓ, h⟩ r)
        (decide (C.thresh ⟨ℓ, h⟩ r ≤
          ∑ src : Fin C.width, C.wireWeight ⟨ℓ, h⟩ r src * (C.layerVal x ℓ src).toNat))
    else false

theorem layerVal_zero {n : ℕ} (C : LayeredThresholdCircuit n) (x : Fin n → Bool)
    (r : Fin C.width) :
    C.layerVal x 0 r = if h : r.val < n then x ⟨r.val, h⟩ else false := rfl

theorem layerVal_succ {n : ℕ} (C : LayeredThresholdCircuit n) (x : Fin n → Bool) (ℓ : ℕ)
    (r : Fin C.width) :
    C.layerVal x (ℓ + 1) r =
      if h : ℓ < C.depth then
        xor (C.neg ⟨ℓ, h⟩ r)
          (decide (C.thresh ⟨ℓ, h⟩ r ≤
            ∑ src : Fin C.width, C.wireWeight ⟨ℓ, h⟩ r src * (C.layerVal x ℓ src).toNat))
      else false := rfl

/-- Boolean output of `C` on input `x : Fin n → Bool`. -/
@[expose] def eval {n : ℕ} (C : LayeredThresholdCircuit n) (x : Fin n → Bool) : Bool :=
  C.layerVal x C.depth C.outputGate

theorem eval_eq {n : ℕ} (C : LayeredThresholdCircuit n) (x : Fin n → Bool) :
    C.eval x = C.layerVal x C.depth C.outputGate := rfl

/-- Total weighted sum feeding gate `(ℓ + 1, r)` on input `x`. -/
@[expose] def gateSum {n : ℕ} (C : LayeredThresholdCircuit n) (x : Fin n → Bool)
    (ℓ : Fin C.depth) (r : Fin C.width) : ℕ :=
  ∑ src : Fin C.width, C.wireWeight ℓ r src * (C.layerVal x ℓ.val src).toNat

theorem gateSum_eq {n : ℕ} (C : LayeredThresholdCircuit n) (x : Fin n → Bool)
    (ℓ : Fin C.depth) (r : Fin C.width) :
    C.gateSum x ℓ r = ∑ src : Fin C.width, C.wireWeight ℓ r src * (C.layerVal x ℓ.val src).toNat :=
  rfl

/-- Local gate transfer function at layer `ℓ + 1`, wire `r`, given weighted sum `a`. -/
@[expose] def gateFn {n : ℕ} (C : LayeredThresholdCircuit n) (ℓ : Fin C.depth) (r : Fin C.width)
    (a : ℕ) : Bool :=
  xor (C.neg ℓ r) (decide (C.thresh ℓ r ≤ a))

theorem gateFn_eq {n : ℕ} (C : LayeredThresholdCircuit n) (ℓ : Fin C.depth) (r : Fin C.width)
    (a : ℕ) : C.gateFn ℓ r a = xor (C.neg ℓ r) (decide (C.thresh ℓ r ≤ a)) := rfl

theorem gateSum_le_fanInBound {n : ℕ} (C : LayeredThresholdCircuit n) (x : Fin n → Bool)
    (ℓ : Fin C.depth) (r : Fin C.width) : C.gateSum x ℓ r ≤ C.fanInBound := by
  calc C.gateSum x ℓ r
      ≤ ∑ src : Fin C.width, C.wireWeight ℓ r src * 1 :=
        Finset.sum_le_sum fun src _ =>
          Nat.mul_le_mul_left _ (by cases C.layerVal x ℓ.val src <;> simp)
    _ = ∑ src : Fin C.width, C.wireWeight ℓ r src := by simp
    _ ≤ C.fanInBound := C.fanIn_le ℓ r

theorem layerVal_succ_eq_gateFn {n : ℕ} (C : LayeredThresholdCircuit n) (x : Fin n → Bool)
    (ℓ : Fin C.depth) (r : Fin C.width) :
    C.layerVal x (ℓ.val + 1) r = C.gateFn ℓ r (C.gateSum x ℓ r) := by
  unfold layerVal gateFn gateSum
  simp only [ℓ.isLt, ↓reduceDIte]

end LayeredThresholdCircuit

/-- Logspace-uniformity witness for a family `C : ∀ n, LayeredThresholdCircuit n` of logarithmic
depth and polynomial width/fan-in. -/
structure UniformTC1Family where
  /-- Layered threshold circuit for each input length `n`. -/
  circ : ∀ n : ℕ, LayeredThresholdCircuit n
  /-- Logarithmic depth constant (`depth ≤ cD * (log2 n + 1)`). -/
  cD : ℕ
  /-- Polynomial upper bound on circuit width. -/
  pW : Polynomial ℕ
  /-- Polynomial upper bound on circuit fan-in. -/
  pF : Polynomial ℕ
  depth_le : ∀ n, (circ n).depth ≤ cD * (Nat.log2 n + 1)
  width_le : ∀ n, (circ n).width ≤ pW.eval n
  fanIn_le : ∀ n, (circ n).fanInBound ≤ pF.eval n
  depth_inSpace :
    ComputableInSpace (fun n => (circ n).depth) encNat encNat (fun n => (encNat n).length)
  width_inSpace :
    ComputableInSpace (fun n => (circ n).width) encNat encNat (fun n => (encNat n).length)
  fanIn_inSpace :
    ComputableInSpace (fun n => (circ n).fanInBound) encNat encNat (fun n => (encNat n).length)
  outGate_inSpace :
    ComputableInSpace (fun n => (circ n).outputGate.val) encNat encNat (fun n => (encNat n).length)
  wireWeight_inSpace :
    ComputableInSpace
      (fun p : ℕ × ℕ × ℕ × ℕ =>
        if h : p.2.1 < (circ p.1).depth ∧ p.2.2.1 < (circ p.1).width ∧
            p.2.2.2 < (circ p.1).width then
          (circ p.1).wireWeight ⟨p.2.1, h.1⟩ ⟨p.2.2.1, h.2.1⟩ ⟨p.2.2.2, h.2.2⟩
        else 0)
      (encPair encNat (encPair encNat (encPair encNat encNat))) encNat
      (fun p => (encPair encNat (encPair encNat (encPair encNat encNat)) p).length)
  thresh_inSpace :
    ComputableInSpace
      (fun p : ℕ × ℕ × ℕ =>
        if h : p.2.1 < (circ p.1).depth ∧ p.2.2 < (circ p.1).width then
          (circ p.1).thresh ⟨p.2.1, h.1⟩ ⟨p.2.2, h.2⟩
        else 0)
      (encPair encNat (encPair encNat encNat)) encNat
      (fun p => (encPair encNat (encPair encNat encNat) p).length)
  neg_inSpace :
    ComputableInSpace
      (fun p : ℕ × ℕ × ℕ =>
        if h : p.2.1 < (circ p.1).depth ∧ p.2.2 < (circ p.1).width then
          (circ p.1).neg ⟨p.2.1, h.1⟩ ⟨p.2.2, h.2⟩
        else false)
      (encPair encNat (encPair encNat encNat)) encBool
      (fun p => (encPair encNat (encPair encNat encNat) p).length)

/-- Logspace-uniform `TC¹`: problems decided by a `UniformTC1Family` on `enc a`. -/
@[expose] def UniformTC1 {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ F : UniformTC1Family, ∀ a : α,
    a ∈ A ↔ (F.circ (enc a).length).eval (fun i => (enc a)[i.val]) = true}

/-! ### Bridge to `Cslib.Circuits.Boolean.TC 1` -/

section BridgeTC1

private theorem sum_map_finRange {W : ℕ} (f : Fin W → ℕ) :
    ((List.finRange W).map f).sum = ∑ i : Fin W, f i := by
  induction W with
  | zero => simp
  | succ W ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (ih fun i => f i.succ)

private theorem sum_fin_list_get {α : Type*} (l : List α) (f : α → ℕ) :
    (∑ i : Fin l.length, f l[i.val]) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, Fin.val_zero,
      Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ih]

private def weightedWireList {W : ℕ} (w : Fin W → ℕ) : List (Fin W) :=
  (List.finRange W).flatMap fun src => List.replicate (w src) src

private theorem length_weightedWireList {W : ℕ} (w : Fin W → ℕ) :
    (weightedWireList w).length = ∑ src : Fin W, w src := by
  unfold weightedWireList
  rw [List.length_flatMap, ← sum_map_finRange]
  simp_rw [List.length_replicate]

private theorem weight_weightedWireList {W : ℕ} (w : Fin W → ℕ) (y : Fin W → Bool) :
    BitString.weight (fun i : Fin (weightedWireList w).length => y (weightedWireList w)[i.val]) =
      ∑ src : Fin W, w src * (y src).toNat := by
  have hwt : ∀ {m : ℕ} (x : BitString m), BitString.weight x = ∑ i : Fin m, (x i).toNat := by
    intro m x
    rw [BitString.weight]
    trans (∑ i : Fin m, if x i = true then 1 else 0)
    · simp [Finset.sum_boole]
    · refine Finset.sum_congr rfl fun i _ => by cases x i <;> rfl
  have hsum_fm : ∀ (l : List (Fin W)) (f : Fin W → List ℕ),
      (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
    intro l f; induction l with
    | nil => rfl
    | cons a as ih => simp [List.flatMap_cons, List.sum_append, ih]
  rw [hwt, sum_fin_list_get (weightedWireList w) (fun src => (y src).toNat)]
  unfold weightedWireList
  rw [List.map_flatMap, hsum_fm, ← sum_map_finRange]
  congr 1
  refine List.map_congr_left fun src _ => ?_
  simp [List.map_replicate, List.sum_replicate, smul_eq_mul]

/-- Single weighted (possibly negated) threshold gate as a `Circuit Threshold.signature W 1`. -/
private def gateToThresholdCircuit {W : ℕ} (w : Fin W → ℕ) (t : ℕ) (neg : Bool) :
    Circuit Threshold.signature W 1 :=
  let L := weightedWireList w
  let base : Circuit Threshold.signature W 1 :=
    Circuit.oneGate (.threshold L.length t) (fun i => L[i.val])
  if neg then (Circuit.oneGate (σ := Threshold.signature) .not (fun _ => 0)).comp base else base

private theorem eval_gateToThresholdCircuit {W : ℕ} (w : Fin W → ℕ) (t : ℕ) (neg : Bool)
    (y : Fin W → Bool) :
    (gateToThresholdCircuit w t neg).eval Threshold.interpretation y 0 =
      xor neg (decide (t ≤ ∑ src : Fin W, w src * (y src).toNat)) := by
  unfold gateToThresholdCircuit
  cases neg with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Circuit.eval_oneGate,
      Threshold.interpretation_threshold, threshold_apply, Bool.false_xor]
    rw [weight_weightedWireList]
  | true =>
    simp only [↓reduceIte, Circuit.eval_comp, Circuit.eval_oneGate, Threshold.interpretation_not,
      Threshold.interpretation_threshold, threshold_apply, Bool.true_xor]
    rw [weight_weightedWireList]

private theorem size_gateToThresholdCircuit_le {W : ℕ} (w : Fin W → ℕ) (t : ℕ) (neg : Bool) :
    (gateToThresholdCircuit w t neg).size ≤ 2 := by
  unfold gateToThresholdCircuit
  cases neg <;> simp [Circuit.size_comp]

private theorem depth_gateToThresholdCircuit_le {W : ℕ} (w : Fin W → ℕ) (t : ℕ) (neg : Bool) :
    (gateToThresholdCircuit w t neg).depth ≤ 2 := by
  unfold gateToThresholdCircuit
  cases neg with
  | false => simp
  | true =>
    exact (Circuit.depth_comp_le _ _).trans (by simp)

/-- Layer-by-layer translation of `C : LayeredThresholdCircuit n` up to layer `k`. -/
private def layerToThresholdCircuit {n : ℕ} (C : LayeredThresholdCircuit n) :
    ℕ → Circuit Threshold.signature n C.width
  | 0 => Circuit.pi fun r =>
    if h : r.val < n then Circuit.wiring Threshold.signature (fun _ => ⟨r.val, h⟩)
    else Circuit.oneGate (σ := Threshold.signature) (.threshold 0 1) Fin.elim0
  | k + 1 =>
    if h : k < C.depth then
      (Circuit.pi fun r =>
        gateToThresholdCircuit (C.wireWeight ⟨k, h⟩ r) (C.thresh ⟨k, h⟩ r) (C.neg ⟨k, h⟩ r)).comp
        (layerToThresholdCircuit C k)
    else Circuit.pi fun _ => Circuit.oneGate (σ := Threshold.signature) (.threshold 0 1) Fin.elim0

private theorem eval_layerToThresholdCircuit {n : ℕ} (C : LayeredThresholdCircuit n)
    (x : Fin n → Bool) :
    ∀ k, (layerToThresholdCircuit C k).eval Threshold.interpretation x = C.layerVal x k
  | 0 => by
    funext r
    simp only [layerToThresholdCircuit, Circuit.eval_pi, LayeredThresholdCircuit.layerVal]
    split_ifs with h
    · rfl
    · simp [Circuit.eval_oneGate, Threshold.interpretation_threshold, threshold_apply,
        BitString.weight]
  | k + 1 => by
    funext r
    simp only [layerToThresholdCircuit, LayeredThresholdCircuit.layerVal]
    split_ifs with h
    · rw [Circuit.eval_comp, eval_layerToThresholdCircuit C x k, Circuit.eval_pi]
      exact eval_gateToThresholdCircuit _ _ _ _
    · simp [Circuit.eval_pi, Circuit.eval_oneGate, Threshold.interpretation_threshold,
        threshold_apply, BitString.weight]

private theorem size_layerToThresholdCircuit_le {n : ℕ} (C : LayeredThresholdCircuit n) :
    ∀ k, (layerToThresholdCircuit C k).size ≤ (2 * k + 1) * C.width
  | 0 => by
    rw [layerToThresholdCircuit, Circuit.size_pi]
    calc ∑ r : Fin C.width, (if h : r.val < n then
            Circuit.wiring Threshold.signature (fun _ => ⟨r.val, h⟩)
          else Circuit.oneGate (σ := Threshold.signature) (.threshold 0 1) Fin.elim0).size
        ≤ ∑ _ : Fin C.width, 1 := Finset.sum_le_sum fun r _ => by split_ifs <;> simp
      _ = (2 * 0 + 1) * C.width := by simp
  | k + 1 => by
    simp only [layerToThresholdCircuit]
    split_ifs with h
    · rw [Circuit.size_comp, Circuit.size_pi]
      have h1 : (∑ r : Fin C.width,
          (gateToThresholdCircuit (C.wireWeight ⟨k, h⟩ r) (C.thresh ⟨k, h⟩ r)
            (C.neg ⟨k, h⟩ r)).size) ≤ 2 * C.width := by
        calc _ ≤ ∑ _ : Fin C.width, 2 := Finset.sum_le_sum fun r _ =>
              size_gateToThresholdCircuit_le _ _ _
          _ = 2 * C.width := by simp [mul_comm]
      have ih := size_layerToThresholdCircuit_le C k
      nlinarith
    · rw [Circuit.size_pi]
      calc ∑ _ : Fin C.width, 1 = C.width := by simp
        _ ≤ (2 * (k + 1) + 1) * C.width := by nlinarith

private theorem depth_layerToThresholdCircuit_le {n : ℕ} (C : LayeredThresholdCircuit n) :
    ∀ k, (layerToThresholdCircuit C k).depth ≤ 2 * k + 1
  | 0 => by
    refine Circuit.depth_pi_le _ fun r => ?_
    split_ifs <;> simp
  | k + 1 => by
    simp only [layerToThresholdCircuit]
    split_ifs with h
    · refine (Circuit.depth_comp_le _ _).trans ?_
      have h1 : (Circuit.pi fun r =>
          gateToThresholdCircuit (C.wireWeight ⟨k, h⟩ r) (C.thresh ⟨k, h⟩ r)
            (C.neg ⟨k, h⟩ r)).depth ≤ 2 :=
        Circuit.depth_pi_le _ fun r => depth_gateToThresholdCircuit_le _ _ _
      have ih := depth_layerToThresholdCircuit_le C k
      omega
    · refine (Circuit.depth_pi_le _ fun _ => by simp : _ ≤ 1).trans (by omega)

/-- Translation of `C : LayeredThresholdCircuit n` into a standard `Circuit Threshold.signature`. -/
def LayeredThresholdCircuit.toThresholdCircuit {n : ℕ} (C : LayeredThresholdCircuit n) :
    Circuit Threshold.signature n 1 :=
  (Circuit.wiring Threshold.signature (fun _ => C.outputGate)).comp
    (layerToThresholdCircuit C C.depth)

theorem LayeredThresholdCircuit.eval_toThresholdCircuit {n : ℕ} (C : LayeredThresholdCircuit n)
    (x : Fin n → Bool) :
    C.toThresholdCircuit.eval Threshold.interpretation x = single C.eval x := by
  funext o
  rw [Subsingleton.elim o 0, toThresholdCircuit, Circuit.eval_comp, eval_layerToThresholdCircuit]
  rfl

/-- Every logspace-uniform `TC¹` language belongs to `Cslib.Circuits.Boolean.TC 1`. -/
theorem UniformTC1_subset_TC1 :
    ∀ L : Language Bool, (L : Set (List Bool)) ∈ UniformTC1 encBits → L ∈ TC 1 := by
  rintro L ⟨F, hL⟩
  have hTh : L ∈ PolylogDepth Threshold.interpretation 1 := by
    refine ⟨2 * F.cD + 1, fun n => (2 * (F.cD * (n + 1)) + 1) * F.pW.eval n, by fun_prop, ?_⟩
    intro n
    refine ⟨(F.circ n).toThresholdCircuit, fun x => ?_, ?_, ?_⟩
    · rw [LayeredThresholdCircuit.eval_toThresholdCircuit]
      funext o
      rw [Subsingleton.elim o 0, single_apply]
      have hmem := hL (List.ofFn x)
      have hgen : ∀ (m : ℕ) (hm : m = n) (y : Fin m → Bool),
          (∀ i : Fin m, y i = x ⟨i.val, hm ▸ i.isLt⟩) →
          (F.circ m).eval y = (F.circ n).eval x := by
        rintro m rfl y hy
        congr 1; funext i; exact hy i
      have hval := hgen (encBits (List.ofFn x)).length (by simp)
        (fun i => (encBits (List.ofFn x))[i.val]) (fun i => by simp [encBits])
      rw [hval] at hmem
      have hslice : L.slice n x = true ↔ List.ofFn x ∈ L := by
        unfold Language.slice; simp
      exact Bool.eq_iff_iff.mpr (hmem.symm.trans hslice.symm)
    · have hd1 : (F.circ n).toThresholdCircuit.depth ≤ 2 * (F.circ n).depth + 1 := by
        unfold LayeredThresholdCircuit.toThresholdCircuit
        exact (Circuit.depth_comp_le _ _).trans (by
          simpa using depth_layerToThresholdCircuit_le (F.circ n) (F.circ n).depth)
      have hd2 := F.depth_le n
      rw [Nat.log2_eq_log_two] at hd2
      simp only [pow_one]
      nlinarith
    · have hs1 : (F.circ n).toThresholdCircuit.size ≤
          (2 * (F.circ n).depth + 1) * (F.circ n).width := by
        unfold LayeredThresholdCircuit.toThresholdCircuit
        rw [Circuit.size_comp, Circuit.size_wiring, add_zero]
        exact size_layerToThresholdCircuit_le (F.circ n) (F.circ n).depth
      have hd : (F.circ n).depth ≤ F.cD * (n + 1) :=
        (F.depth_le n).trans (Nat.mul_le_mul_left _ (by have := Nat.log2_le_self n; omega))
      exact hs1.trans (Nat.mul_le_mul (by omega) (F.width_le n))
  exact DepthClass.subset_of_simulation (fun op =>
    ⟨Threshold.majorityCircuit op, Threshold.computes_majorityCircuit op,
      Threshold.size_majorityCircuit_le op, Threshold.depth_majorityCircuit_le op⟩) hTh

end BridgeTC1

/-! ### `B`-Bit Catalytic Register Algebra and the 8-Step Group-Shift Identity -/

section GroupShiftAlgebra

/-- Bit-width `B = ⌊log₂(F + 1)⌋ + 2` for registers holding weighted sums up to `F`. -/
@[expose] def tcB (F : ℕ) : ℕ := Nat.log2 (F + 1) + 2

/-- Modulus `M = 2 ^ B` for group-shift arithmetic. -/
@[expose] def tcM (F : ℕ) : ℕ := 2 ^ tcB F

theorem tcB_ge_two (F : ℕ) : 2 ≤ tcB F := by unfold tcB; omega

theorem tcM_pos (F : ℕ) : 0 < tcM F := Nat.two_pow_pos _

theorem fanIn_add_one_lt_tcM (F : ℕ) : F + 1 < tcM F := by
  unfold tcM tcB
  have h := Nat.lt_log2_self (n := F + 1)
  rw [pow_succ]
  omega

theorem tcM_le_four_mul (F : ℕ) : tcM F ≤ 4 * (F + 1) := by
  unfold tcM tcB
  have h : 2 ^ Nat.log2 (F + 1) ≤ F + 1 := Nat.log2_self_le (by omega)
  rw [pow_add]
  omega

/-- Bit offset of sum register `S[ℓ, r]` on the catalytic tape (`ℓ < d`, `r < W`). -/
@[expose] def sAddr (W M B ℓ r : ℕ) : ℕ := B * (1 + (ℓ * W + r) * (M + 1))

/-- Bit offset of shift-table entry `T[ℓ, r, u]` (`ℓ < d`, `r < W`, `u < M`). -/
@[expose] def tAddr (W M B ℓ r u : ℕ) : ℕ := B * (1 + (ℓ * W + r) * (M + 1) + 1 + u)

/-- Total catalytic tape bits required for depth `d`, width `W`, fan-in bound `F`. -/
@[expose] def tcCatLen (d W F : ℕ) : ℕ := tcB F * (1 + d * W * (tcM F + 1))

theorem sAddr_add_le {d W F ℓ r : ℕ} (hℓ : ℓ < d) (hr : r < W) :
    sAddr W (tcM F) (tcB F) ℓ r + tcB F ≤ tcCatLen d W F := by
  unfold sAddr tcCatLen
  have h1 : ℓ * W + r + 1 ≤ d * W := by
    have : (ℓ + 1) * W ≤ d * W := Nat.mul_le_mul_right W (by omega)
    nlinarith
  have h2 : 1 + (ℓ * W + r) * (tcM F + 1) + 1 ≤ 1 + d * W * (tcM F + 1) := by
    have hM := tcM_pos F
    nlinarith
  have : tcB F * (1 + (ℓ * W + r) * (tcM F + 1)) + tcB F =
      tcB F * (1 + (ℓ * W + r) * (tcM F + 1) + 1) := by ring
  rw [this]
  exact Nat.mul_le_mul_left _ h2

theorem tAddr_add_le {d W F ℓ r u : ℕ} (hℓ : ℓ < d) (hr : r < W) (hu : u < tcM F) :
    tAddr W (tcM F) (tcB F) ℓ r u + tcB F ≤ tcCatLen d W F := by
  unfold tAddr tcCatLen
  have h1 : ℓ * W + r + 1 ≤ d * W := by
    have : (ℓ + 1) * W ≤ d * W := Nat.mul_le_mul_right W (by omega)
    nlinarith
  have h2 : 1 + (ℓ * W + r) * (tcM F + 1) + 1 + u + 1 ≤ 1 + d * W * (tcM F + 1) := by nlinarith
  have : tcB F * (1 + (ℓ * W + r) * (tcM F + 1) + 1 + u) + tcB F =
      tcB F * (1 + (ℓ * W + r) * (tcM F + 1) + 1 + u + 1) := by ring
  rw [this]
  exact Nat.mul_le_mul_left _ h2

/-- Read a `B`-bit little-endian register at bit offset `base` from `τ`. -/
@[expose] def readReg {catLen : ℕ} (τ : Fin catLen → Bool) (base B : ℕ) : ℕ :=
  ∑ b : Fin B, if h : base + b.val < catLen then (τ ⟨base + b.val, h⟩).toNat * 2 ^ b.val else 0

/-- Write the low `B` bits of `v` at bit offset `base` into `τ`. -/
@[expose] def writeReg {catLen : ℕ} (τ : Fin catLen → Bool) (base B v : ℕ) : Fin catLen → Bool :=
  fun i => if base ≤ i.val ∧ i.val < base + B then Nat.testBit v (i.val - base) else τ i

/-- Add `delta` modulo `2 ^ B` into the `B`-bit register at bit offset `base`. -/
@[expose] def addReg {catLen : ℕ} (τ : Fin catLen → Bool) (base B delta : ℕ) : Fin catLen → Bool :=
  writeReg τ base B ((readReg τ base B + delta) % 2 ^ B)

/-- Signed increment modulo `M`: `+d mod M` when `sgn = true`, `-d mod M` when `sgn = false`. -/
@[expose] def addDelta (sgn : Bool) (M d : ℕ) : ℕ :=
  if sgn then d % M else (M - d % M) % M

theorem readReg_lt {catLen : ℕ} (τ : Fin catLen → Bool) (base B : ℕ) :
    readReg τ base B < 2 ^ B := by
  induction B with
  | zero => simp [readReg]
  | succ B ih =>
    unfold readReg at ih ⊢
    rw [Fin.sum_univ_castSucc, pow_succ]
    have hlast : (if h : base + B < catLen then (τ ⟨base + B, h⟩).toNat * 2 ^ B else 0) ≤
      2 ^ B := by
      split_ifs with h
      · cases τ ⟨base + B, h⟩ <;> simp
      · exact Nat.zero_le _
    dsimp only [Fin.val_castSucc, Fin.val_last]
    omega

private theorem sum_testBit_eq_mod (v B : ℕ) :
    (∑ b : Fin B, (Nat.testBit v b.val).toNat * 2 ^ b.val) = v % 2 ^ B := by
  induction B with
  | zero => simp [Nat.mod_one]
  | succ B ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.testBit_eq_decide_div_mod_eq, Nat.mod_pow_succ]
    cases h : (v / 2 ^ B) % 2 with
    | zero => simp
    | succ k =>
      have hk : k = 0 := by have := Nat.mod_lt (v / 2 ^ B) (by omega : 0 < 2); omega
      subst hk; simp

theorem readReg_writeReg {catLen : ℕ} (τ : Fin catLen → Bool) {base B : ℕ}
    (hb : base + B ≤ catLen) (v : ℕ) :
    readReg (writeReg τ base B v) base B = v % 2 ^ B := by
  unfold readReg
  have heq : ∀ b : Fin B,
      (if h : base + b.val < catLen then
        (writeReg τ base B v ⟨base + b.val, h⟩).toNat * 2 ^ b.val else 0) =
      (Nat.testBit v b.val).toNat * 2 ^ b.val := fun b => by
    have hlt : base + b.val < catLen := by omega
    simp only [hlt, ↓reduceDIte, writeReg]
    have hcond : base ≤ base + b.val ∧ base + b.val < base + B := by omega
    simp [hcond]
  simp_rw [heq]
  exact sum_testBit_eq_mod v B

private theorem testBit_sum_bits {B : ℕ} (f : Fin B → Bool) (k : Fin B) :
    Nat.testBit (∑ b : Fin B, (f b).toNat * 2 ^ b.val) k.val = f k := by
  induction B with
  | zero => exact k.elim0
  | succ B ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlt : (∑ b : Fin B, (f b.castSucc).toNat * 2 ^ b.val) < 2 ^ B := by
      simpa [readReg] using readReg_lt (catLen := B) (fun b : Fin B => f b.castSucc) 0 B
    by_cases hk : k.val < B
    · have hdiv : ((∑ b : Fin B, (f b.castSucc).toNat * 2 ^ b.val) +
          (f (Fin.last B)).toNat * 2 ^ B) / 2 ^ k.val =
          (∑ b : Fin B, (f b.castSucc).toNat * 2 ^ b.val) / 2 ^ k.val +
          (f (Fin.last B)).toNat * 2 ^ (B - k.val) := by
        have hpow : 2 ^ B = 2 ^ (B - k.val) * 2 ^ k.val := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k.val)]
      have heven : 2 ∣ 2 ^ (B - k.val) := dvd_pow_self 2 (by omega)
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
      obtain ⟨q, hq⟩ := heven
      rw [hq, show (f (Fin.last B)).toNat * (2 * q) = ((f (Fin.last B)).toNat * q) * 2 by ring,
        Nat.add_mul_mod_self_right, ← Nat.testBit_eq_decide_div_mod_eq]
      exact ih (fun b => f b.castSucc) ⟨k.val, hk⟩
    · have hkB : k = Fin.last B := Fin.ext (by dsimp only [Fin.val_last]; omega)
      subst hkB
      simp only [Fin.val_last]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos B),
        Nat.div_eq_of_lt hlt, zero_add]
      cases f (Fin.last B) <;> simp

theorem writeReg_readReg {catLen : ℕ} (τ : Fin catLen → Bool) {base B : ℕ}
    (hb : base + B ≤ catLen) :
    writeReg τ base B (readReg τ base B) = τ := by
  funext ⟨i, hi⟩
  unfold writeReg
  split_ifs with h
  · dsimp only at h
    let f : Fin B → Bool := fun b => τ ⟨base + b.val, by omega⟩
    have hsum : readReg τ base B = ∑ b : Fin B, (f b).toNat * 2 ^ b.val := by
      unfold readReg
      refine Finset.sum_congr rfl fun b _ => ?_
      have hlt : base + b.val < catLen := by omega
      simp [hlt, f]
    rw [hsum]
    have htb := testBit_sum_bits f ⟨i - base, by omega⟩
    dsimp only [f] at htb
    rw [htb]
    congr 1; exact Fin.ext (by dsimp only; omega)
  · rfl

theorem readReg_addReg {catLen : ℕ} (τ : Fin catLen → Bool) {base B : ℕ}
    (hb : base + B ≤ catLen) (d : ℕ) :
    readReg (addReg τ base B d) base B = (readReg τ base B + d) % 2 ^ B := by
  unfold addReg
  rw [readReg_writeReg τ hb, Nat.mod_mod]

theorem writeReg_writeReg {catLen : ℕ} (τ : Fin catLen → Bool) (base B v₁ v₂ : ℕ) :
    writeReg (writeReg τ base B v₁) base B v₂ = writeReg τ base B v₂ := by
  funext i; unfold writeReg; split_ifs <;> rfl

theorem addReg_addReg {catLen : ℕ} (τ : Fin catLen → Bool) {base B : ℕ}
    (hb : base + B ≤ catLen) (d₁ d₂ : ℕ) :
    addReg (addReg τ base B d₁) base B d₂ = addReg τ base B (d₁ + d₂) := by
  unfold addReg
  rw [readReg_writeReg τ hb, writeReg_writeReg]
  congr 1
  rw [Nat.mod_mod, Nat.add_mod ((readReg τ base B + d₁) % 2 ^ B) d₂, Nat.mod_mod, ← Nat.add_mod,
    Nat.add_assoc]

theorem addReg_eq_of_mod_eq {catLen : ℕ} (τ : Fin catLen → Bool) (base B : ℕ) {d₁ d₂ : ℕ}
    (h : d₁ % 2 ^ B = d₂ % 2 ^ B) :
    addReg τ base B d₁ = addReg τ base B d₂ := by
  unfold addReg
  rw [Nat.add_mod, h, ← Nat.add_mod]

theorem addReg_zero {catLen : ℕ} (τ : Fin catLen → Bool) {base B : ℕ}
    (hb : base + B ≤ catLen) :
    addReg τ base B 0 = τ := by
  unfold addReg
  rw [Nat.add_zero, Nat.mod_eq_of_lt (readReg_lt τ base B)]
  exact writeReg_readReg τ hb

theorem readReg_writeReg_disjoint {catLen : ℕ} (τ : Fin catLen → Bool) {b₁ b₂ B : ℕ}
    (hdisj : b₁ + B ≤ b₂ ∨ b₂ + B ≤ b₁) (v : ℕ) :
    readReg (writeReg τ b₁ B v) b₂ B = readReg τ b₂ B := by
  unfold readReg
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · unfold writeReg
    have hnot : ¬ (b₁ ≤ b₂ + k.val ∧ b₂ + k.val < b₁ + B) := by omega
    simp [hnot]
  · rfl

theorem readReg_addReg_disjoint {catLen : ℕ} (τ : Fin catLen → Bool) {b₁ b₂ B : ℕ}
    (hdisj : b₁ + B ≤ b₂ ∨ b₂ + B ≤ b₁) (d : ℕ) :
    readReg (addReg τ b₁ B d) b₂ B = readReg τ b₂ B :=
  readReg_writeReg_disjoint τ hdisj _

theorem addReg_comm_disjoint {catLen : ℕ} (τ : Fin catLen → Bool) {b₁ b₂ B : ℕ}
    (hdisj : b₁ + B ≤ b₂ ∨ b₂ + B ≤ b₁) (d₁ d₂ : ℕ) :
    addReg (addReg τ b₁ B d₁) b₂ B d₂ = addReg (addReg τ b₂ B d₂) b₁ B d₁ := by
  unfold addReg
  rw [readReg_writeReg_disjoint τ hdisj, readReg_writeReg_disjoint τ hdisj.symm]
  funext ⟨i, hi⟩
  unfold writeReg
  split_ifs <;> first | rfl | omega

theorem addReg_lsb {catLen : ℕ} (τ : Fin catLen → Bool) {base B : ℕ} (hB : 1 ≤ B)
    (hb : base + B ≤ catLen) (b : Bool) :
    addReg τ base B b.toNat ⟨base, by omega⟩ = xor (τ ⟨base, by omega⟩) b := by
  unfold addReg writeReg
  have hcond : base ≤ base ∧ base < base + B := by omega
  simp only [hcond, and_self, ↓reduceIte, Nat.sub_self, Nat.testBit_zero]
  have heven : 2 ∣ 2 ^ B := dvd_pow_self 2 (by omega)
  have hmod2 : ((readReg τ base B + b.toNat) % 2 ^ B) % 2 =
      (readReg τ base B + b.toNat) % 2 := Nat.mod_mod_of_dvd _ heven
  have hlsb : readReg τ base B % 2 = (τ ⟨base, by omega⟩).toNat := by
    have htb : Nat.testBit (readReg τ base B) 0 = τ ⟨base, by omega⟩ := by
      have hw := congrFun (writeReg_readReg τ hb) ⟨base, by omega⟩
      unfold writeReg at hw
      simpa [hcond] using hw
    rw [Nat.testBit_zero] at htb
    cases h : τ ⟨base, by omega⟩ <;> simp_all
  rw [hmod2, Nat.add_mod, hlsb]
  cases h1 : τ ⟨base, by omega⟩ <;> cases b <;> rfl

theorem addDelta_add_cancel (sgn : Bool) {M : ℕ} (hM : 0 < M) (d : ℕ) :
    (addDelta sgn M d + addDelta (!sgn) M d) % M = 0 := by
  have hlt := Nat.mod_lt d hM
  cases sgn with
  | true =>
    simp only [addDelta, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    rw [Nat.add_mod_mod, Nat.add_sub_of_le hlt.le, Nat.mod_self]
  | false =>
    simp only [addDelta, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [Nat.mod_add_mod, Nat.sub_add_cancel hlt.le, Nat.mod_self]

theorem addDelta_mod (sgn : Bool) {M : ℕ} (hM : 0 < M) (d₁ d₂ : ℕ) :
    (addDelta sgn M d₁ + addDelta sgn M d₂) % M = addDelta sgn M (d₁ + d₂) % M := by
  cases sgn with
  | true => simp [addDelta, Nat.add_mod]
  | false =>
    simp only [addDelta, Bool.false_eq_true, ↓reduceIte]
    have h1 := Nat.mod_lt d₁ hM
    have h2 := Nat.mod_lt d₂ hM
    have h12 := Nat.mod_lt (d₁ + d₂) hM
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mod_mod]
    have hsum : ((M - d₁ % M) + (M - d₂ % M) + (d₁ + d₂) % M) % M = 0 := by
      have heq : (M - d₁ % M) + (M - d₂ % M) + (d₁ % M + d₂ % M) = 2 * M := by omega
      calc ((M - d₁ % M) + (M - d₂ % M) + (d₁ + d₂) % M) % M
          = (((M - d₁ % M) + (M - d₂ % M)) % M + (d₁ + d₂) % M % M) % M := Nat.add_mod _ _ _
        _ = (((M - d₁ % M) + (M - d₂ % M)) % M + (d₁ % M + d₂ % M) % M) % M := by
            rw [Nat.mod_mod, Nat.add_mod d₁ d₂]
        _ = ((M - d₁ % M) + (M - d₂ % M) + (d₁ % M + d₂ % M)) % M := (Nat.add_mod _ _ _).symm
        _ = (2 * M) % M := by rw [heq]
        _ = 0 := Nat.mul_mod_left 2 M
    by_cases hz : (d₁ + d₂) % M = 0
    · rw [hz, Nat.add_zero] at hsum
      rw [hz, Nat.sub_zero, Nat.mod_self]
      exact hsum
    · have hmod := hsum
      rw [Nat.add_mod, Nat.mod_eq_of_lt h12] at hmod
      have hltA := Nat.mod_lt ((M - d₁ % M) + (M - d₂ % M)) hM
      have hdiv : M ∣ ((M - d₁ % M) + (M - d₂ % M)) % M + (d₁ + d₂) % M :=
        Nat.dvd_of_mod_eq_zero hmod
      obtain ⟨q, hq⟩ := hdiv
      have hq1 : q = 1 := by
        rcases q with _ | _ | q'
        · omega
        · rfl
        · nlinarith
      rw [hq1, mul_one] at hq
      rw [Nat.mod_eq_of_lt (by omega : M - (d₁ + d₂) % M < M)]
      omega

/-- Pure register-level specification of `AddLayer(ℓ, sgn)`: adds `sgn * ∑_r w_{ℓ, j, r} val(ℓ, r)`
into `S[ℓ, j]` for each `j < W` (when `ℓ < d`), or adds `sgn * val(d, outputGate)` into `Out`
(when `ℓ = d`). -/
@[expose] def addLayerSpec {n : ℕ} (C : LayeredThresholdCircuit n) (x : Fin n → Bool) {catLen : ℕ}
    (ℓ : ℕ) (sgn : Bool) (τ : Fin catLen → Bool) : Fin catLen → Bool :=
  let B := tcB C.fanInBound
  let M := tcM C.fanInBound
  if h : ℓ < C.depth then
    Fin.foldl C.width
      (fun t j => addReg t (sAddr C.width M B ℓ j.val) B
        (addDelta sgn M (C.gateSum x ⟨ℓ, h⟩ j))) τ
  else
    addReg τ 0 B (addDelta sgn M (C.eval x).toNat)

/-- Phase 0/2 macro: for every `r < W`, add `delta` into `T[ℓ', r, (M - S[ℓ', r]) % M]`. -/
@[expose] def shiftTableStep {n : ℕ} (C : LayeredThresholdCircuit n) {catLen : ℕ}
    (ℓ' delta : ℕ) (τ : Fin catLen → Bool) : Fin catLen → Bool :=
  let B := tcB C.fanInBound
  let M := tcM C.fanInBound
  Fin.foldl C.width (fun t r =>
    let s := readReg t (sAddr C.width M B ℓ' r.val) B
    addReg t (tAddr C.width M B ℓ' r.val ((M - s) % M)) B delta) τ

/-- Phase 1/3 macro: for every `r < W` and `a < M` with `gateFn ℓ' r a = true`, fan out
`effSgn * T[ℓ', r, (a + M - S[ℓ', r]) % M]` into layer `ℓ' + 1`'s targets (`S[ℓ' + 1, j]` or
`Out`). -/
@[expose] def fanOutStep {n : ℕ} (C : LayeredThresholdCircuit n) {catLen : ℕ}
    (ℓ' : Fin C.depth) (effSgn : Bool) (τ : Fin catLen → Bool) : Fin catLen → Bool :=
  let B := tcB C.fanInBound
  let M := tcM C.fanInBound
  Fin.foldl C.width (fun t r =>
    let s := readReg t (sAddr C.width M B ℓ'.val r.val) B
    Fin.foldl M (fun t' a =>
      if C.gateFn ℓ' r a.val then
        let tv := readReg t' (tAddr C.width M B ℓ'.val r.val ((a.val + M - s) % M)) B
        if hnext : ℓ'.val + 1 < C.depth then
          Fin.foldl C.width (fun t'' j =>
            addReg t'' (sAddr C.width M B (ℓ'.val + 1) j.val) B
              (addDelta effSgn M (C.wireWeight ⟨ℓ'.val + 1, hnext⟩ j r * tv))) t'
        else if r = C.outputGate then
          addReg t' 0 B (addDelta effSgn M tv)
        else t'
      else t') t) τ


end GroupShiftAlgebra

section GroupShiftAPI

theorem tcB_eq (F : ℕ) : tcB F = Nat.log2 (F + 1) + 2 := rfl

theorem sAddr_eq (W M B ℓ r : ℕ) : sAddr W M B ℓ r = B * (1 + (ℓ * W + r) * (M + 1)) := rfl

theorem tAddr_eq (W M B ℓ r u : ℕ) : tAddr W M B ℓ r u = B * (1 + (ℓ * W + r) * (M + 1) + 1 + u) :=
  rfl

theorem tcCatLen_eq (d W F : ℕ) : tcCatLen d W F = tcB F * (1 + d * W * (tcM F + 1)) := rfl

theorem readReg_eq {catLen : ℕ} (τ : Fin catLen → Bool) (base B : ℕ) :
    readReg τ base B =
      ∑ b : Fin B, if h : base + b.val < catLen then (τ ⟨base + b.val, h⟩).toNat * 2 ^ b.val
        else 0 := rfl

theorem writeReg_eq {catLen : ℕ} (τ : Fin catLen → Bool) (base B v : ℕ) (i : Fin catLen) :
    writeReg τ base B v i =
      if base ≤ i.val ∧ i.val < base + B then Nat.testBit v (i.val - base) else τ i := rfl

theorem addReg_eq {catLen : ℕ} (τ : Fin catLen → Bool) (base B delta : ℕ) :
    addReg τ base B delta = writeReg τ base B ((readReg τ base B + delta) % 2 ^ B) := rfl

theorem addDelta_eq (sgn : Bool) (M d : ℕ) :
    addDelta sgn M d = if sgn then d % M else (M - d % M) % M := rfl

theorem addLayerSpec_eq {n : ℕ} (C : LayeredThresholdCircuit n) (x : Fin n → Bool) {catLen : ℕ}
    (ℓ : ℕ) (sgn : Bool) (τ : Fin catLen → Bool) :
    addLayerSpec C x ℓ sgn τ =
      let B := tcB C.fanInBound; let M := tcM C.fanInBound
      if h : ℓ < C.depth then
        Fin.foldl C.width
          (fun t j => addReg t (sAddr C.width M B ℓ j.val) B
            (addDelta sgn M (C.gateSum x ⟨ℓ, h⟩ j))) τ
      else addReg τ 0 B (addDelta sgn M (C.eval x).toNat) := rfl

theorem shiftTableStep_eq {n : ℕ} (C : LayeredThresholdCircuit n) {catLen : ℕ}
    (ℓ' delta : ℕ) (τ : Fin catLen → Bool) :
    shiftTableStep C ℓ' delta τ =
      let B := tcB C.fanInBound; let M := tcM C.fanInBound
      Fin.foldl C.width (fun t r =>
        let s := readReg t (sAddr C.width M B ℓ' r.val) B
        addReg t (tAddr C.width M B ℓ' r.val ((M - s) % M)) B delta) τ := rfl

theorem fanOutStep_eq {n : ℕ} (C : LayeredThresholdCircuit n) {catLen : ℕ}
    (ℓ' : Fin C.depth) (effSgn : Bool) (τ : Fin catLen → Bool) :
    fanOutStep C ℓ' effSgn τ =
      let B := tcB C.fanInBound; let M := tcM C.fanInBound
      Fin.foldl C.width (fun t r =>
        let s := readReg t (sAddr C.width M B ℓ'.val r.val) B
        Fin.foldl M (fun t' a =>
          if C.gateFn ℓ' r a.val then
            let tv := readReg t' (tAddr C.width M B ℓ'.val r.val ((a.val + M - s) % M)) B
            if hnext : ℓ'.val + 1 < C.depth then
              Fin.foldl C.width (fun t'' j =>
                addReg t'' (sAddr C.width M B (ℓ'.val + 1) j.val) B
                  (addDelta effSgn M (C.wireWeight ⟨ℓ'.val + 1, hnext⟩ j r * tv))) t'
            else if r = C.outputGate then addReg t' 0 B (addDelta effSgn M tv)
            else t'
          else t') t) τ := rfl

end GroupShiftAPI

end Papers.arxiv_2512_09374
