module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Bäumer, David Sutter, Stefan Woerner,
   "Approximate Quantum Fourier Transform in Logarithmic Depth on a Line", arXiv:2504.20832,
   https://arxiv.org/abs/2504.20832. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Papers.arxiv_2504_20832.LocalRouting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd-Ancilla 1D Dynamic Long-Range CNOT Gadget on a Stride-`s` Bus

This module implements the odd-intermediate-ancilla 1D dynamic long-range CNOT gadget
(`cnotBusOddGadget`) across arbitrary strictly increasing wires `f : Fin (2 * r + 3) ↪ Fin W`,
following Bäumer et al. (2024) as used in Elisa Bäumer, David Sutter, and Stefan Woerner,
*"Approximate Quantum Fourier Transform in Logarithmic Depth on a Line"* (`arXiv:2504.20832`,
Section 2.4, `lem_add`).

## Main definitions

* `busWire`, `busAncSet`: stride-`s` clean teleportation bus wires `s * m + (s - 1)`.
* `cnotBusOddGadget`: constant-depth `OneRoundGadget W` implementing `CNOT(f 0 → f (2*r + 2))`
  using `2*r + 1` intermediate ancillas `f 1, ..., f (2*r + 1)` initialized to `|0⟩` and reset to
  `|0⟩` in depth `≤ 8 * s + 3` when adjacent hops are at most `s`.

## Main results

* `supp_cnotBusOddGadget`, `meas_cnotBusOddGadget`, `depth_cnotBusOddGadget`: support,
  measurement-wire set, and `O(s)` depth bounds.
* `cnotBusOddGadget_implementsExact`: exact Kraus proportionality `ImplementsExact` for
  `cnotUnitary (f 0) (f (2*r + 2))`.
-/

public section

namespace Papers.arxiv_2504_20832

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder

/-- Bus wire index for block `m` under stride `s ≥ 1`: wire `s * m + (s - 1)`. -/
def busWire {W : ℕ} (s m : ℕ) (h : s * m + (s - 1) < W) : Fin W :=
  ⟨s * m + (s - 1), h⟩

theorem busWire_val {W : ℕ} (s m : ℕ) (h : s * m + (s - 1) < W) :
    (busWire s m h).val = s * m + (s - 1) := by rfl

/-- The clean teleportation bus ancilla set `{s * m + (s - 1) | m < n}` on `s * n` qubits. -/
def busAncSet (s n : ℕ) (hs : 1 ≤ s) : Finset (Fin (s * n)) :=
  Finset.univ.image fun m : Fin n =>
    busWire s m.val (by
      have hm := m.isLt
      have h1 : s * (m.val + 1) ≤ s * n := Nat.mul_le_mul_left s hm
      rw [Nat.mul_add, Nat.mul_one] at h1; omega)

theorem mem_busAncSet_iff {s n : ℕ} (hs : 1 ≤ s) (q : Fin (s * n)) :
    q ∈ busAncSet s n hs ↔
      ∃ m : Fin n, q = ⟨s * m.val + (s - 1), by
        have hm := m.isLt
        have h1 : s * (m.val + 1) ≤ s * n := Nat.mul_le_mul_left s hm
        rw [Nat.mul_add, Nat.mul_one] at h1; omega⟩ := by
  simp [busAncSet, busWire, eq_comm]

private theorem mem_support_mergeList {W : ℕ} (Cs : List (LineCircuit W))
    (h : Cs.Pairwise fun C₁ C₂ => Disjoint C₁.support C₂.support) (q : Fin W)
    (hq : q ∈ (LineCircuit.mergeList Cs h).support) : ∃ C ∈ Cs, q ∈ C.support := by
  rw [LineCircuit.support_mergeList] at hq
  induction Cs with
  | nil => simp at hq
  | cons C rest ih =>
    simp only [List.foldr_cons, Finset.mem_union] at hq
    rcases hq with h1 | h2
    · exact ⟨C, List.mem_cons_self, h1⟩
    · obtain ⟨C', hC', hqC'⟩ := ih (List.pairwise_cons.mp h).2 h2
      exact ⟨C', List.mem_cons_of_mem _ hC', hqC'⟩

private theorem mono_le_of_step {W m : ℕ} (f : Fin (m + 1) ↪ Fin W)
    (hmono : ∀ i : Fin m, (f i.castSucc).val < (f i.succ).val)
    (a b : Fin (m + 1)) (hab : a.val ≤ b.val) : (f a).val ≤ (f b).val := by
  have haux : ∀ d (k : ℕ) (hk : k + d < m + 1), (f ⟨k, by omega⟩).val ≤ (f ⟨k + d, hk⟩).val := by
    intro d
    induction d with
    | zero => intro k hk; exact le_rfl
    | succ d ih =>
      intro k hk
      exact le_trans (ih k (by omega)) (le_of_lt (hmono ⟨k + d, by omega⟩))
  have h1 := haux (b.val - a.val) a.val (by omega)
  have heq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (m + 1)) = b :=
    Fin.ext (by dsimp only; omega)
  simpa [heq] using h1

private theorem mono_lt_of_step {W m : ℕ} (f : Fin (m + 1) ↪ Fin W)
    (hmono : ∀ i : Fin m, (f i.castSucc).val < (f i.succ).val)
    (a b : Fin (m + 1)) (hab : a.val < b.val) : (f a).val < (f b).val :=
  lt_of_lt_of_le (hmono ⟨a.val, by omega⟩)
    (mono_le_of_step f hmono ⟨a.val + 1, by omega⟩ b (by dsimp only; omega))

private def cnotBusOddOdds {W r : ℕ} (f : Fin (2 * r + 3) ↪ Fin W) : List (Fin W) :=
  (List.finRange (r + 1)).map fun j => f ⟨2 * j.val + 1, by omega⟩

private theorem cnotBusOddOdds_nodup {W r : ℕ} (f : Fin (2 * r + 3) ↪ Fin W) :
    (cnotBusOddOdds f).Nodup := by
  rw [cnotBusOddOdds, List.nodup_map_iff_inj_on (List.nodup_finRange (r + 1))]
  intro j₁ _ j₂ _ h
  exact Fin.ext (by have := congrArg Fin.val (f.injective h); dsimp only at this; omega)

private def cnotBusOddEvens {W r : ℕ} (f : Fin (2 * r + 3) ↪ Fin W) : List (Fin W) :=
  (List.finRange r).map fun j => f ⟨2 * j.val + 2, by omega⟩

private theorem cnotBusOddEvens_nodup {W r : ℕ} (f : Fin (2 * r + 3) ↪ Fin W) :
    (cnotBusOddEvens f).Nodup := by
  rw [cnotBusOddEvens, List.nodup_map_iff_inj_on (List.nodup_finRange r)]
  intro j₁ _ j₂ _ h
  exact Fin.ext (by have := congrArg Fin.val (f.injective h); dsimp only at this; omega)

private noncomputable def cnotBusOddCnot2List {W r : ℕ} (f : Fin (2 * r + 3) ↪ Fin W)
    (hmono : ∀ i : Fin (2 * r + 2), (f i.castSucc).val < (f i.succ).val) :
    List (LineCircuit W) :=
  (List.finRange (r + 1)).map fun j =>
    gateSpanCircuit (f ⟨2 * j.val + 1, by omega⟩).val (f ⟨2 * j.val + 2, by omega⟩).val
      (mono_lt_of_step f hmono ⟨2 * j.val + 1, by omega⟩ ⟨2 * j.val + 2, by omega⟩
        (by dsimp only; omega))
      (f ⟨2 * j.val + 2, by omega⟩).isLt Gate.cnot

private theorem cnotBusOddCnot2List_disj {W r : ℕ} (f : Fin (2 * r + 3) ↪ Fin W)
    (hmono : ∀ i : Fin (2 * r + 2), (f i.castSucc).val < (f i.succ).val) :
    (cnotBusOddCnot2List f hmono).Pairwise fun C₁ C₂ => Disjoint C₁.support C₂.support := by
  rw [cnotBusOddCnot2List, List.pairwise_map]
  refine (List.pairwise_lt_finRange (r + 1)).imp fun {j₁ j₂} hlt => ?_
  rw [Finset.disjoint_left]; intro q hq1 hq2
  have hb1 := support_gateSpanCircuit _ _ _ _ _ q hq1
  have hb2 := support_gateSpanCircuit _ _ _ _ _ q hq2
  have hgap := mono_lt_of_step f hmono ⟨2 * j₁.val + 2, by omega⟩ ⟨2 * j₂.val + 1, by omega⟩
    (by dsimp only; omega)
  omega

private noncomputable def cnotBusOddCnot3List {W r : ℕ} (f : Fin (2 * r + 3) ↪ Fin W)
    (hmono : ∀ i : Fin (2 * r + 2), (f i.castSucc).val < (f i.succ).val) :
    List (LineCircuit W) :=
  (List.finRange (r + 1)).map fun j =>
    gateSpanCircuit (f ⟨2 * j.val, by omega⟩).val (f ⟨2 * j.val + 1, by omega⟩).val
      (mono_lt_of_step f hmono ⟨2 * j.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩
        (by dsimp only; omega))
      (f ⟨2 * j.val + 1, by omega⟩).isLt Gate.cnot

private theorem cnotBusOddCnot3List_disj {W r : ℕ} (f : Fin (2 * r + 3) ↪ Fin W)
    (hmono : ∀ i : Fin (2 * r + 2), (f i.castSucc).val < (f i.succ).val) :
    (cnotBusOddCnot3List f hmono).Pairwise fun C₁ C₂ => Disjoint C₁.support C₂.support := by
  rw [cnotBusOddCnot3List, List.pairwise_map]
  refine (List.pairwise_lt_finRange (r + 1)).imp fun {j₁ j₂} hlt => ?_
  rw [Finset.disjoint_left]; intro q hq1 hq2
  have hb1 := support_gateSpanCircuit _ _ _ _ _ q hq1
  have hb2 := support_gateSpanCircuit _ _ _ _ _ q hq2
  have hgap := mono_lt_of_step f hmono ⟨2 * j₁.val + 1, by omega⟩ ⟨2 * j₂.val, by omega⟩
    (by dsimp only; omega)
  omega

/-- Odd-intermediate-ancilla 1D dynamic long-range CNOT gadget on wires `f 0 → f (2*r + 2)`
using intermediate bus wires `f 1, ..., f (2*r + 1)` (all initialized to `|0⟩` and reset to `|0⟩`).
Achieves constant depth `≤ 8 * s + 4` when adjacent bus wires satisfy `f(i+1) - f(i) ≤ s`. -/
noncomputable def cnotBusOddGadget {W r : ℕ} (f : Fin (2 * r + 3) ↪ Fin W)
    (hmono : ∀ i : Fin (2 * r + 2), (f i.castSucc).val < (f i.succ).val) : OneRoundGadget W :=
  let layer1 : LineCircuit W :=
    [singleQubitLayer (cnotBusOddOdds f) (cnotBusOddOdds_nodup f) fun _ => Gate.hadamard]
  let layer4 : LineCircuit W :=
    [singleQubitLayer (cnotBusOddEvens f) (cnotBusOddEvens_nodup f) fun _ => Gate.hadamard]
  let measSet : Finset (Fin W) :=
    Finset.univ.image fun j : Fin (2 * r + 1) => f ⟨j.val + 1, by omega⟩
  let allWires : List (Fin W) := (List.finRange (2 * r + 3)).map fun i => f i
  have hnd_all : allWires.Nodup := (List.nodup_finRange (2 * r + 3)).map f.injective
  let suppSet : Finset (Fin W) := Finset.Icc (f 0) (f ⟨2 * r + 2, by omega⟩)
  { supp := suppSet
    pre := layer1 ++ LineCircuit.mergeList (cnotBusOddCnot2List f hmono)
        (cnotBusOddCnot2List_disj f hmono) ++
      LineCircuit.mergeList (cnotBusOddCnot3List f hmono)
        (cnotBusOddCnot3List_disj f hmono) ++ layer4
    meas := measSet
    corr := fun m =>
      let xorOdds : Bool := (List.finRange (r + 1)).foldl
        (fun acc j => acc ^^ m ⟨f ⟨2 * j.val + 1, by omega⟩,
          Finset.mem_image.mpr ⟨⟨2 * j.val, by omega⟩, Finset.mem_univ _, rfl⟩⟩) false
      let xorEvens : Bool := (List.finRange r).foldl
        (fun acc j => acc ^^ m ⟨f ⟨2 * j.val + 2, by omega⟩,
          Finset.mem_image.mpr ⟨⟨2 * j.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩⟩) false
      [singleQubitLayer allWires hnd_all fun q =>
        if q = f 0 then if xorEvens then Gate.pauliZ else 1
        else if q = f ⟨2 * r + 2, by omega⟩ then if xorOdds then Gate.not else 1
        else if hq : q ∈ measSet then if m ⟨q, hq⟩ then Gate.not else 1
        else 1]
    hpre := by
      intro q hq
      simp only [LineCircuit.support_append, Finset.mem_union] at hq
      simp only [suppSet, Finset.mem_Icc, Fin.le_def]
      rcases hq with ((hq1 | hq2) | hq3) | hq4
      · rw [LineCircuit.support_cons, LineCircuit.support_nil, Finset.union_empty,
          support_singleQubitLayer, cnotBusOddOdds] at hq1
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq1
        exact ⟨mono_le_of_step f hmono 0 _ (Nat.zero_le _),
          mono_le_of_step f hmono _ ⟨2 * r + 2, by omega⟩ (by dsimp only; omega)⟩
      · obtain ⟨C, hC, hqC⟩ := mem_support_mergeList _ _ q hq2
        rw [cnotBusOddCnot2List] at hC
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC
        have hb := support_gateSpanCircuit _ _ _ _ _ q hqC
        exact ⟨le_trans (mono_le_of_step f hmono 0 _ (Nat.zero_le _)) hb.1,
          le_trans hb.2 (mono_le_of_step f hmono _ ⟨2 * r + 2, by omega⟩ (by dsimp only; omega))⟩
      · obtain ⟨C, hC, hqC⟩ := mem_support_mergeList _ _ q hq3
        rw [cnotBusOddCnot3List] at hC
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC
        have hb := support_gateSpanCircuit _ _ _ _ _ q hqC
        exact ⟨le_trans (mono_le_of_step f hmono 0 _ (Nat.zero_le _)) hb.1,
          le_trans hb.2 (mono_le_of_step f hmono _ ⟨2 * r + 2, by omega⟩ (by dsimp only; omega))⟩
      · rw [LineCircuit.support_cons, LineCircuit.support_nil, Finset.union_empty,
          support_singleQubitLayer, cnotBusOddEvens] at hq4
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq4
        exact ⟨mono_le_of_step f hmono 0 _ (Nat.zero_le _),
          mono_le_of_step f hmono _ ⟨2 * r + 2, by omega⟩ (by dsimp only; omega)⟩
    hmeas := by
      intro q hq
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
      simp only [suppSet, Finset.mem_Icc, Fin.le_def]
      exact ⟨mono_le_of_step f hmono 0 _ (Nat.zero_le _),
        mono_le_of_step f hmono _ ⟨2 * r + 2, by omega⟩ (by dsimp only; omega)⟩
    hcorr := fun m q hq => by
      rw [LineCircuit.support_cons, LineCircuit.support_nil, Finset.union_empty,
        support_singleQubitLayer] at hq
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
      simp only [suppSet, Finset.mem_Icc, Fin.le_def]
      exact ⟨mono_le_of_step f hmono 0 i (Nat.zero_le _),
        mono_le_of_step f hmono i ⟨2 * r + 2, by omega⟩ (by dsimp only; omega)⟩ }

theorem supp_cnotBusOddGadget {W r : ℕ} (f : Fin (2 * r + 3) ↪ Fin W)
    (hmono : ∀ i : Fin (2 * r + 2), (f i.castSucc).val < (f i.succ).val) :
    (cnotBusOddGadget f hmono).supp = Finset.Icc (f 0) (f ⟨2 * r + 2, by omega⟩) := by
  rfl

theorem meas_cnotBusOddGadget {W r : ℕ} (f : Fin (2 * r + 3) ↪ Fin W)
    (hmono : ∀ i : Fin (2 * r + 2), (f i.castSucc).val < (f i.succ).val) :
    (cnotBusOddGadget f hmono).meas =
      Finset.univ.image fun j : Fin (2 * r + 1) => f ⟨j.val + 1, by omega⟩ := by
  rfl

theorem depth_cnotBusOddGadget {W r s : ℕ} (f : Fin (2 * r + 3) ↪ Fin W)
    (hmono : ∀ i : Fin (2 * r + 2), (f i.castSucc).val < (f i.succ).val)
    (hstep : ∀ i : Fin (2 * r + 2), (f i.succ).val - (f i.castSucc).val ≤ s) :
    (cnotBusOddGadget f hmono).pre.depth ≤ 8 * s + 2 ∧
    ∀ m, ((cnotBusOddGadget f hmono).corr m).depth ≤ 1 := by
  constructor
  · unfold cnotBusOddGadget; dsimp only
    simp only [LineCircuit.depth_append, LineCircuit.depth_cons, LineCircuit.depth_nil]
    have h2 : (LineCircuit.mergeList (cnotBusOddCnot2List f hmono)
        (cnotBusOddCnot2List_disj f hmono)).depth ≤ 4 * s := by
      refine LineCircuit.depth_mergeList_le _ _ (4 * s) fun C hC => ?_
      rw [cnotBusOddCnot2List] at hC
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC
      have hd := depth_gateSpanCircuit_le (W := W)
        (f ⟨2 * j.val + 1, by omega⟩).val (f ⟨2 * j.val + 2, by omega⟩).val
        (mono_lt_of_step f hmono ⟨2 * j.val + 1, by omega⟩ ⟨2 * j.val + 2, by omega⟩
          (by dsimp only; omega))
        (f ⟨2 * j.val + 2, by omega⟩).isLt Gate.cnot
      have hs := hstep ⟨2 * j.val + 1, by omega⟩
      have hc1 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * r + 2)).castSucc =
          ⟨2 * j.val + 1, by omega⟩ := rfl
      have hc2 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * r + 2)).succ =
          ⟨2 * j.val + 2, by omega⟩ := rfl
      rw [hc1, hc2] at hs
      omega
    have h3 : (LineCircuit.mergeList (cnotBusOddCnot3List f hmono)
        (cnotBusOddCnot3List_disj f hmono)).depth ≤ 4 * s := by
      refine LineCircuit.depth_mergeList_le _ _ (4 * s) fun C hC => ?_
      rw [cnotBusOddCnot3List] at hC
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC
      have hd := depth_gateSpanCircuit_le (W := W)
        (f ⟨2 * j.val, by omega⟩).val (f ⟨2 * j.val + 1, by omega⟩).val
        (mono_lt_of_step f hmono ⟨2 * j.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩
          (by dsimp only; omega))
        (f ⟨2 * j.val + 1, by omega⟩).isLt Gate.cnot
      have hs := hstep ⟨2 * j.val, by omega⟩
      have hc1 : (⟨2 * j.val, by omega⟩ : Fin (2 * r + 2)).castSucc =
          ⟨2 * j.val, by omega⟩ := rfl
      have hc2 : (⟨2 * j.val, by omega⟩ : Fin (2 * r + 2)).succ =
          ⟨2 * j.val + 1, by omega⟩ := rfl
      rw [hc1, hc2] at hs
      omega
    omega
  · intro m; exact le_rfl

private theorem prod_sign_xor {k : ℕ} (a : Bool) (b c : Fin k → Bool) :
    ((List.finRange k).map fun j =>
      if b j && (a ^^ c j) then (-1 : ℂ) else 1).prod =
      (if a && (List.finRange k).foldl (fun acc j => acc ^^ b j) false then (-1 : ℂ) else 1) *
        ((List.finRange k).map fun j => if b j && c j then (-1 : ℂ) else 1).prod := by
  have hgen : ∀ (l : List (Fin k)),
      (l.map fun j => if b j && (a ^^ c j) then (-1 : ℂ) else 1).prod =
        (if a && l.foldl (fun acc j => acc ^^ b j) false then (-1 : ℂ) else 1) *
          (l.map fun j => if b j && c j then (-1 : ℂ) else 1).prod := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons, List.foldl_cons, Bool.false_xor]
      have hfold : xs.foldl (fun acc j => acc ^^ b j) (b x) =
          (b x ^^ xs.foldl (fun acc j => acc ^^ b j) false) := by
        have hg : ∀ (ys : List (Fin k)) (init : Bool),
            ys.foldl (fun acc j => acc ^^ b j) init =
              (init ^^ ys.foldl (fun acc j => acc ^^ b j) false) := by
          intro ys
          induction ys with
          | nil => intro init; simp
          | cons y ys' ihy =>
            intro init; simp only [List.foldl_cons, Bool.false_xor]
            rw [ihy (init ^^ b y), ihy (b y), Bool.xor_assoc]
        exact hg xs (b x)
      rw [ih, hfold]
      generalize xs.foldl (fun acc j => acc ^^ b j) false = s
      generalize (xs.map fun j => if b j && c j then (-1 : ℂ) else 1).prod = P
      cases a <;> cases b x <;> cases c x <;> cases s <;> simp
  exact hgen (List.finRange k)

private theorem foldr_disjoint_cnot_matrix {W r : ℕ} (l : List (Fin (r + 1))) (hnd : l.Nodup)
    (ctrl targ : Fin (r + 1) → Fin W) (hct : ∀ j, ctrl j ≠ targ j)
    (hdisj_t : ∀ j₁ j₂, j₁ ≠ j₂ → targ j₁ ≠ targ j₂) (hdisj_ct : ∀ j₁ j₂, ctrl j₁ ≠ targ j₂) :
    ((l.foldr (fun j acc => acc * cnotUnitary (ctrl j) (targ j) (hct j)) 1 :
        unitaryGroup (Fin W → Bool) ℂ) : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) =
      Matrix.of fun z₁ z₂ =>
        if z₁ = (fun q =>
          if hq : ∃ j ∈ l, targ j = q then z₂ q ^^ z₂ (ctrl (Classical.choose hq))
          else z₂ q) then 1 else 0 := by
  induction l with
  | nil => ext z₁ z₂; simp [Matrix.one_apply]
  | cons j₀ rest ih =>
    have hcons := List.nodup_cons.mp hnd
    rw [List.foldr_cons, Submonoid.coe_mul, ih hcons.2]
    ext z₁ z₂
    rw [Matrix.mul_apply, Matrix.of_apply]
    let mid : Fin W → Bool := Function.update z₂ (targ j₀) (z₂ (targ j₀) ^^ z₂ (ctrl j₀))
    rw [Finset.sum_eq_single mid]
    · rw [cnotUnitary_apply, ite_eq_left rfl, mul_one, Matrix.of_apply]
      have hfun :
          (fun q => if hq : ∃ j ∈ rest, targ j = q then mid q ^^ mid (ctrl (Classical.choose hq))
            else mid q) =
          (fun q => if hq : ∃ j ∈ j₀ :: rest, targ j = q then
              z₂ q ^^ z₂ (ctrl (Classical.choose hq))
            else z₂ q) := by
        funext q
        by_cases hqt : q = targ j₀
        · subst hqt
          have hnr : ¬∃ j ∈ rest, targ j = targ j₀ := fun ⟨j, hj, heq⟩ => by
            by_cases hjj : j = j₀
            · exact hcons.1 (hjj ▸ hj)
            · exact hdisj_t j j₀ hjj heq
          have hyes : ∃ j ∈ j₀ :: rest, targ j = targ j₀ := ⟨j₀, List.mem_cons_self, rfl⟩
          have hch : Classical.choose hyes = j₀ := by
            by_contra hne; exact hdisj_t _ _ hne (Classical.choose_spec hyes).2
          rw [dite_eq_right hnr, dite_eq_left hyes, hch]; simp [mid]
        · by_cases hqr : ∃ j ∈ rest, targ j = q
          · have hyes : ∃ j ∈ j₀ :: rest, targ j = q :=
              ⟨Classical.choose hqr, List.mem_cons_of_mem _ (Classical.choose_spec hqr).1,
                (Classical.choose_spec hqr).2⟩
            have hch : Classical.choose hyes = Classical.choose hqr := by
              by_contra hne
              exact hdisj_t _ _ hne
                ((Classical.choose_spec hyes).2.trans (Classical.choose_spec hqr).2.symm)
            rw [dite_eq_left hqr, dite_eq_left hyes, hch]
            have hne_c : ctrl (Classical.choose hqr) ≠ targ j₀ := hdisj_ct _ _
            simp [mid, hqt, hne_c]
          · have hno : ¬∃ j ∈ j₀ :: rest, targ j = q := by
              rintro ⟨j, hj, heq⟩
              rcases List.mem_cons.mp hj with rfl | hjr
              · exact hqt heq.symm
              · exact hqr ⟨j, hjr, heq⟩
            rw [dite_eq_right hqr, dite_eq_right hno]; simp [mid, hqt]
      rw [hfun]
    · intro z _ hz; rw [cnotUnitary_apply _ _ _ z z₂, ite_eq_right hz, mul_zero]
    · simp

private theorem bool_xor_eq_of_eq_false {a b c : Bool} (h : (a ^^ b ^^ c) = false) :
    a = (c ^^ b) := by
  cases a <;> cases b <;> cases c <;> simp at h ⊢

private theorem bool_xor_eq_of_eq_false_assoc {a b c d : Bool}
    (h : (a ^^ b ^^ (c ^^ d)) = false) : a = (c ^^ (d ^^ b)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp at h ⊢

private theorem bool_xor_cancel2 {a b c d : Bool} (h : (a ^^ b ^^ b ^^ c) = d) :
    a = (d ^^ c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp at h ⊢

private theorem bool_xor_cancel3 {a b c d e : Bool}
    (h : (a ^^ (b ^^ c) ^^ c ^^ (d ^^ b)) = e) : a = (e ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp at h ⊢

private theorem cnotBusOdd_corr_apply {W r : ℕ} (f : Fin (2 * r + 3) ↪ Fin W)
    (hmono : ∀ i : Fin (2 * r + 2), (f i.castSucc).val < (f i.succ).val)
    (m : (cnotBusOddGadget f hmono).meas → Bool) (y z : Fin W → Bool) :
    ((((cnotBusOddGadget f hmono).corr m).matrix : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) *
      projMatrix (cnotBusOddGadget f hmono).meas m) y z =
      let measSet := (cnotBusOddGadget f hmono).meas
      let xorOdds : Bool := (List.finRange (r + 1)).foldl
        (fun acc j => acc ^^ m ⟨f ⟨2 * j.val + 1, by omega⟩,
          Finset.mem_image.mpr ⟨⟨2 * j.val, by omega⟩, Finset.mem_univ _, rfl⟩⟩) false
      let xorEvens : Bool := (List.finRange r).foldl
        (fun acc j => acc ^^ m ⟨f ⟨2 * j.val + 2, by omega⟩,
          Finset.mem_image.mpr ⟨⟨2 * j.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩⟩) false
      let zCorr : Fin W → Bool := fun q =>
        if q = f ⟨2 * r + 2, by omega⟩ then y q ^^ xorOdds
        else if hq : q ∈ measSet then y q ^^ m ⟨q, hq⟩
        else y q
      if z = zCorr ∧ (∀ q : measSet, y q.1 = false) then
        (if y (f 0) && xorEvens then (-1 : ℂ) else 1)
      else 0 := by
  dsimp only
  let g := cnotBusOddGadget f hmono
  let measSet := g.meas
  let xorOdds : Bool := (List.finRange (r + 1)).foldl
    (fun acc j => acc ^^ m ⟨f ⟨2 * j.val + 1, by omega⟩,
      Finset.mem_image.mpr ⟨⟨2 * j.val, by omega⟩, Finset.mem_univ _, rfl⟩⟩) false
  let xorEvens : Bool := (List.finRange r).foldl
    (fun acc j => acc ^^ m ⟨f ⟨2 * j.val + 2, by omega⟩,
      Finset.mem_image.mpr ⟨⟨2 * j.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩⟩) false
  let zCorr : Fin W → Bool := fun q =>
    if q = f ⟨2 * r + 2, by omega⟩ then y q ^^ xorOdds
    else if hq : q ∈ measSet then y q ^^ m ⟨q, hq⟩
    else y q
  change (((g.corr m).matrix : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) * projMatrix measSet m) y z =
    if z = zCorr ∧ (∀ q : measSet, y q.1 = false) then
      (if y (f 0) && xorEvens then (-1 : ℂ) else 1)
    else 0
  rw [Matrix.mul_apply, Finset.sum_eq_single z]
  · rw [projMatrix_apply]; simp only [true_and]
    have hcm : (g.corr m).matrix =
        (singleQubitLayer ((List.finRange (2 * r + 3)).map fun i => f i)
          ((List.nodup_finRange (2 * r + 3)).map f.injective) fun q =>
            if q = f 0 then if xorEvens then Gate.pauliZ else 1
            else if q = f ⟨2 * r + 2, by omega⟩ then if xorOdds then Gate.not else 1
            else if hq : q ∈ measSet then if m ⟨q, hq⟩ then Gate.not else 1
            else 1).matrix := by
      simp only [g, cnotBusOddGadget, LineCircuit.matrix_cons, LineCircuit.matrix_nil, one_mul]
      rfl
    rw [hcm, matrix_singleQubitLayer_apply]
    by_cases hcond : z = zCorr ∧ (∀ q : measSet, y q.1 = false)
    · rcases hcond with ⟨rfl, hy0⟩
      have hz_m : ∀ q : measSet, zCorr q.1 = m q := fun q => by
        have hne : q.1 ≠ f ⟨2 * r + 2, by omega⟩ := by
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp q.2
          intro h; have := congrArg Fin.val (f.injective (hj.trans h))
          dsimp only at this; omega
        simp [zCorr, hne, q.2, hy0 q]
      have hout : ∀ q, q ∉ (List.finRange (2 * r + 3)).map (fun i => f i) → y q = zCorr q := by
        intro q hnq
        have hne1 : q ≠ f ⟨2 * r + 2, by omega⟩ :=
          fun h => hnq (List.mem_map.mpr ⟨_, List.mem_finRange _, h.symm⟩)
        have hne2 : q ∉ measSet := fun h => by
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
          exact hnq (List.mem_map.mpr ⟨⟨j.val + 1, by omega⟩, List.mem_finRange _, hj⟩)
        simp [zCorr, hne1, hne2]
      have hcond' : zCorr = zCorr ∧ ∀ q : measSet, y q.1 = false := ⟨rfl, hy0⟩
      rw [ite_eq_left hout, ite_eq_left hz_m, ite_eq_left hcond', mul_one, List.map_map]
      have hfin : List.finRange (2 * r + 3) =
          0 :: (List.finRange (2 * r + 1)).map (fun j => ⟨j.val + 1, by omega⟩) ++
            [⟨2 * r + 2, by omega⟩] := by
        rw [List.finRange_succ, List.finRange_succ_last, List.map_append, List.map_singleton,
          List.map_map]
        rfl
      rw [hfin, List.map_append, List.map_cons, List.map_cons, List.map_nil, List.prod_append,
        List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
      have hfirst : ((if f 0 = f 0 then if xorEvens then Gate.pauliZ else 1
          else if f 0 = f ⟨2 * r + 2, by omega⟩ then if xorOdds then Gate.not else 1
          else if hq : f 0 ∈ measSet then if m ⟨f 0, hq⟩ then Gate.not else 1
          else 1 : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ => y (f 0)) (fun _ => zCorr (f 0)) =
          if y (f 0) && xorEvens then -1 else 1 := by
        have hne1 : f 0 ≠ f ⟨2 * r + 2, by omega⟩ := fun h => by
          have := congrArg Fin.val (f.injective h); simp only [Fin.val_zero] at this; omega
        have hne2 : f 0 ∉ measSet := fun h => by
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
          have := congrArg Fin.val (f.injective hj); simp only [Fin.val_zero] at this; omega
        have hz0 : zCorr (f 0) = y (f 0) := by simp [zCorr, hne1, hne2]
        rw [ite_eq_left rfl, hz0]
        by_cases hev : xorEvens
        · rw [ite_eq_left hev, Gate.pauliZ_apply, ite_eq_left rfl]; simp [hev]
        · rw [ite_eq_right hev, Submonoid.coe_one, Matrix.one_apply, ite_eq_left rfl]; simp [hev]
      have hmid : (((List.finRange (2 * r + 1)).map fun j => f ⟨j.val + 1, by omega⟩).map
          fun q => ((if q = f 0 then if xorEvens then Gate.pauliZ else 1
            else if q = f ⟨2 * r + 2, by omega⟩ then if xorOdds then Gate.not else 1
            else if hq : q ∈ measSet then if m ⟨q, hq⟩ then Gate.not else 1
            else 1 : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ => y q) (fun _ => zCorr q)).prod = 1 := by
        refine List.prod_eq_one fun v hv => ?_
        obtain ⟨q, hqm, rfl⟩ := List.mem_map.mp hv
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hqm
        have hne0 : f ⟨j.val + 1, by omega⟩ ≠ f 0 := fun h => by
          have := congrArg Fin.val (f.injective h); simp only [Fin.val_zero] at this; omega
        have hneL : f ⟨j.val + 1, by omega⟩ ≠ f ⟨2 * r + 2, by omega⟩ := fun h => by
          have := congrArg Fin.val (f.injective h); dsimp only at this; omega
        have hmem : f ⟨j.val + 1, by omega⟩ ∈ measSet :=
          Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
        have hyj : y (f ⟨j.val + 1, by omega⟩) = false := hy0 ⟨_, hmem⟩
        have hzj : zCorr (f ⟨j.val + 1, by omega⟩) = m ⟨_, hmem⟩ := hz_m ⟨_, hmem⟩
        rw [ite_eq_right hne0, ite_eq_right hneL, dite_eq_left hmem, hyj, hzj]
        cases hm : m ⟨_, hmem⟩
        · simp
        · simp [Gate.not_apply]
      have hlast : ((if f ⟨2 * r + 2, by omega⟩ = f 0 then if xorEvens then Gate.pauliZ else 1
          else if f ⟨2 * r + 2, by omega⟩ = f ⟨2 * r + 2, by omega⟩ then
            if xorOdds then Gate.not else 1
          else if hq : f ⟨2 * r + 2, by omega⟩ ∈ measSet then
            if m ⟨f ⟨2 * r + 2, by omega⟩, hq⟩ then Gate.not else 1
          else 1 : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ => y (f ⟨2 * r + 2, by omega⟩))
          (fun _ => zCorr (f ⟨2 * r + 2, by omega⟩)) = 1 := by
        have hne0 : f ⟨2 * r + 2, by omega⟩ ≠ f 0 := fun h => by
          have := congrArg Fin.val (f.injective h); simp only [Fin.val_zero] at this; omega
        rw [ite_eq_right hne0, ite_eq_left rfl]
        have hzL : zCorr (f ⟨2 * r + 2, by omega⟩) =
            (y (f ⟨2 * r + 2, by omega⟩) ^^ xorOdds) := by simp [zCorr]
        rw [hzL]
        cases ho : xorOdds
        · simp
        · simp only [↓reduceIte, Gate.not_apply, Bool.xor_true]
          rw [ite_eq_left (funext fun _ => (Bool.not_not _).symm)]
      have hmid' : (((List.finRange (2 * r + 1)).map fun j : Fin (2 * r + 1) =>
          (⟨j.val + 1, by omega⟩ : Fin (2 * r + 3))).map
          ((fun q => ((if q = f 0 then if xorEvens then Gate.pauliZ else 1
            else if q = f ⟨2 * r + 2, by omega⟩ then if xorOdds then Gate.not else 1
            else if hq : q ∈ measSet then if m ⟨q, hq⟩ then Gate.not else 1
            else 1 : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ => y q) (fun _ => zCorr q)) ∘ fun i => f i)).prod = 1 := by
        simpa only [List.map_map, Function.comp_def] using hmid
      simp only [Function.comp_apply] at hfirst hlast ⊢
      rw [hfirst, hmid', hlast, mul_one, mul_one]
    · rw [ite_eq_right hcond]
      by_cases hzm : ∀ q : measSet, z q.1 = m q
      · rw [ite_eq_left hzm, mul_one]
        by_cases hout : ∀ q, q ∉ (List.finRange (2 * r + 3)).map (fun i => f i) → y q = z q
        · rw [ite_eq_left hout]
          have hex : ∃ q ∈ (List.finRange (2 * r + 3)).map (fun i => f i),
              ((if q = f 0 then if xorEvens then Gate.pauliZ else 1
                else if q = f ⟨2 * r + 2, by omega⟩ then if xorOdds then Gate.not else 1
                else if hq : q ∈ measSet then if m ⟨q, hq⟩ then Gate.not else 1
                else 1 : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
                (fun _ => y q) (fun _ => z q) = 0 := by
            by_cases hy0 : ∀ q : measSet, y q.1 = false
            · have hne : z ≠ zCorr := fun hz => hcond ⟨hz, hy0⟩
              obtain ⟨q, hqne⟩ : ∃ q, z q ≠ zCorr q := by
                by_contra hall; push Not at hall; exact hne (funext hall)
              have hqmem : q ∈ (List.finRange (2 * r + 3)).map (fun i => f i) := by
                by_contra hnq
                have h1 : y q = z q := hout q hnq
                have hne1 : q ≠ f ⟨2 * r + 2, by omega⟩ :=
                  fun h => hnq (List.mem_map.mpr ⟨_, List.mem_finRange _, h.symm⟩)
                have hne2 : q ∉ measSet := fun h => by
                  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
                  exact hnq (List.mem_map.mpr ⟨⟨j.val + 1, by omega⟩, List.mem_finRange _, hj⟩)
                exact hqne (by simp [zCorr, hne1, hne2, h1])
              refine ⟨q, hqmem, ?_⟩
              by_cases hq0 : q = f 0
              · subst hq0
                have hne1 : f 0 ≠ f ⟨2 * r + 2, by omega⟩ := fun h => by
                  have := congrArg Fin.val (f.injective h)
                  simp only [Fin.val_zero] at this; omega
                have hne2 : f 0 ∉ measSet := fun h => by
                  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
                  have := congrArg Fin.val (f.injective hj)
                  simp only [Fin.val_zero] at this; omega
                have hyz : y (f 0) ≠ z (f 0) := by simpa [zCorr, hne1, hne2] using hqne.symm
                rw [ite_eq_left rfl]
                cases xorEvens
                · simp [funext_iff, hyz]
                · simp [Gate.pauliZ_apply, hyz]
              · by_cases hqL : q = f ⟨2 * r + 2, by omega⟩
                · subst hqL
                  have hyz : z (f ⟨2 * r + 2, by omega⟩) ≠
                      (y (f ⟨2 * r + 2, by omega⟩) ^^ xorOdds) := by simpa [zCorr] using hqne
                  rw [ite_eq_right hq0, ite_eq_left rfl]
                  cases ho : xorOdds
                  · simp only [ho, Bool.xor_false] at hyz
                    simp [funext_iff, hyz.symm]
                  · simp only [ho, Bool.xor_true] at hyz
                    simp only [↓reduceIte, Gate.not_apply]
                    rw [ite_eq_right fun h => hyz (by
                      have h0 : y (f ⟨2 * r + 2, by omega⟩) = !z (f ⟨2 * r + 2, by omega⟩) :=
                        congrFun h 0
                      rw [h0, Bool.not_not])]
                · exfalso
                  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hqmem
                  have hmem : f i ∈ measSet := by
                    have hi1 : i.val ≠ 0 := fun h => hq0 (congrArg f (Fin.ext h))
                    have hi2 : i.val ≠ 2 * r + 2 := fun h => hqL (congrArg f (Fin.ext h))
                    refine Finset.mem_image.mpr ⟨⟨i.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
                    congr 1; exact Fin.ext (by dsimp only; omega)
                  have h1 := hzm ⟨f i, hmem⟩
                  have h2 := hy0 ⟨f i, hmem⟩
                  exact hqne (by simp [zCorr, hqL, hmem, h1, h2])
            · push Not at hy0
              obtain ⟨q, hyt⟩ := hy0
              have hytrue : y q.1 = true := Bool.eq_true_of_not_eq_false hyt
              obtain ⟨j, _, hj⟩ := Finset.mem_image.mp q.2
              have hqmem : q.1 ∈ (List.finRange (2 * r + 3)).map (fun i => f i) :=
                List.mem_map.mpr ⟨⟨j.val + 1, by omega⟩, List.mem_finRange _, hj⟩
              have hne0 : q.1 ≠ f 0 := fun h => by
                have := congrArg Fin.val (f.injective (hj.trans h))
                simp only [Fin.val_zero] at this; omega
              have hneL : q.1 ≠ f ⟨2 * r + 2, by omega⟩ := fun h => by
                have := congrArg Fin.val (f.injective (hj.trans h)); dsimp only at this; omega
              refine ⟨q.1, hqmem, ?_⟩
              rw [ite_eq_right hne0, ite_eq_right hneL, dite_eq_left q.2, hytrue, hzm q]
              cases hm : m q
              · simp [funext_iff]
              · simp [Gate.not_apply, funext_iff]
          obtain ⟨q, hq, hz0⟩ := hex
          exact List.prod_eq_zero (List.mem_map.mpr ⟨q, hq, hz0⟩)
        · rw [ite_eq_right hout]
      · rw [ite_eq_right hzm, mul_zero]
  · intro w _ hw; rw [projMatrix_apply, ite_eq_right (fun h => hw h.1), mul_zero]
  · simp

theorem cnotBusOddGadget_implementsExact {W r : ℕ} (f : Fin (2 * r + 3) ↪ Fin W)
    (hmono : ∀ i : Fin (2 * r + 2), (f i.castSucc).val < (f i.succ).val) :
    (cnotBusOddGadget f hmono).ImplementsExact
      (cnotBusOddGadget f hmono).meas
      (cnotUnitary (f 0) (f ⟨2 * r + 2, by omega⟩) (by
        intro h; have := congrArg Fin.val (f.injective h); simp only [Fin.val_zero] at this
        omega)) := by
  rw [OneRoundGadget.implementsExact_iff]
  let g := cnotBusOddGadget f hmono
  let measSet := g.meas
  let oddBit (m : measSet → Bool) (j : Fin (r + 1)) : Bool :=
    m ⟨f ⟨2 * j.val + 1, by omega⟩,
      Finset.mem_image.mpr ⟨⟨2 * j.val, by omega⟩, Finset.mem_univ _, rfl⟩⟩
  let evenBit (m : measSet → Bool) (j : Fin r) : Bool :=
    m ⟨f ⟨2 * j.val + 2, by omega⟩,
      Finset.mem_image.mpr ⟨⟨2 * j.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩⟩
  let prefXor (m : measSet → Bool) (k : ℕ) : Bool :=
    ((List.finRange (r + 1)).filter fun j => j.val ≤ k).foldl
      (fun acc j => acc ^^ oddBit m j) false
  let xorOdds (m : measSet → Bool) : Bool :=
    (List.finRange (r + 1)).foldl (fun acc j => acc ^^ oddBit m j) false
  let xorEvens (m : measSet → Bool) : Bool :=
    (List.finRange r).foldl (fun acc j => acc ^^ evenBit m j) false
  have hpref_zero : ∀ m, prefXor m 0 = oddBit m ⟨0, by omega⟩ := by
    intro m; simp only [prefXor]
    have hfilt : (List.finRange (r + 1)).filter (fun j : Fin (r + 1) => decide (j.val ≤ 0)) =
        [⟨0, by omega⟩] := by
      have h : ∀ (N : ℕ), ((List.finRange (N + 1)).filter fun j => decide (j.val ≤ 0)) =
          [⟨0, Nat.zero_lt_succ N⟩] := by
        intro N; rw [List.finRange_succ, List.filter_cons]
        simp only [Fin.val_zero, le_refl, decide_true, ↓reduceIte, List.cons.injEq]
        refine ⟨rfl, ?_⟩
        rw [List.filter_eq_nil_iff]
        intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; simp
      exact h r
    rw [hfilt]; simp
  have hpref_succ : ∀ m (j : Fin r),
      prefXor m (j.val + 1) = (prefXor m j.val ^^ oddBit m ⟨j.val + 1, by omega⟩) := by
    intro m j; simp only [prefXor]
    have hsplit : ((List.finRange (r + 1)).filter fun t => decide (t.val ≤ j.val + 1)) =
        ((List.finRange (r + 1)).filter fun t => decide (t.val ≤ j.val)) ++
          [⟨j.val + 1, by omega⟩] := by
      have hgen : ∀ (N k : ℕ) (hk : k + 1 < N),
          ((List.finRange N).filter fun t => decide (t.val ≤ k + 1)) =
            ((List.finRange N).filter fun t => decide (t.val ≤ k)) ++ [⟨k + 1, hk⟩] := by
        intro N
        induction N with
        | zero => intro _ hk; exact absurd hk (Nat.not_lt_zero _)
        | succ N ih =>
          intro k hk
          rw [List.finRange_succ_last, List.filter_append, List.filter_append, List.filter_cons,
            List.filter_nil, List.filter_cons, List.filter_nil]
          simp only [Fin.val_last]
          by_cases hN : k + 1 = N
          · have h1 : decide (N ≤ k + 1) = true := decide_eq_true (by omega)
            have h2 : decide (N ≤ k) = false := decide_eq_false (by omega)
            simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, List.append_nil]
            have hcongr : (List.map Fin.castSucc (List.finRange N)).filter
                  (fun t => decide (t.val ≤ k + 1)) =
                (List.map Fin.castSucc (List.finRange N)).filter
                  (fun t => decide (t.val ≤ k)) := by
              refine List.filter_congr fun x hx => ?_
              obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
              have hy := y.isLt
              rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
              simp only [Fin.val_castSucc]; omega
            rw [hcongr]; congr 2; exact Fin.ext hN.symm
          · have h1 : decide (N ≤ k + 1) = false := decide_eq_false (by omega)
            have h2 : decide (N ≤ k) = false := decide_eq_false (by omega)
            simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.append_nil]
            rw [List.filter_map, List.filter_map]
            have hmap := congrArg (List.map Fin.castSucc) (ih k (by omega))
            simpa [List.map_append, Function.comp_def, Fin.val_castSucc] using hmap
      exact hgen (r + 1) j.val (by omega)
    rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hpref_last : ∀ m, prefXor m r = xorOdds m := by
    intro m; simp only [prefXor, xorOdds]
    have hall : (List.finRange (r + 1)).filter (fun j => decide (j.val ≤ r)) =
        List.finRange (r + 1) :=
      List.filter_eq_self.mpr fun j _ => decide_eq_true (by omega)
    rw [hall]
  let c : (measSet → Bool) → ℂ := fun m =>
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (2 * r + 1) *
      ((List.finRange r).map fun j =>
        if evenBit m j && prefXor m j.val then (-1 : ℂ) else 1).prod
  refine ⟨c, ?_, fun m y x hx => ?_⟩
  · have hcard_meas : measSet.card = 2 * r + 1 := by
      change (Finset.univ.image fun j : Fin (2 * r + 1) => f ⟨j.val + 1, by omega⟩).card = _
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact Fin.ext (by have := congrArg Fin.val (f.injective hab); dsimp only at this; omega)
    have hnorm_c : ∀ m, ‖c m‖ ^ 2 = ((2 : ℝ) ^ (2 * r + 1))⁻¹ := by
      intro m
      have hnorm_prod : ∀ l : List ℂ, (∀ z ∈ l, ‖z‖ = 1) → ‖l.prod‖ = 1 := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as ih =>
          rw [List.prod_cons, norm_mul, hl a List.mem_cons_self, one_mul]
          exact ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
      have hprod_norm : ‖((List.finRange r).map fun j =>
          if evenBit m j && prefXor m j.val then (-1 : ℂ) else 1).prod‖ = 1 := by
        refine hnorm_prod _ fun z hz => ?_
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
        split_ifs <;> simp
      rw [norm_mul, hprod_norm, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), ← pow_mul, mul_comm (2 * r + 1) 2, pow_mul, inv_pow,
        Real.sq_sqrt (by norm_num), inv_pow]
    change ∑ m : measSet → Bool, ‖c m‖ ^ 2 = 1
    simp only [hnorm_c, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, hcard_meas, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  · let π₂ : Equiv.Perm (Fin W → Bool) :=
      Equiv.ofBijective
        (fun z q =>
          if hq : ∃ j : Fin (r + 1), f ⟨2 * j.val + 2, by omega⟩ = q then
            z q ^^ z (f ⟨2 * (Classical.choose hq).val + 1, by omega⟩)
          else z q)
        (by
          refine Function.Involutive.bijective fun z => ?_
          funext q
          by_cases hq : ∃ j : Fin (r + 1), f ⟨2 * j.val + 2, by omega⟩ = q
          · dsimp only; rw [dite_eq_left hq, dite_eq_left hq]
            have hnot : ¬∃ j' : Fin (r + 1),
                f ⟨2 * j'.val + 2, by omega⟩ = f ⟨2 * (Classical.choose hq).val + 1, by omega⟩ := by
              rintro ⟨j', hj'⟩; have :=
                congrArg Fin.val (f.injective hj'); dsimp only at this; omega
            rw [dite_eq_right hnot, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          · dsimp only; rw [dite_eq_right hq, dite_eq_right hq])
    let π₃ : Equiv.Perm (Fin W → Bool) :=
      Equiv.ofBijective
        (fun z q =>
          if hq : ∃ j : Fin (r + 1), f ⟨2 * j.val + 1, by omega⟩ = q then
            z q ^^ z (f ⟨2 * (Classical.choose hq).val, by omega⟩)
          else z q)
        (by
          refine Function.Involutive.bijective fun z => ?_
          funext q
          by_cases hq : ∃ j : Fin (r + 1), f ⟨2 * j.val + 1, by omega⟩ = q
          · dsimp only; rw [dite_eq_left hq, dite_eq_left hq]
            have hnot : ¬∃ j' : Fin (r + 1),
                f ⟨2 * j'.val + 1, by omega⟩ = f ⟨2 * (Classical.choose hq).val, by omega⟩ := by
              rintro ⟨j', hj'⟩; have :=
                congrArg Fin.val (f.injective hj'); dsimp only at this; omega
            rw [dite_eq_right hnot, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          · dsimp only; rw [dite_eq_right hq, dite_eq_right hq])
    have hπ₂_symm : ∀ z, π₂.symm z = π₂ z := fun z => by
      apply π₂.injective; rw [Equiv.apply_symm_apply]
      funext q; simp only [π₂, Equiv.ofBijective_apply]
      by_cases hq : ∃ j : Fin (r + 1), f ⟨2 * j.val + 2, by omega⟩ = q
      · rw [dite_eq_left hq, dite_eq_left hq]
        have hnot : ¬∃ j' : Fin (r + 1),
            f ⟨2 * j'.val + 2, by omega⟩ = f ⟨2 * (Classical.choose hq).val + 1, by omega⟩ := by
          rintro ⟨j', hj'⟩; have := congrArg Fin.val (f.injective hj'); dsimp only at this; omega
        rw [dite_eq_right hnot, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · rw [dite_eq_right hq, dite_eq_right hq]
    have hπ₃_symm : ∀ z, π₃.symm z = π₃ z := fun z => by
      apply π₃.injective; rw [Equiv.apply_symm_apply]
      funext q; simp only [π₃, Equiv.ofBijective_apply]
      by_cases hq : ∃ j : Fin (r + 1), f ⟨2 * j.val + 1, by omega⟩ = q
      · rw [dite_eq_left hq, dite_eq_left hq]
        have hnot : ¬∃ j' : Fin (r + 1),
            f ⟨2 * j'.val + 1, by omega⟩ = f ⟨2 * (Classical.choose hq).val, by omega⟩ := by
          rintro ⟨j', hj'⟩; have := congrArg Fin.val (f.injective hj'); dsimp only at this; omega
        rw [dite_eq_right hnot, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · rw [dite_eq_right hq, dite_eq_right hq]
    let odds : List (Fin W) := cnotBusOddOdds f
    let hnd_odds : odds.Nodup := cnotBusOddOdds_nodup f
    let evens : List (Fin W) := cnotBusOddEvens f
    let hnd_evens : evens.Nodup := cnotBusOddEvens_nodup f
    let L1Mat : Matrix (Fin W → Bool) (Fin W → Bool) ℂ :=
      (singleQubitLayer odds hnd_odds fun _ => Gate.hadamard).matrix
    let L4Mat : Matrix (Fin W → Bool) (Fin W → Bool) ℂ :=
      (singleQubitLayer evens hnd_evens fun _ => Gate.hadamard).matrix
    have hC2 :
        ((LineCircuit.mergeList (cnotBusOddCnot2List f hmono)
          (cnotBusOddCnot2List_disj f hmono)).matrix :
          Matrix (Fin W → Bool) (Fin W → Bool) ℂ) =
        (permUnitary π₂ : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) := by
      rw [LineCircuit.matrix_mergeList, cnotBusOddCnot2List, List.foldr_map]
      have hcongr : (List.finRange (r + 1)).foldr (fun j acc =>
            acc * (gateSpanCircuit (f ⟨2 * j.val + 1, by omega⟩).val
              (f ⟨2 * j.val + 2, by omega⟩).val
              (mono_lt_of_step f hmono ⟨2 * j.val + 1, by omega⟩ ⟨2 * j.val + 2, by omega⟩
                (by dsimp only; omega))
              (f ⟨2 * j.val + 2, by omega⟩).isLt Gate.cnot).matrix) 1 =
          (List.finRange (r + 1)).foldr (fun j acc =>
            acc * cnotUnitary (f ⟨2 * j.val + 1, by omega⟩) (f ⟨2 * j.val + 2, by omega⟩)
              (fun h => by
                have := congrArg Fin.val (f.injective h); dsimp only at this; omega)) 1 := by
        congr 1; funext j acc; congr 1; exact matrix_gateSpanCircuit_cnot _ _ _ _
      rw [hcongr, foldr_disjoint_cnot_matrix (List.finRange (r + 1)) (List.nodup_finRange _) _ _ _
        (fun j₁ j₂ hne h => hne (Fin.ext (by
          have := congrArg Fin.val (f.injective h); dsimp only at this; omega)))
        (fun j₁ j₂ h => by have := congrArg Fin.val (f.injective h); dsimp only at this; omega)]
      ext z₁ z₂; rw [Matrix.of_apply, permUnitary_apply]
      have hfun : (fun q => if hq : ∃ j ∈ List.finRange (r + 1), f ⟨2 * j.val + 2, by omega⟩ = q
            then z₂ q ^^ z₂ (f ⟨2 * (Classical.choose hq).val + 1, by omega⟩) else z₂ q) =
          π₂ z₂ := by
        funext q
        simp only [π₂, Equiv.ofBijective_apply]
        by_cases hq : ∃ j : Fin (r + 1), f ⟨2 * j.val + 2, by omega⟩ = q
        · have hq' : ∃ j ∈ List.finRange (r + 1), f ⟨2 * j.val + 2, by omega⟩ = q := by
            obtain ⟨j, hj⟩ := hq; exact ⟨j, List.mem_finRange j, hj⟩
          rw [dite_eq_left hq', dite_eq_left hq]
          have hch : Classical.choose hq' = Classical.choose hq := Fin.ext (by
            have := congrArg Fin.val (f.injective
              ((Classical.choose_spec hq').2.trans (Classical.choose_spec hq).symm))
            dsimp only at this; omega)
          simp only [hch]
        · have hq' : ¬∃ j ∈ List.finRange (r + 1), f ⟨2 * j.val + 2, by omega⟩ = q :=
            fun ⟨j, _, hj⟩ => hq ⟨j, hj⟩
          rw [dite_eq_right hq', dite_eq_right hq]
      rw [hfun]
    have hC3 :
        ((LineCircuit.mergeList (cnotBusOddCnot3List f hmono)
          (cnotBusOddCnot3List_disj f hmono)).matrix :
          Matrix (Fin W → Bool) (Fin W → Bool) ℂ) =
        (permUnitary π₃ : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) := by
      rw [LineCircuit.matrix_mergeList, cnotBusOddCnot3List, List.foldr_map]
      have hcongr : (List.finRange (r + 1)).foldr (fun j acc =>
            acc * (gateSpanCircuit (f ⟨2 * j.val, by omega⟩).val
              (f ⟨2 * j.val + 1, by omega⟩).val
              (mono_lt_of_step f hmono ⟨2 * j.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩
                (by dsimp only; omega))
              (f ⟨2 * j.val + 1, by omega⟩).isLt Gate.cnot).matrix) 1 =
          (List.finRange (r + 1)).foldr (fun j acc =>
            acc * cnotUnitary (f ⟨2 * j.val, by omega⟩) (f ⟨2 * j.val + 1, by omega⟩)
              (fun h => by
                have := congrArg Fin.val (f.injective h); dsimp only at this; omega)) 1 := by
        congr 1; funext j acc; congr 1; exact matrix_gateSpanCircuit_cnot _ _ _ _
      rw [hcongr, foldr_disjoint_cnot_matrix (List.finRange (r + 1)) (List.nodup_finRange _) _ _ _
        (fun j₁ j₂ hne h => hne (Fin.ext (by
          have := congrArg Fin.val (f.injective h); dsimp only at this; omega)))
        (fun j₁ j₂ h => by have := congrArg Fin.val (f.injective h); dsimp only at this; omega)]
      ext z₁ z₂; rw [Matrix.of_apply, permUnitary_apply]
      have hfun : (fun q => if hq : ∃ j ∈ List.finRange (r + 1), f ⟨2 * j.val + 1, by omega⟩ = q
            then z₂ q ^^ z₂ (f ⟨2 * (Classical.choose hq).val, by omega⟩) else z₂ q) =
          π₃ z₂ := by
        funext q
        simp only [π₃, Equiv.ofBijective_apply]
        by_cases hq : ∃ j : Fin (r + 1), f ⟨2 * j.val + 1, by omega⟩ = q
        · have hq' : ∃ j ∈ List.finRange (r + 1), f ⟨2 * j.val + 1, by omega⟩ = q := by
            obtain ⟨j, hj⟩ := hq; exact ⟨j, List.mem_finRange j, hj⟩
          rw [dite_eq_left hq', dite_eq_left hq]
          have hch : Classical.choose hq' = Classical.choose hq := Fin.ext (by
            have := congrArg Fin.val (f.injective
              ((Classical.choose_spec hq').2.trans (Classical.choose_spec hq).symm))
            dsimp only at this; omega)
          simp only [hch]
        · have hq' : ¬∃ j ∈ List.finRange (r + 1), f ⟨2 * j.val + 1, by omega⟩ = q :=
            fun ⟨j, _, hj⟩ => hq ⟨j, hj⟩
          rw [dite_eq_right hq', dite_eq_right hq]
      rw [hfun]
    let zCorr : Fin W → Bool := fun q =>
      if q = f ⟨2 * r + 2, by omega⟩ then y q ^^ xorOdds m
      else if hq : q ∈ measSet then y q ^^ m ⟨q, hq⟩
      else y q
    have hcorr_apply : ∀ z : Fin W → Bool,
        (((g.corr m).matrix : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) * projMatrix measSet m) y z =
          if z = zCorr ∧ (∀ q : measSet, y q.1 = false) then
            (if y (f 0) && xorEvens m then (-1 : ℂ) else 1)
          else 0 := fun z => cnotBusOdd_corr_apply f hmono m y z
    have hpre_split : (g.pre.matrix : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) =
        L4Mat * (permUnitary π₃ : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) *
          (permUnitary π₂ : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) * L1Mat := by
      simp only [g, cnotBusOddGadget, LineCircuit.matrix_append, LineCircuit.matrix_cons,
        LineCircuit.matrix_nil, one_mul, Submonoid.coe_mul, Matrix.mul_assoc]
      rw [hC2, hC3]
    have hkraus_eq : g.kraus m y x =
        (((g.corr m).matrix : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) * projMatrix measSet m *
          (L4Mat * (permUnitary π₃ : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) *
            (permUnitary π₂ : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) * L1Mat)) y x := by
      rw [OneRoundGadget.kraus_eq, hpre_split]
    rw [hkraus_eq, Matrix.mul_apply]
    by_cases hy0 : ∀ q : measSet, y q.1 = false
    · rw [Finset.sum_eq_single zCorr]
      · rw [hcorr_apply zCorr, ite_eq_left ⟨rfl, hy0⟩]
        have hmid_mul :
            (L4Mat * (permUnitary π₃ : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) *
              (permUnitary π₂ : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) * L1Mat) zCorr x =
            ∑ w : Fin W → Bool, L4Mat zCorr w * L1Mat (π₂ (π₃ w)) x := by
          rw [Matrix.mul_assoc L4Mat, Matrix.mul_assoc L4Mat, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun w _ => ?_
          congr 1
          rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (π₃ w)]
          · rw [permUnitary_apply, ← hπ₃_symm, ite_eq_left (Equiv.symm_apply_apply _ _).symm,
              one_mul, Matrix.mul_apply, Finset.sum_eq_single (π₂ (π₃ w))]
            · rw [permUnitary_apply, ← hπ₂_symm, ite_eq_left (Equiv.symm_apply_apply _ _).symm,
                one_mul]
            · intro u _ hu
              rw [permUnitary_apply, ite_eq_right (fun h => hu (by
                rw [← hπ₂_symm, h, Equiv.symm_apply_apply])), zero_mul]
            · simp
          · intro u _ hu
            rw [permUnitary_apply, ite_eq_right (fun h => hu (by
              rw [← hπ₃_symm, h, Equiv.symm_apply_apply])), zero_mul]
          · simp
        rw [hmid_mul]
        let w₀ : Fin W → Bool := fun q =>
          if hq : ∃ j : Fin r, f ⟨2 * j.val + 2, by omega⟩ = q then
            x (f 0) ^^ prefXor m (Classical.choose hq).val
          else zCorr q
        have hπ_eval : ∀ (w : Fin W → Bool),
            (∀ q, q ∉ evens → zCorr q = w q) →
            (π₂ (π₃ w) (f 0) = y (f 0)) ∧
            (∀ j : Fin r, π₂ (π₃ w) (f ⟨2 * j.val + 2, by omega⟩) =
              (w (f ⟨2 * j.val + 2, by omega⟩) ^^ oddBit m ⟨j.val, by omega⟩ ^^
                (if hj : j.val = 0 then y (f 0) else w (f ⟨2 * j.val, by omega⟩)))) ∧
            (π₂ (π₃ w) (f ⟨2 * r + 2, by omega⟩) =
              ((y (f ⟨2 * r + 2, by omega⟩) ^^ xorOdds m) ^^ oddBit m ⟨r, by omega⟩ ^^
                (if hr0 : r = 0 then y (f 0) else w (f ⟨2 * r, by omega⟩)))) ∧
            (∀ q, (∀ i : Fin (2 * r + 3), f i ≠ q) → π₂ (π₃ w) q = y q) := by
          intro w hw_off
          have hwf0 : w (f 0) = y (f 0) := by
            have hne_ev : f 0 ∉ evens := by
              simp only [evens, cnotBusOddEvens, List.mem_map]; rintro ⟨j, _, hj⟩
              have := congrArg Fin.val (f.injective hj); simp only [Fin.val_zero] at this; omega
            have hneL : f 0 ≠ f ⟨2 * r + 2, by omega⟩ := fun h => by
              have := congrArg Fin.val (f.injective h); simp only [Fin.val_zero] at this; omega
            have hnm : f 0 ∉ measSet := fun h => by
              obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
              have := congrArg Fin.val (f.injective hj); simp only [Fin.val_zero] at this; omega
            rw [← hw_off (f 0) hne_ev]; simp [zCorr, hneL, hnm]
          have hwodd : ∀ j : Fin (r + 1), w (f ⟨2 * j.val + 1, by omega⟩) = oddBit m j := by
            intro j
            have hne_ev : f ⟨2 * j.val + 1, by omega⟩ ∉ evens := by
              simp only [evens, cnotBusOddEvens, List.mem_map]; rintro ⟨j', _, hj'⟩
              have := congrArg Fin.val (f.injective hj'); dsimp only at this; omega
            have hneL : f ⟨2 * j.val + 1, by omega⟩ ≠ f ⟨2 * r + 2, by omega⟩ := fun h => by
              have := congrArg Fin.val (f.injective h); dsimp only at this; omega
            have hmem : f ⟨2 * j.val + 1, by omega⟩ ∈ measSet :=
              Finset.mem_image.mpr ⟨⟨2 * j.val, by omega⟩, Finset.mem_univ _, rfl⟩
            rw [← hw_off _ hne_ev]; simp [zCorr, hneL, hmem, hy0 ⟨_, hmem⟩, oddBit]
          have hwfL : w (f ⟨2 * r + 2, by omega⟩) = (y (f ⟨2 * r + 2, by omega⟩) ^^ xorOdds m) := by
            have hne_ev : f ⟨2 * r + 2, by omega⟩ ∉ evens := by
              simp only [evens, cnotBusOddEvens, List.mem_map]; rintro ⟨j, _, hj⟩
              have := congrArg Fin.val (f.injective hj); dsimp only at this; omega
            rw [← hw_off _ hne_ev]; simp [zCorr]
          have hπ₃_even : ∀ j : Fin (r + 1),
              π₃ w (f ⟨2 * j.val, by omega⟩) = w (f ⟨2 * j.val, by omega⟩) := fun j => by
            simp only [π₃, Equiv.ofBijective_apply]
            have hno : ¬∃ j' : Fin (r + 1),
                f ⟨2 * j'.val + 1, by omega⟩ = f ⟨2 * j.val, by omega⟩ := by
              rintro ⟨j', hj'⟩; have :=
                congrArg Fin.val (f.injective hj'); dsimp only at this; omega
            rw [dite_eq_right hno]
          have hπ₃_odd : ∀ j : Fin (r + 1),
              π₃ w (f ⟨2 * j.val + 1, by omega⟩) =
                (oddBit m j ^^ w (f ⟨2 * j.val, by omega⟩)) := fun j => by
            simp only [π₃, Equiv.ofBijective_apply]
            have hyes : ∃ j' : Fin (r + 1),
                f ⟨2 * j'.val + 1, by omega⟩ = f ⟨2 * j.val + 1, by omega⟩ := ⟨j, rfl⟩
            have hch : Classical.choose hyes = j := Fin.ext (by
              have := congrArg Fin.val (f.injective (Classical.choose_spec hyes))
              dsimp only at this; omega)
            simp only [dite_eq_left hyes, hch, hwodd j]
          have hπ₃_last : π₃ w (f ⟨2 * r + 2, by omega⟩) =
              (y (f ⟨2 * r + 2, by omega⟩) ^^ xorOdds m) := by
            simp only [π₃, Equiv.ofBijective_apply]
            have hno : ¬∃ j' : Fin (r + 1),
                f ⟨2 * j'.val + 1, by omega⟩ = f ⟨2 * r + 2, by omega⟩ := by
              rintro ⟨j', hj'⟩; have :=
                congrArg Fin.val (f.injective hj'); dsimp only at this; omega
            rw [dite_eq_right hno, hwfL]
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [π₂, Equiv.ofBijective_apply]
            have hno : ¬∃ j : Fin (r + 1), f ⟨2 * j.val + 2, by omega⟩ = f 0 := by
              rintro ⟨j, hj⟩; have := congrArg Fin.val (f.injective hj)
              simp only [Fin.val_zero] at this; omega
            have h0 : (⟨2 * (⟨0, by omega⟩ : Fin (r + 1)).val, by omega⟩ : Fin (2 * r + 3)) = 0 :=
              rfl
            rw [dite_eq_right hno, ← h0, hπ₃_even ⟨0, by omega⟩, h0, hwf0]
          · intro j
            simp only [π₂, Equiv.ofBijective_apply]
            have hyes : ∃ j' : Fin (r + 1),
                f ⟨2 * j'.val + 2, by omega⟩ = f ⟨2 * j.val + 2, by omega⟩ :=
              ⟨⟨j.val, by omega⟩, rfl⟩
            have hch : Classical.choose hyes = ⟨j.val, by omega⟩ := Fin.ext (by
              have := congrArg Fin.val (f.injective (Classical.choose_spec hyes))
              dsimp only at this ⊢; omega)
            simp only [dite_eq_left hyes, hch]
            have hπ3_j2 : π₃ w (f ⟨2 * j.val + 2, by omega⟩) = w (f ⟨2 * j.val + 2, by omega⟩) := by
              have hev : (⟨2 * j.val + 2, by omega⟩ : Fin (2 * r + 3)) =
                  ⟨2 * (⟨j.val + 1, by omega⟩ : Fin (r + 1)).val, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              simpa only [hev] using hπ₃_even ⟨j.val + 1, by omega⟩
            rw [hπ3_j2, hπ₃_odd ⟨j.val, by omega⟩]
            by_cases hj : j.val = 0
            · rw [dite_eq_left hj]
              have h0 : (⟨2 * (⟨j.val, by omega⟩ : Fin (r + 1)).val, by omega⟩ :
                  Fin (2 * r + 3)) = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
              rw [h0, hwf0]; simp only [Bool.xor_assoc]
            · rw [dite_eq_right hj]; simp only [Bool.xor_assoc]
          · simp only [π₂, Equiv.ofBijective_apply]
            have hyes : ∃ j' : Fin (r + 1),
                f ⟨2 * j'.val + 2, by omega⟩ = f ⟨2 * r + 2, by omega⟩ := ⟨⟨r, by omega⟩, rfl⟩
            have hch : Classical.choose hyes = ⟨r, by omega⟩ := Fin.ext (by
              have := congrArg Fin.val (f.injective (Classical.choose_spec hyes))
              dsimp only at this ⊢; omega)
            simp only [dite_eq_left hyes, hch]
            rw [hπ₃_last, hπ₃_odd ⟨r, by omega⟩]
            by_cases hr0 : r = 0
            · rw [dite_eq_left hr0]
              have h0 : (⟨2 * (⟨r, by omega⟩ : Fin (r + 1)).val, by omega⟩ :
                  Fin (2 * r + 3)) = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
              rw [h0, hwf0]; simp only [Bool.xor_assoc]
            · rw [dite_eq_right hr0]
              have hr_eq : (⟨2 * (⟨r, by omega⟩ : Fin (r + 1)).val, by omega⟩ :
                  Fin (2 * r + 3)) = ⟨2 * r, by omega⟩ := rfl
              rw [hr_eq]; simp only [Bool.xor_assoc]
          · intro q hnq
            have hno2 : ¬∃ j : Fin (r + 1), f ⟨2 * j.val + 2, by omega⟩ = q :=
              fun ⟨j, hj⟩ => hnq _ hj
            have hno3 : ¬∃ j : Fin (r + 1), f ⟨2 * j.val + 1, by omega⟩ = q :=
              fun ⟨j, hj⟩ => hnq _ hj
            have hno_ev : q ∉ evens := by
              simp only [evens, cnotBusOddEvens, List.mem_map]; rintro ⟨j, _, hj⟩; exact hnq _ hj
            have hno_m : q ∉ measSet := fun h => by
              obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h; exact hnq _ hj
            simp only [π₂, π₃, Equiv.ofBijective_apply, dite_eq_right hno2, dite_eq_right hno3]
            rw [← hw_off q hno_ev]; simp [zCorr, (hnq ⟨2 * r + 2, by omega⟩).symm, hno_m]
        rw [Finset.sum_eq_single w₀]
        · have hw₀_off : ∀ q, q ∉ evens → zCorr q = w₀ q := fun q hnq => by
            have hno : ¬∃ j : Fin r, f ⟨2 * j.val + 2, by omega⟩ = q :=
              fun ⟨j, hj⟩ => hnq (by
                rw [show evens = cnotBusOddEvens f from rfl, cnotBusOddEvens]
                exact List.mem_map.mpr ⟨j, List.mem_finRange j, hj⟩)
            simp [w₀, hno]
          have hw₀_ev : ∀ j : Fin r,
              w₀ (f ⟨2 * j.val + 2, by omega⟩) = (x (f 0) ^^ prefXor m j.val) := fun j => by
            have hyes : ∃ j' : Fin r,
                f ⟨2 * j'.val + 2, by omega⟩ = f ⟨2 * j.val + 2, by omega⟩ := ⟨j, rfl⟩
            have hch : Classical.choose hyes = j := Fin.ext (by
              have := congrArg Fin.val (f.injective (Classical.choose_spec hyes))
              dsimp only at this; omega)
            dsimp only [w₀]; rw [dite_eq_left hyes, hch]
          obtain ⟨hp0, hpev, hpL, hpout⟩ := hπ_eval w₀ hw₀_off
          have hL1_cond : (∀ q, q ∉ odds → π₂ (π₃ w₀) q = x q) ↔
              y = Function.update x (f ⟨2 * r + 2, by omega⟩)
                (x (f ⟨2 * r + 2, by omega⟩) ^^ x (f 0)) := by
            constructor
            · intro h
              funext q
              by_cases hqL : q = f ⟨2 * r + 2, by omega⟩
              · subst hqL
                have hno : f ⟨2 * r + 2, by omega⟩ ∉ odds := by
                  simp only [odds, cnotBusOddOdds, List.mem_map]; rintro ⟨j, _, hj⟩
                  have := congrArg Fin.val (f.injective hj); dsimp only at this; omega
                have hL := h _ hno
                rw [hpL] at hL
                have hy0_eq : y (f 0) = x (f 0) := by
                  have hno0 : f 0 ∉ odds := by
                    simp only [odds, cnotBusOddOdds, List.mem_map]; rintro ⟨j, _, hj⟩
                    have := congrArg Fin.val (f.injective hj)
                    simp only [Fin.val_zero] at this; omega
                  simpa [hp0] using h (f 0) hno0
                simp only [Function.update_self]
                by_cases hr0 : r = 0
                · rw [dite_eq_left hr0, hy0_eq] at hL
                  have hxo : xorOdds m = oddBit m ⟨r, by omega⟩ :=
                    calc xorOdds m = prefXor m r := (hpref_last m).symm
                      _ = prefXor m 0 := congrArg (prefXor m) hr0
                      _ = oddBit m ⟨0, by omega⟩ := hpref_zero m
                      _ = oddBit m ⟨r, by omega⟩ := congrArg (oddBit m) (Fin.ext hr0.symm)
                  rw [hxo] at hL
                  exact bool_xor_cancel2 hL
                · rw [dite_eq_right hr0] at hL
                  have hprev : w₀ (f ⟨2 * r, by omega⟩) = (x (f 0) ^^ prefXor m (r - 1)) := by
                    have := hw₀_ev ⟨r - 1, by omega⟩
                    have heq : 2 * (r - 1) + 2 = 2 * r := by omega
                    simpa [heq] using this
                  have hxo : xorOdds m = (prefXor m (r - 1) ^^ oddBit m ⟨r, by omega⟩) := by
                    rw [← hpref_last]
                    have := hpref_succ m ⟨r - 1, by omega⟩
                    have heq : r - 1 + 1 = r := by omega
                    simpa [heq] using this
                  rw [hprev, hxo] at hL
                  exact bool_xor_cancel3 hL
              · simp only [Function.update_of_ne hqL]
                by_cases hq0 : q = f 0
                · subst hq0
                  have hno0 : f 0 ∉ odds := by
                    simp only [odds, cnotBusOddOdds, List.mem_map]; rintro ⟨j, _, hj⟩
                    have := congrArg Fin.val (f.injective hj)
                    simp only [Fin.val_zero] at this; omega
                  simpa [hp0] using h (f 0) hno0
                · by_cases hqm : q ∈ measSet
                  · rw [hy0 ⟨q, hqm⟩, hx q hqm]
                  · have hnq : ∀ i : Fin (2 * r + 3), f i ≠ q := by
                      intro i hi
                      by_cases hi0 : i.val = 0
                      · exact hq0 (hi.symm.trans (congrArg f (Fin.ext hi0)))
                      · by_cases hiL : i.val = 2 * r + 2
                        · exact hqL (hi.symm.trans (congrArg f (Fin.ext hiL)))
                        · exact hqm (Finset.mem_image.mpr ⟨⟨i.val - 1, by omega⟩, Finset.mem_univ _,
                            by convert hi using 2; exact Fin.ext (by dsimp only; omega)⟩)
                    have hno : q ∉ odds := by
                      simp only [odds, cnotBusOddOdds, List.mem_map]; rintro ⟨j, _,
                        hj⟩; exact hnq _ hj
                    simpa [hpout q hnq] using h q hno
            · intro hy_eq
              have hy0_eq : y (f 0) = x (f 0) := by
                have hne : f 0 ≠ f ⟨2 * r + 2, by omega⟩ := fun h => by
                  have := congrArg Fin.val (f.injective h)
                  simp only [Fin.val_zero] at this; omega
                rw [hy_eq, Function.update_of_ne hne]
              intro q hnq
              by_cases hq0 : q = f 0
              · subst hq0; rw [hp0, hy0_eq]
              · by_cases hqL : q = f ⟨2 * r + 2, by omega⟩
                · subst hqL; rw [hpL, hy0_eq, hy_eq, Function.update_self]
                  by_cases hr0 : r = 0
                  · rw [dite_eq_left hr0]
                    have hxo : xorOdds m = oddBit m ⟨r, by omega⟩ :=
                      calc xorOdds m = prefXor m r := (hpref_last m).symm
                        _ = prefXor m 0 := congrArg (prefXor m) hr0
                        _ = oddBit m ⟨0, by omega⟩ := hpref_zero m
                        _ = oddBit m ⟨r, by omega⟩ := congrArg (oddBit m) (Fin.ext hr0.symm)
                    rw [hxo]
                    cases x (f ⟨2 * r + 2, by omega⟩) <;> cases x (f 0) <;>
                      cases oddBit m ⟨r, by omega⟩ <;> rfl
                  · rw [dite_eq_right hr0]
                    have hprev : w₀ (f ⟨2 * r, by omega⟩) = (x (f 0) ^^ prefXor m (r - 1)) := by
                      have := hw₀_ev ⟨r - 1, by omega⟩
                      have heq : 2 * (r - 1) + 2 = 2 * r := by omega
                      simpa [heq] using this
                    have hxo : xorOdds m = (prefXor m (r - 1) ^^ oddBit m ⟨r, by omega⟩) := by
                      rw [← hpref_last]
                      have := hpref_succ m ⟨r - 1, by omega⟩
                      have heq : r - 1 + 1 = r := by omega
                      simpa [heq] using this
                    rw [hprev, hxo]
                    cases x (f ⟨2 * r + 2, by omega⟩) <;> cases x (f 0) <;>
                      cases prefXor m (r - 1) <;> cases oddBit m ⟨r, by omega⟩ <;> rfl
                · by_cases hqev : ∃ j : Fin r, f ⟨2 * j.val + 2, by omega⟩ = q
                  · obtain ⟨j, rfl⟩ := hqev
                    have hxm : x (f ⟨2 * j.val + 2, by omega⟩) = false :=
                      hx _ (Finset.mem_image.mpr ⟨⟨2 * j.val +
                        1, by omega⟩, Finset.mem_univ _, rfl⟩)
                    rw [hpev j, hxm, hw₀_ev j, hy0_eq]
                    by_cases hj : j.val = 0
                    · rw [dite_eq_left hj]; simp only [hj, hpref_zero]
                      cases x (f 0) <;> cases oddBit m ⟨0, by omega⟩ <;> rfl
                    · rw [dite_eq_right hj]
                      have hprev : w₀ (f ⟨2 * j.val, by omega⟩) =
                          (x (f 0) ^^ prefXor m (j.val - 1)) := by
                        have := hw₀_ev ⟨j.val - 1, by omega⟩
                        have heq : 2 * (j.val - 1) + 2 = 2 * j.val := by omega
                        simpa [heq] using this
                      have hps : prefXor m j.val =
                          (prefXor m (j.val - 1) ^^ oddBit m ⟨j.val, by omega⟩) := by
                        have := hpref_succ m ⟨j.val - 1, by omega⟩
                        have heq : j.val - 1 + 1 = j.val := by omega
                        simpa [heq] using this
                      rw [hprev, hps]
                      cases x (f 0) <;> cases prefXor m (j.val - 1) <;>
                        cases oddBit m ⟨j.val, by omega⟩ <;> rfl
                  · have hnq_all : ∀ i : Fin (2 * r + 3), f i ≠ q := by
                      intro i hi
                      by_cases hi0 : i.val = 0
                      · exact hq0 (hi.symm.trans (congrArg f (Fin.ext hi0)))
                      · by_cases hiL : i.val = 2 * r + 2
                        · exact hqL (hi.symm.trans (congrArg f (Fin.ext hiL)))
                        · by_cases hip : i.val % 2 = 1
                          · exact hnq (by
                              rw [show odds = cnotBusOddOdds f from rfl, cnotBusOddOdds]
                              exact List.mem_map.mpr ⟨⟨i.val / 2, by omega⟩, List.mem_finRange _,
                                by convert hi using 2; exact Fin.ext (by dsimp only; omega)⟩)
                          · exact hqev ⟨⟨i.val / 2 - 1, by omega⟩,
                              by convert hi using 2; exact Fin.ext (by dsimp only; omega)⟩
                    rw [hpout q hnq_all, hy_eq, Function.update_of_ne hqL]
          rw [cnotUnitary_apply]
          by_cases hc_eq : y = Function.update x (f ⟨2 * r + 2, by omega⟩)
              (x (f ⟨2 * r + 2, by omega⟩) ^^ x (f 0))
          · rw [ite_eq_left hc_eq, mul_one]
            have hL1_val : L1Mat (π₂ (π₃ w₀)) x = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (r + 1) := by
              rw [show L1Mat = (singleQubitLayer odds hnd_odds fun _ => Gate.hadamard).matrix from
                rfl, matrix_singleQubitLayer_apply, ite_eq_left (hL1_cond.mpr hc_eq)]
              have heq : (odds.map fun q =>
                  (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
                    (fun _ => π₂ (π₃ w₀) q) (fun _ => x q)) =
                  List.replicate (r + 1) (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
                apply List.ext_getElem
                · simp [odds, cnotBusOddOdds]
                · intro i h1 h2
                  have hi : i < r + 1 := by simp at h2; omega
                  simp only [odds, cnotBusOddOdds, List.map_map, List.getElem_map,
                    List.getElem_finRange, List.getElem_replicate, Function.comp_apply,
                    Fin.val_cast]
                  have hxm : x (f ⟨2 * i + 1, by omega⟩) = false :=
                    hx _ (Finset.mem_image.mpr ⟨⟨2 * i, by omega⟩, Finset.mem_univ _, rfl⟩)
                  rw [Gate.hadamard_apply, hxm]; simp
              rw [heq, List.prod_replicate]
            have hL4_val : L4Mat zCorr w₀ =
                (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ r *
                  ((List.finRange r).map fun j =>
                    if evenBit m j && (x (f 0) ^^ prefXor m j.val) then (-1 : ℂ) else 1).prod := by
              rw [show L4Mat = (singleQubitLayer evens hnd_evens fun _ => Gate.hadamard).matrix
                from rfl, matrix_singleQubitLayer_apply, ite_eq_left hw₀_off]
              simp only [evens, cnotBusOddEvens, List.map_map]
              have heq_list : ((List.finRange r).map fun j =>
                  (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
                    (fun _ => zCorr (f ⟨2 * j.val + 2, by omega⟩))
                    (fun _ => w₀ (f ⟨2 * j.val + 2, by omega⟩))) =
                  ((List.finRange r).map fun j =>
                    (if evenBit m j && (x (f 0) ^^ prefXor m j.val) then (-1 : ℂ) else 1) *
                      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by
                refine List.map_congr_left fun j _ => ?_
                have hneL : f ⟨2 * j.val + 2, by omega⟩ ≠ f ⟨2 * r + 2, by omega⟩ := fun h => by
                  have := congrArg Fin.val (f.injective h); dsimp only at this; omega
                have hmem : f ⟨2 * j.val + 2, by omega⟩ ∈ measSet :=
                  Finset.mem_image.mpr ⟨⟨2 * j.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩
                have hz_ev : zCorr (f ⟨2 * j.val + 2, by omega⟩) = evenBit m j := by
                  simp [zCorr, hneL, hmem, hy0 ⟨_, hmem⟩, evenBit]
                rw [Gate.hadamard_apply, hz_ev, hw₀_ev j]
              change ((List.finRange r).map fun j =>
                  (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
                    (fun _ => zCorr (f ⟨2 * j.val + 2, by omega⟩))
                    (fun _ => w₀ (f ⟨2 * j.val + 2, by omega⟩))).prod = _
              rw [heq_list]
              have hprod_mul : ∀ (l : List (Fin r)) (a : Fin r → ℂ) (k : ℂ),
                  (l.map fun j => a j * k).prod = k ^ l.length * (l.map a).prod := by
                intro l a k
                induction l with
                | nil => simp
                | cons j js ih =>
                  simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ]; ring
              rw [hprod_mul, List.length_finRange]
            have hy0_eq : y (f 0) = x (f 0) := by
              have hne : f 0 ≠ f ⟨2 * r + 2, by omega⟩ := fun h => by
                have := congrArg Fin.val (f.injective h)
                simp only [Fin.val_zero] at this; omega
              rw [hc_eq, Function.update_of_ne hne]
            rw [hL1_val, hL4_val, hy0_eq,
              prod_sign_xor (x (f 0)) (evenBit m) (fun j => prefXor m j.val)]
            have hsign_sq : (if x (f 0) && xorEvens m then (-1 : ℂ) else 1) *
                (if x (f 0) && xorEvens m then (-1 : ℂ) else 1) = 1 := by
              split_ifs <;> norm_num
            have hpow : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ r * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (r + 1) =
                (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (2 * r + 1) := by
              rw [← pow_add]; congr 1; omega
            dsimp only [c, xorEvens] at hsign_sq ⊢
            calc (if x (f 0) && (List.finRange r).foldl (fun acc j => acc ^^ evenBit m j) false
                    then (-1 : ℂ) else 1) *
                  ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ r *
                    ((if x (f 0) && (List.finRange r).foldl (fun acc j => acc ^^ evenBit m j) false
                        then (-1 : ℂ) else 1) *
                      ((List.finRange r).map fun j =>
                        if evenBit m j && prefXor m j.val then (-1 : ℂ) else 1).prod) *
                    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (r + 1))
                = ((if x (f 0) && (List.finRange r).foldl (fun acc j => acc ^^ evenBit m j) false
                      then (-1 : ℂ) else 1) *
                    (if x (f 0) && (List.finRange r).foldl (fun acc j => acc ^^ evenBit m j) false
                      then (-1 : ℂ) else 1)) *
                  ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ r * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (r + 1)) *
                  ((List.finRange r).map fun j =>
                    if evenBit m j && prefXor m j.val then (-1 : ℂ) else 1).prod := by ring
              _ = _ := by rw [hsign_sq, hpow, one_mul]
          · rw [ite_eq_right hc_eq, mul_zero]
            have hL1z : L1Mat (π₂ (π₃ w₀)) x = 0 := by
              rw [show L1Mat = (singleQubitLayer odds hnd_odds fun _ => Gate.hadamard).matrix from
                rfl, matrix_singleQubitLayer_apply, ite_eq_right (fun h => hc_eq (hL1_cond.mp h))]
            rw [hL1z, mul_zero, mul_zero]
        · intro w _ hw_ne
          by_cases hw_off : ∀ q, q ∉ evens → zCorr q = w q
          · by_cases hL1 : ∀ q, q ∉ odds → π₂ (π₃ w) q = x q
            · exfalso; apply hw_ne; funext q
              obtain ⟨hp0, hpev, _, _⟩ := hπ_eval w hw_off
              have hy0_eq : y (f 0) = x (f 0) := by
                have hno0 : f 0 ∉ odds := by
                  simp only [odds, cnotBusOddOdds, List.mem_map]; rintro ⟨j, _, hj⟩
                  have := congrArg Fin.val (f.injective hj)
                  simp only [Fin.val_zero] at this; omega
                simpa [hp0] using hL1 (f 0) hno0
              have hind : ∀ (k : ℕ) (hk : k < r),
                  w (f ⟨2 * k + 2, by omega⟩) = (x (f 0) ^^ prefXor m k) := by
                intro k
                induction k with
                | zero =>
                  intro hk
                  have hno : f ⟨2 * 0 + 2, by omega⟩ ∉ odds := by
                    simp only [odds, cnotBusOddOdds, List.mem_map]; rintro ⟨j, _, hj⟩
                    have := congrArg Fin.val (f.injective hj); dsimp only at this; omega
                  have h0 := hL1 _ hno
                  have hxm : x (f ⟨2 * 0 + 2, by omega⟩) = false :=
                    hx _ (Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩)
                  rw [hpev ⟨0, hk⟩, dite_eq_left rfl, hy0_eq, hxm] at h0
                  rw [hpref_zero]
                  exact bool_xor_eq_of_eq_false h0
                | succ k ihk =>
                  intro hk
                  have hno : f ⟨2 * (k + 1) + 2, by omega⟩ ∉ odds := by
                    simp only [odds, cnotBusOddOdds, List.mem_map]; rintro ⟨j, _, hj⟩
                    have := congrArg Fin.val (f.injective hj); dsimp only at this; omega
                  have hs := hL1 _ hno
                  have hxm : x (f ⟨2 * (k + 1) + 2, by omega⟩) = false :=
                    hx _ (Finset.mem_image.mpr
                      ⟨⟨2 * (k + 1) + 1, by omega⟩, Finset.mem_univ _, rfl⟩)
                  rw [hpev ⟨k + 1, hk⟩, dite_eq_right (Nat.succ_ne_zero k), hxm] at hs
                  have hprev := ihk (by omega)
                  have heq : 2 * (k + 1) = 2 * k + 2 := by omega
                  simp only [heq] at hs
                  rw [hprev] at hs
                  rw [hpref_succ m ⟨k, by omega⟩]
                  exact bool_xor_eq_of_eq_false_assoc hs
              by_cases hqev : ∃ j : Fin r, f ⟨2 * j.val + 2, by omega⟩ = q
              · obtain ⟨j, rfl⟩ := hqev
                have hyes : ∃ j' : Fin r,
                    f ⟨2 * j'.val + 2, by omega⟩ = f ⟨2 * j.val + 2, by omega⟩ := ⟨j, rfl⟩
                have hch : Classical.choose hyes = j := Fin.ext (by
                  have := congrArg Fin.val (f.injective (Classical.choose_spec hyes))
                  dsimp only at this; omega)
                dsimp only [w₀]; rw [dite_eq_left hyes, hch]
                exact hind j.val j.isLt
              · have hno_ev : q ∉ evens := by
                  simp only [evens, cnotBusOddEvens, List.mem_map]; rintro ⟨j, _, hj⟩
                  exact hqev ⟨j, hj⟩
                simp only [w₀, dite_eq_right hqev]
                exact (hw_off q hno_ev).symm
            · have hL1z : L1Mat (π₂ (π₃ w)) x = 0 := by
                rw [show L1Mat = (singleQubitLayer odds hnd_odds fun _ => Gate.hadamard).matrix from
                  rfl, matrix_singleQubitLayer_apply, ite_eq_right hL1]
              rw [hL1z, mul_zero]
          · have hL4z : L4Mat zCorr w = 0 := by
              rw [show L4Mat = (singleQubitLayer evens hnd_evens fun _ => Gate.hadamard).matrix
                from rfl, matrix_singleQubitLayer_apply, ite_eq_right hw_off]
            rw [hL4z, zero_mul]
        · simp
      · intro z _ hz; rw [hcorr_apply z, ite_eq_right (fun h => hz h.1), zero_mul]
      · simp
    · have hzero : ∑ z : Fin W → Bool,
          (((g.corr m).matrix : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) * projMatrix measSet m)
              y z *
            (L4Mat * (permUnitary π₃ : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) *
              (permUnitary π₂ : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) * L1Mat)
              z x = 0 :=
        Finset.sum_eq_zero fun z _ => by
          rw [hcorr_apply z, ite_eq_right (fun h => hy0 h.2), zero_mul]
      rw [hzero, cnotUnitary_apply]
      push Not at hy0; obtain ⟨q, hqt⟩ := hy0
      have hneL : q.1 ≠ f ⟨2 * r + 2, by omega⟩ := by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp q.2
        intro h; have := congrArg Fin.val (f.injective (hj.trans h)); dsimp only at this; omega
      have hneq : y ≠ Function.update x (f ⟨2 * r + 2, by omega⟩)
          (x (f ⟨2 * r + 2, by omega⟩) ^^ x (f 0)) := fun h => by
        have := congrFun h q.1
        rw [Function.update_of_ne hneL, hx q.1 q.2] at this
        exact hqt this
      rw [ite_eq_right hneq, mul_zero]

end Papers.arxiv_2504_20832
