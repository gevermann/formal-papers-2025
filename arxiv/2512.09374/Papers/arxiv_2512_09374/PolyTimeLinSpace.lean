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

public import Papers.arxiv_2512_09374.UniversalHashing
public import Papers.arxiv_2512_09374.UnambiguousClasses
public import CslibFrontier.Computability.Complexity.Problems.STCON.Layered
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Simultaneous Polynomial-Time Linear-Space Combinators & Hash-and-Shift Perturbation

Shared foundations for both reachability (`log2.tex`, `reach.tex`) and semi-unbounded circuit
(`circuit.tex`) catalytic isolation:

1. **`PolyTimeLinSpace`**: closed simultaneous `O((len + 1)^d)` time and `O(len + 1)` space
   `ComputableInO` combinators (`id`, `const`, `fst`, `snd`, `prod`, unconditional `comp`, binary
   arithmetic including `natDiv`/`natMod`, branching, `StackAct` constructors, and fixed-machine
   `ConfigurationGraph` routines `radix`, `vertexBound`, `readRegisters`, `queryIndex`, `valid`,
   `bad`, `startID`, `nextRegisters`, `edgeWithSymbol`).
2. **Base-`γ` Hash-and-Shift Perturbation & `b`-Bit Density Transfer**: `shiftBound`,
   `shiftBound_le`, `two_mul_shiftBound_lt_pow`, `exists_unique_shift_of_perturbation`, and
   `filter_range_bad_cwHashBits_le`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeNTM.ConfigurationGraph
open Cslib Cslib.Complexity

/-! ### 1. Simultaneous Polynomial-Time & Linear-Space Combinators (`PolyTimeLinSpace`) -/

section PolyTimeLinSpaceSec

/-- Simultaneous `O((len + 1)^d)` time and `O(len + 1)` space computability on binary encodings. -/
@[expose] def PolyTimeLinSpace {α β : Type} (f : α → β)
    (encA : α ↪ List Bool) (encB : β ↪ List Bool) : Prop :=
  ∃ d : ℕ, ComputableInO f encA encB
    (fun a => ((encA a).length + 1) ^ d) (fun a => (encA a).length + 1)

namespace PolyTimeLinSpace

variable {α β γ δ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
  {encC : γ ↪ List Bool} {encD : δ ↪ List Bool}

theorem of_inO {f : α → β} {d : ℕ}
    (h : ComputableInO f encA encB
      (fun a => ((encA a).length + 1) ^ d) (fun a => (encA a).length + 1)) :
    PolyTimeLinSpace f encA encB := ⟨d, h⟩

theorem of_enc_eq {f g : α → β} (hf : PolyTimeLinSpace f encA encB)
    (heq : ∀ a, encB (g a) = encB (f a)) : PolyTimeLinSpace g encA encB :=
  let ⟨d, hd⟩ := hf; ⟨d, hd.of_enc_eq heq⟩

theorem of_fun_eq {f g : α → β} (hf : PolyTimeLinSpace f encA encB)
    (heq : ∀ a, g a = f a) : PolyTimeLinSpace g encA encB :=
  hf.of_enc_eq fun a => congrArg encB (heq a)

theorem id : PolyTimeLinSpace (fun a : α => a) encA encA :=
  ⟨1, (ComputableInO.id' (encMid := encA)).mono 1
    (fun a => by simp only [pow_one]; omega) (fun a => by omega)⟩

theorem const (b : β) : PolyTimeLinSpace (fun _ : α => b) encA encB :=
  ⟨1, (ComputableInO.const (encIn := encA) (encMid := encB) b).mono 1
    (fun a => by simp only [pow_one]; omega) (fun a => by omega)⟩

theorem fst : PolyTimeLinSpace (Prod.fst : α × β → α) (encPair encA encB) encA :=
  ⟨1, (ComputableInO.fst encA encB).mono 1
    (fun p => by simp only [pow_one]; omega) (fun p => by omega)⟩

theorem snd : PolyTimeLinSpace (Prod.snd : α × β → β) (encPair encA encB) encB :=
  ⟨1, (ComputableInO.snd encA encB).mono 1
    (fun p => by simp only [pow_one]; omega) (fun p => by omega)⟩

theorem prod {f : α → β} {g : α → γ}
    (hf : PolyTimeLinSpace f encA encB) (hg : PolyTimeLinSpace g encA encC) :
    PolyTimeLinSpace (fun a => (f a, g a)) encA (encPair encB encC) := by
  obtain ⟨df, hdf⟩ := hf
  obtain ⟨dg, hdg⟩ := hg
  refine ⟨max df dg, (hdf.prod hdg).mono 2 (fun a => ?_) (fun a => ?_)⟩
  · have hpos : 0 < (encA a).length + 1 := Nat.succ_pos _
    have h1 := Nat.pow_le_pow_right hpos (le_max_left df dg)
    have h2 := Nat.pow_le_pow_right hpos (le_max_right df dg)
    omega
  · omega

theorem comp {f : β → γ} {g : α → β}
    (hf : PolyTimeLinSpace f encB encC) (hg : PolyTimeLinSpace g encA encB) :
    PolyTimeLinSpace (fun a => f (g a)) encA encC := by
  obtain ⟨df, hdf⟩ := hf
  obtain ⟨dg, hdg⟩ := hg
  obtain ⟨cg, -, hlen⟩ := Internal.NormalForm.inO hdg
  let K := (2 * cg + 1) ^ df + 2 * cg + 3
  refine ⟨max df dg, (hdf.comp hdg).mono K (fun a => ?_) (fun a => ?_)⟩
  · have hbg : (encB (g a)).length + 1 ≤ (2 * cg + 1) * ((encA a).length + 1) := by
      have h0 := hlen a
      have h1 : cg * ((encA a).length + 1 + 1) ≤ (2 * cg) * ((encA a).length + 1) := by
        have : (2 * cg) * ((encA a).length + 1) = cg * (2 * ((encA a).length + 1)) := by ring
        rw [this]; exact Nat.mul_le_mul_left cg (by omega)
      have h2 : (2 * cg + 1) * ((encA a).length + 1) =
          (2 * cg) * ((encA a).length + 1) + ((encA a).length + 1) := by ring
      omega
    have hp1 : ((encB (g a)).length + 1) ^ df ≤
        (2 * cg + 1) ^ df * ((encA a).length + 1) ^ max df dg := by
      calc ((encB (g a)).length + 1) ^ df
          ≤ ((2 * cg + 1) * ((encA a).length + 1)) ^ df := Nat.pow_le_pow_left hbg df
        _ = (2 * cg + 1) ^ df * ((encA a).length + 1) ^ df := mul_pow ..
        _ ≤ (2 * cg + 1) ^ df * ((encA a).length + 1) ^ max df dg :=
            Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left df dg))
    have hp2 : ((encA a).length + 1) ^ dg ≤ ((encA a).length + 1) ^ max df dg :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right df dg)
    have hK : ((2 * cg + 1) ^ df + 1) * ((encA a).length + 1) ^ max df dg ≤
        K * (((encA a).length + 1) ^ max df dg + 1) := by
      have h1 : (2 * cg + 1) ^ df + 1 ≤ K := by dsimp only [K]; omega
      exact (Nat.mul_le_mul_right _ h1).trans (Nat.mul_le_mul_left K (Nat.le_succ _))
    have hdist : ((2 * cg + 1) ^ df + 1) * ((encA a).length + 1) ^ max df dg =
        (2 * cg + 1) ^ df * ((encA a).length + 1) ^ max df dg +
          ((encA a).length + 1) ^ max df dg := by ring
    omega
  · have h0 := hlen a
    have h1 : cg * ((encA a).length + 1 + 1) ≤ (2 * cg) * ((encA a).length + 1) := by
      have : (2 * cg) * ((encA a).length + 1) = cg * (2 * ((encA a).length + 1)) := by ring
      rw [this]; exact Nat.mul_le_mul_left cg (by omega)
    have h2 : (2 * cg + 2) * ((encA a).length + 1) ≤ K * ((encA a).length + 1 + 1) := by
      have : 2 * cg + 2 ≤ K := by dsimp only [K]; omega
      exact (Nat.mul_le_mul_right _ this).trans (Nat.mul_le_mul_left K (Nat.le_succ _))
    have hdist : (2 * cg + 2) * ((encA a).length + 1) =
        (2 * cg) * ((encA a).length + 1) + 2 * ((encA a).length + 1) := by ring
    omega

theorem fst' {f : α → β × γ} (hf : PolyTimeLinSpace f encA (encPair encB encC)) :
    PolyTimeLinSpace (fun a => (f a).1) encA encB := fst.comp hf

theorem snd' {f : α → β × γ} (hf : PolyTimeLinSpace f encA (encPair encB encC)) :
    PolyTimeLinSpace (fun a => (f a).2) encA encC := snd.comp hf

theorem natAdd {f g : α → ℕ}
    (hf : PolyTimeLinSpace f encA encNat) (hg : PolyTimeLinSpace g encA encNat) :
    PolyTimeLinSpace (fun a => f a + g a) encA encNat :=
  (of_inO ComputableInO.natAdd).comp (hf.prod hg)

theorem natSub {f g : α → ℕ}
    (hf : PolyTimeLinSpace f encA encNat) (hg : PolyTimeLinSpace g encA encNat) :
    PolyTimeLinSpace (fun a => f a - g a) encA encNat :=
  (of_inO ComputableInO.natSub).comp (hg.prod hf)

theorem natMul {f g : α → ℕ}
    (hf : PolyTimeLinSpace f encA encNat) (hg : PolyTimeLinSpace g encA encNat) :
    PolyTimeLinSpace (fun a => f a * g a) encA encNat :=
  (of_inO ComputableInO.natMul).comp (hf.prod hg)

theorem natDiv {f g : α → ℕ}
    (hf : PolyTimeLinSpace f encA encNat) (hg : PolyTimeLinSpace g encA encNat) :
    PolyTimeLinSpace (fun a => f a / g a) encA encNat :=
  (of_inO natDiv_inO).comp (hf.prod hg)

theorem natMod {f g : α → ℕ}
    (hf : PolyTimeLinSpace f encA encNat) (hg : PolyTimeLinSpace g encA encNat) :
    PolyTimeLinSpace (fun a => f a % g a) encA encNat :=
  (of_inO natMod_inO).comp (hf.prod hg)

theorem natSucc {f : α → ℕ} (hf : PolyTimeLinSpace f encA encNat) :
    PolyTimeLinSpace (fun a => f a + 1) encA encNat :=
  hf.natAdd (const 1)

theorem natPred {f : α → ℕ} (hf : PolyTimeLinSpace f encA encNat) :
    PolyTimeLinSpace (fun a => f a - 1) encA encNat :=
  hf.natSub (const 1)

theorem natPow {f : α → ℕ} (hf : PolyTimeLinSpace f encA encNat) (k : ℕ) :
    PolyTimeLinSpace (fun a => (f a) ^ k) encA encNat := by
  induction k with
  | zero => exact (const 1).of_fun_eq fun _ => by simp
  | succ k ih => exact (ih.natMul hf).of_fun_eq fun _ => by rw [pow_succ]

theorem natLt {f g : α → ℕ}
    (hf : PolyTimeLinSpace f encA encNat) (hg : PolyTimeLinSpace g encA encNat) :
    PolyTimeLinSpace (fun a => decide (f a < g a)) encA encBool :=
  (of_inO ComputableInO.natLt).comp (hf.prod hg)

theorem eq [DecidableEq β] {f g : α → β}
    (hf : PolyTimeLinSpace f encA encB) (hg : PolyTimeLinSpace g encA encB) :
    PolyTimeLinSpace (fun a => decide (f a = g a)) encA encBool := by
  have heq : PolyTimeLinSpace (fun p : β × β => decide (p.1 = p.2))
      (encPair encB encB) encBool :=
    ⟨2, (ComputableInO.eq encB).mono 2 (fun p => by
      have h1 := length_le_encPair_left encB encB p
      have h2 := length_le_encPair_right encB encB p
      set L := (encPair encB encB p).length + 1
      have hm1 : (encB p.1).length + 1 ≤ L := by omega
      have hm2 : (encB p.1).length + (encB p.2).length + 1 ≤ 2 * L := by omega
      have hmul := Nat.mul_le_mul hm1 hm2
      have hring : L * (2 * L) = 2 * L ^ 2 := by ring
      omega)
      (fun p => by omega)⟩
  exact heq.comp (hf.prod hg)

theorem boolNot {f : α → Bool} (hf : PolyTimeLinSpace f encA encBool) :
    PolyTimeLinSpace (fun a => !f a) encA encBool :=
  let ⟨d, hd⟩ := hf; ⟨d, hd.not'⟩

theorem boolAnd {f g : α → Bool}
    (hf : PolyTimeLinSpace f encA encBool) (hg : PolyTimeLinSpace g encA encBool) :
    PolyTimeLinSpace (fun a => f a && g a) encA encBool := by
  obtain ⟨df, hdf⟩ := hf; obtain ⟨dg, hdg⟩ := hg
  refine ⟨max df dg, (hdf.and' hdg).mono 2 (fun a => ?_) (fun a => ?_)⟩
  · have hpos : 0 < (encA a).length + 1 := Nat.succ_pos _
    have h1 := Nat.pow_le_pow_right hpos (le_max_left df dg)
    have h2 := Nat.pow_le_pow_right hpos (le_max_right df dg)
    omega
  · omega

theorem boolOr {f g : α → Bool}
    (hf : PolyTimeLinSpace f encA encBool) (hg : PolyTimeLinSpace g encA encBool) :
    PolyTimeLinSpace (fun a => f a || g a) encA encBool := by
  obtain ⟨df, hdf⟩ := hf; obtain ⟨dg, hdg⟩ := hg
  refine ⟨max df dg, (hdf.or' hdg).mono 2 (fun a => ?_) (fun a => ?_)⟩
  · have hpos : 0 < (encA a).length + 1 := Nat.succ_pos _
    have h1 := Nat.pow_le_pow_right hpos (le_max_left df dg)
    have h2 := Nat.pow_le_pow_right hpos (le_max_right df dg)
    omega
  · omega

theorem natLe {f g : α → ℕ}
    (hf : PolyTimeLinSpace f encA encNat) (hg : PolyTimeLinSpace g encA encNat) :
    PolyTimeLinSpace (fun a => decide (f a ≤ g a)) encA encBool :=
  (hg.natLt hf).boolNot.of_fun_eq fun a => by cases Nat.decLe (f a) (g a) <;> simp_all; omega

theorem ite {c : α → Bool} {f g : α → β}
    (hc : PolyTimeLinSpace c encA encBool)
    (hf : PolyTimeLinSpace f encA encB) (hg : PolyTimeLinSpace g encA encB) :
    PolyTimeLinSpace (fun a => if c a then f a else g a) encA encB := by
  obtain ⟨dc, hdc⟩ := hc; obtain ⟨df, hdf⟩ := hf; obtain ⟨dg, hdg⟩ := hg
  let d := max dc (max df dg)
  refine ⟨d, (hdc.ite hdf hdg).mono 2 (fun a => ?_) (fun a => ?_)⟩
  · have hpos : 0 < (encA a).length + 1 := Nat.succ_pos _
    have h1 : ((encA a).length + 1) ^ dc ≤ ((encA a).length + 1) ^ d :=
      Nat.pow_le_pow_right hpos (le_max_left dc (max df dg))
    have h2 : ((encA a).length + 1) ^ df ≤ ((encA a).length + 1) ^ d :=
      Nat.pow_le_pow_right hpos ((le_max_left df dg).trans (le_max_right dc _))
    have h3 : ((encA a).length + 1) ^ dg ≤ ((encA a).length + 1) ^ d :=
      Nat.pow_le_pow_right hpos ((le_max_right df dg).trans (le_max_right dc _))
    split_ifs <;> omega
  · split_ifs <;> omega

theorem iteDecide {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : PolyTimeLinSpace (fun a => decide (p a)) encA encBool)
    (hf : PolyTimeLinSpace f encA encB) (hg : PolyTimeLinSpace g encA encB) :
    PolyTimeLinSpace (fun a => if p a then f a else g a) encA encB :=
  (hp.ite hf hg).of_fun_eq fun a => by by_cases h : p a <;> simp [h]

theorem natMin {f g : α → ℕ}
    (hf : PolyTimeLinSpace f encA encNat) (hg : PolyTimeLinSpace g encA encNat) :
    PolyTimeLinSpace (fun a => min (f a) (g a)) encA encNat :=
  (iteDecide (hf.natLe hg) hf hg).of_fun_eq fun a => by
    by_cases h : f a ≤ g a <;> simp [min_def, h]

theorem all {ι : Type} (l : List ι) {f : ι → α → Bool}
    (hf : ∀ i, PolyTimeLinSpace (f i) encA encBool) :
    PolyTimeLinSpace (fun a => (l.map fun i => f i a).all _root_.id) encA encBool := by
  induction l with
  | nil => exact const true
  | cons i l ih => exact (hf i).boolAnd ih

theorem any {ι : Type} (l : List ι) {f : ι → α → Bool}
    (hf : ∀ i, PolyTimeLinSpace (f i) encA encBool) :
    PolyTimeLinSpace (fun a => l.any fun i => f i a) encA encBool := by
  induction l with
  | nil => exact const false
  | cons i l ih => exact (hf i).boolOr ih

theorem optionBoolCases {o : α → Option Bool} {fN fF fT : α → β}
    (ho : PolyTimeLinSpace o encA (encOption encBool))
    (hN : PolyTimeLinSpace fN encA encB)
    (hF : PolyTimeLinSpace fF encA encB)
    (hT : PolyTimeLinSpace fT encA encB) :
    PolyTimeLinSpace
      (fun a => match o a with | none => fN a | some false => fF a | some true => fT a)
      encA encB :=
  (iteDecide (ho.eq (const none)) hN
    (iteDecide (ho.eq (const (some false))) hF hT)).of_fun_eq fun a => by
      cases h : o a with
      | none => simp
      | some b => cases b <;> simp

theorem stackAct_const (a : StackAct) :
    PolyTimeLinSpace (fun _ : α => a) encA encStackAct := const a

theorem stackAct_push {f : α → Bool} (hf : PolyTimeLinSpace f encA encBool) :
    PolyTimeLinSpace (fun x => StackAct.push (f x)) encA encStackAct :=
  (hf.ite (const (.push true)) (const (.push false))).of_fun_eq fun x => by cases f x <;> rfl

theorem stackAct_readInput {f : α → ℕ} (hf : PolyTimeLinSpace f encA encNat) :
    PolyTimeLinSpace (fun x => StackAct.readInput (f x)) encA encStackAct := by
  obtain ⟨d, hd⟩ := hf
  refine ⟨max d 1, (ComputableInO.stackAct_readInput hd).mono 2 (fun x => ?_) (fun x => ?_)⟩
  · have hpos : 0 < (encA x).length + 1 := Nat.succ_pos _
    have h1 := Nat.pow_le_pow_right hpos (le_max_left d 1)
    have h2 : (encA x).length + 1 ≤ ((encA x).length + 1) ^ max d 1 := by
      simpa only [pow_one] using Nat.pow_le_pow_right hpos (le_max_right d 1)
    omega
  · omega

/-! #### Fixed-machine `ConfigurationGraph` routines in `PolyTimeLinSpace` -/

theorem digit_ptls (i : ℕ) :
    PolyTimeLinSpace (fun p : ℕ × ℕ => Cslib.Radix.digit p.1 p.2 i)
      (encPair encNat encNat) encNat := by
  induction i with
  | zero => exact snd.natMod fst
  | succ i ih => exact ih.comp (fst.prod (snd.natDiv fst))

theorem component_ptls {ι : Type} [Fintype ι] (i : ι) :
    PolyTimeLinSpace (fun p : ℕ × ℕ => Cslib.Radix.component p.1 p.2 i)
      (encPair encNat encNat) encNat :=
  digit_ptls (Fintype.equivFin ι i).val

theorem pack_ptls {ι : Type} [Fintype ι] {B : α → ℕ} {f : α → ι → ℕ}
    (hB : PolyTimeLinSpace B encA encNat)
    (hf : ∀ i, PolyTimeLinSpace (fun a => f a i) encA encNat) :
    PolyTimeLinSpace (fun a => Cslib.Radix.pack (B a) (f a)) encA encNat := by
  have hlist : ∀ l : List ι,
      PolyTimeLinSpace (fun a => Nat.ofDigits (B a) (l.map (f a))) encA encNat := by
    intro l
    induction l with
    | nil => exact const 0
    | cons i l ih => exact (hf i).natAdd (hB.natMul ih)
  exact (hlist (List.ofFn (Fintype.equivFin ι).symm)).of_fun_eq fun a => by
    simp [Cslib.Radix.pack, List.map_ofFn, Function.comp_def]

theorem radix_ptls (D : ℕ) {n : α → ℕ} (hn : PolyTimeLinSpace n encA encNat) :
    PolyTimeLinSpace (fun a => radix D (n a)) encA encNat :=
  (hn.natAdd (const 2)).natPow D

theorem vertexBound_ptls (k : ℕ) {B : α → ℕ} (hB : PolyTimeLinSpace B encA encNat) :
    PolyTimeLinSpace (fun a => vertexBound (k := k) (B a)) encA encNat :=
  hB.natPow (Fintype.card (Register k))

theorem readRegisters_ptls {k : ℕ} {B u : α → ℕ}
    (hB : PolyTimeLinSpace B encA encNat) (hu : PolyTimeLinSpace u encA encNat)
    (i : Register k) :
    PolyTimeLinSpace (fun a => readRegisters (B a) (u a) i) encA encNat :=
  (component_ptls i).comp (hB.prod hu)

theorem queryIndex_ptls {k : ℕ} {B u : α → ℕ}
    (hB : PolyTimeLinSpace B encA encNat) (hu : PolyTimeLinSpace u encA encNat) :
    PolyTimeLinSpace (fun a => queryIndex (k := k) (B a) (u a)) encA encNat :=
  (readRegisters_ptls hB hu .inputPos).natPred

theorem valid_ptls {k : ℕ} {State : Type} [Fintype State] {B n u : α → ℕ}
    (hB : PolyTimeLinSpace B encA encNat) (hn : PolyTimeLinSpace n encA encNat)
    (hu : PolyTimeLinSpace u encA encNat) :
    PolyTimeLinSpace (fun a => valid (k := k) (State := State) (B a) (n a) (u a)) encA encBool := by
  have hr := readRegisters_ptls (k := k) hB hu
  have hh := all (List.ofFn fun i : Fin k => i) (fun i => (hr (.head i)).natLt (const 3))
  exact ((((hu.natLt (vertexBound_ptls k hB)).boolAnd
    ((hr .inputPos).natLt (hn.natAdd (const 2)))).boolAnd
    ((hr .control).natLt (const (Fintype.card (Option State))))).boolAnd
    ((hr .output).natLt (const 3))).boolAnd hh |>.of_fun_eq fun a => by
      simp [valid, List.map_ofFn, Function.comp_def]

theorem bad_ptls {k : ℕ} {State : Type} [Fintype State] {B n u : α → ℕ}
    (hB : PolyTimeLinSpace B encA encNat) (hn : PolyTimeLinSpace n encA encNat)
    (hu : PolyTimeLinSpace u encA encNat) :
    PolyTimeLinSpace (fun a => bad (k := k) (State := State) (B a) (n a) (u a)) encA encBool :=
  ((valid_ptls (State := State) hB hn hu).boolAnd
    ((readRegisters_ptls hB hu .control).eq (const (stateCode (none : Option State))))).boolAnd
    ((readRegisters_ptls hB hu .output).eq (const 1))

theorem startID_ptls {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) {B : α → ℕ} (hB : PolyTimeLinSpace B encA encNat) :
    PolyTimeLinSpace (fun a => startID ntm (B a)) encA encNat :=
  pack_ptls hB fun i => match i with
    | .inputPos => const 1
    | .control => const (stateCode (some ntm.q₀))
    | .output => const 0
    | .head _ => const 0
    | .left _ => const 0
    | .right _ => const 0

theorem nextRegisters_ptls {k : ℕ} {State : Type} [Fintype State]
    {n : α → ℕ} {r : α → Register k → ℕ}
    (hn : PolyTimeLinSpace n encA encNat)
    (hr : ∀ i, PolyTimeLinSpace (fun a => r a i) encA encNat)
    (act : Action k Bool State) (i : Register k) :
    PolyTimeLinSpace (fun a => nextRegisters (n a) (r a) act i) encA encNat := by
  cases i with
  | inputPos =>
    cases hm : act.inputTape with
    | neg => simpa only [nextRegisters, hm, inputMove] using (hr .inputPos).natPred
    | zero => simpa only [nextRegisters, hm, inputMove] using hr .inputPos
    | pos =>
      simpa only [nextRegisters, hm, inputMove] using
        (hr .inputPos).natSucc.natMin hn.natSucc
  | control => exact const _
  | output =>
    cases ho : act.output with
    | none => simpa only [nextRegisters, ho, outputStep] using hr .output
    | some b =>
      simpa only [nextRegisters, ho, outputStep] using
        iteDecide ((hr .output).eq (const 0)) (const (if b then 1 else 2)) (const 2)
  | head i | left i | right i =>
    have hh : PolyTimeLinSpace
        (fun a => (act.workTapes i).1.elim (r a (.head i)) symbolCode) encA encNat := by
      cases (act.workTapes i).1 with
      | none => exact hr (.head i)
      | some b => exact const _
    have h3 : PolyTimeLinSpace (fun _ : α => 3) encA encNat := const 3
    cases hm : (act.workTapes i).2 <;>
      simp only [nextRegisters, tapeStep, hm] <;>
      first
      | exact hh
      | exact hr _
      | exact (hr _).natMod h3
      | exact (hr _).natDiv h3
      | exact hh.natAdd (h3.natMul (hr _))

theorem edgeWithSymbol_ptls {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) {B n u v : α → ℕ} {sym : α → Option Bool}
    (hB : PolyTimeLinSpace B encA encNat) (hn : PolyTimeLinSpace n encA encNat)
    (hu : PolyTimeLinSpace u encA encNat) (hv : PolyTimeLinSpace v encA encNat)
    (hsym : PolyTimeLinSpace sym encA (encOption encBool)) :
    PolyTimeLinSpace (fun a => edgeWithSymbol ntm (B a) (n a) (u a) (v a) (sym a))
      encA encBool := by
  have hr := readRegisters_ptls (k := k) hB hu
  have hInpSym : PolyTimeLinSpace
      (fun a => inputSymbol (n a) (readRegisters (k := k) (B a) (u a) .inputPos) (sym a))
      encA (encOption encBool) := by
    have hc := ((hr .inputPos).eq (const 0)).boolOr ((hr .inputPos).eq hn.natSucc)
    exact (hc.ite (const none) hsym).of_fun_eq fun a => by
      simp [inputSymbol, Bool.or_eq_true, decide_eq_true_eq]
  have hMatch (t : Instruction k State) :
      PolyTimeLinSpace (fun a => matchesEntry (n a) (readRegisters (k := k) (B a) (u a)) (sym a) t)
        encA encBool := by
    have hc := (hr .control).eq (const (stateCode (some t.state)))
    have hi := hInpSym.eq (const t.input)
    have hh := all (List.ofFn fun i : Fin k => i)
      (fun i => (hr (.head i)).eq (const (symbolCode (t.workTapes i))))
    exact ((hc.boolAnd hi).boolAnd hh).of_fun_eq fun a => by
      simp [matchesEntry, List.map_ofFn, Function.comp_def]
  have hFits (act : Action k Bool State) :
      PolyTimeLinSpace
        (fun a => fitsB (B a) (nextRegisters (n a) (readRegisters (k := k) (B a) (u a)) act))
        encA encBool :=
    (all (Finset.univ.toList : List (Register k))
      (fun i => (nextRegisters_ptls hn hr act i).natLt hB)).of_fun_eq fun a => by
      simp [fitsB, List.all_map]
  have hAny := any (instructions ntm) fun t =>
    ((hMatch t).boolAnd (hFits t.action)).boolAnd
      (hv.eq (pack_ptls hB (nextRegisters_ptls hn hr t.action)))
  exact (((valid_ptls (State := State) hB hn hu).boolAnd
    (valid_ptls (State := State) hB hn hv)).boolAnd
    ((((hr .control).eq (const (stateCode (none : Option State)))).boolAnd
      (hv.eq hu)).boolOr hAny))

end PolyTimeLinSpace

end PolyTimeLinSpaceSec

/-! ### 2. Base-`γ` Hash-and-Shift Perturbation & `b`-Bit Density Transfer -/

section ShiftPerturbation

/-- Cumulative perturbation bound across `j` shifted hash levels (`S(0)=0`, `S(j+1)=2S(j)+rγ^j`). -/
@[expose] def shiftBound (r γ : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 * shiftBound r γ j + r * γ ^ j

theorem shiftBound_le {r γ : ℕ} (hγ : 4 ≤ γ) :
    ∀ j, 1 ≤ j → shiftBound r γ j ≤ 2 * r * γ ^ (j - 1) := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    cases k with
    | zero => simp [shiftBound]; omega
    | succ m =>
      have hm : shiftBound r γ (m + 1) ≤ 2 * r * γ ^ m := by
        simpa only [Nat.add_sub_cancel] using ih (Nat.succ_pos m)
      change 2 * shiftBound r γ (m + 1) + r * γ ^ (m + 1) ≤ 2 * r * γ ^ (m + 1)
      have h1 : 2 * shiftBound r γ (m + 1) ≤ 4 * r * γ ^ m := by
        have := Nat.mul_le_mul_left 2 hm
        have hring : 2 * (2 * r * γ ^ m) = 4 * r * γ ^ m := by ring
        omega
      have h2 : 4 * r * γ ^ m ≤ r * γ ^ (m + 1) := by
        rw [pow_succ']
        have hring : r * (γ * γ ^ m) = γ * (r * γ ^ m) := by ring
        have hring2 : 4 * r * γ ^ m = 4 * (r * γ ^ m) := by ring
        rw [hring, hring2]
        exact Nat.mul_le_mul_right _ hγ
      have h3 : r * γ ^ (m + 1) + r * γ ^ (m + 1) = 2 * r * γ ^ (m + 1) := by ring
      omega

/-- With `γ = 8 * r + 1` (`r ≥ 1`), twice the doubled perturbation bound is strictly `< γ ^ j`. -/
theorem two_mul_shiftBound_lt_pow {r : ℕ} (hr : 1 ≤ r) (j : ℕ) :
    2 * (2 * shiftBound r (8 * r + 1) j) < (8 * r + 1) ^ j := by
  cases j with
  | zero => simp [shiftBound]
  | succ k =>
    have hγ : 4 ≤ 8 * r + 1 := by omega
    have hle := shiftBound_le (r := r) hγ (k + 1) (Nat.succ_pos k)
    simp only [Nat.add_sub_cancel] at hle
    have hpow : 1 ≤ (8 * r + 1) ^ k := Nat.one_le_pow k _ (by omega)
    rw [pow_succ']
    have h1 : 2 * (2 * shiftBound r (8 * r + 1) (k + 1)) ≤ 8 * r * (8 * r + 1) ^ k := by
      have := Nat.mul_le_mul_left 4 hle
      have hr1 : 4 * (2 * r * (8 * r + 1) ^ k) = 8 * r * (8 * r + 1) ^ k := by ring
      have hr2 : 2 * (2 * shiftBound r (8 * r + 1) (k + 1)) =
          4 * shiftBound r (8 * r + 1) (k + 1) := by ring
      omega
    have h2 : (8 * r + 1) * (8 * r + 1) ^ k = 8 * r * (8 * r + 1) ^ k + (8 * r + 1) ^ k := by ring
    omega

/-- **Base-`γ` perturbation uniqueness**: if `A₁ ∈ [B₁, B₁ + P]`, `A₂ ∈ [B₂, B₂ + P]` with
`2 * P < G`, then any collision `A₁ + hu * G = A₂ + hv * G` uniquely fixes `hu - hv = δ`
independently of `A₁, A₂, hu, hv`. -/
theorem exists_unique_shift_of_perturbation {B₁ B₂ G P : ℕ} (hP : 2 * P < G) :
    ∃ δ : ℤ, ∀ (A₁ A₂ hu hv : ℕ),
      B₁ ≤ A₁ → A₁ ≤ B₁ + P → B₂ ≤ A₂ → A₂ ≤ B₂ + P →
      A₁ + hu * G = A₂ + hv * G → (hu : ℤ) = δ + (hv : ℤ) := by
  by_cases hex : ∃ (A₁ A₂ hu hv : ℕ),
      B₁ ≤ A₁ ∧ A₁ ≤ B₁ + P ∧ B₂ ≤ A₂ ∧ A₂ ≤ B₂ + P ∧ A₁ + hu * G = A₂ + hv * G
  · obtain ⟨A₁₀, A₂₀, hu₀, hv₀, hB1₀, hA1₀, hB2₀, hA2₀, heq₀⟩ := hex
    refine ⟨(hu₀ : ℤ) - (hv₀ : ℤ), fun A₁ A₂ hu hv hB1 hA1 hB2 hA2 heq => ?_⟩
    set d : ℤ := ((hu : ℤ) - (hv : ℤ)) - ((hu₀ : ℤ) - (hv₀ : ℤ))
    have hmul : d * (G : ℤ) = ((A₂ : ℤ) - (A₂₀ : ℤ)) - ((A₁ : ℤ) - (A₁₀ : ℤ)) := by
      have hz1 : (A₁ : ℤ) + (hu : ℤ) * (G : ℤ) = (A₂ : ℤ) + (hv : ℤ) * (G : ℤ) := by
        exact_mod_cast heq
      have hz0 : (A₁₀ : ℤ) + (hu₀ : ℤ) * (G : ℤ) = (A₂₀ : ℤ) + (hv₀ : ℤ) * (G : ℤ) := by
        exact_mod_cast heq₀
      dsimp only [d]; linarith
    have habs : |d * (G : ℤ)| < (G : ℤ) := by
      rw [hmul, abs_lt]
      constructor <;> omega
    have hd0 : d = 0 := by
      by_contra hne
      have hd1 : (1 : ℤ) ≤ |d| := Int.one_le_abs hne
      have hG0 : (0 : ℤ) < (G : ℤ) := by omega
      have hge : (G : ℤ) ≤ |d| * (G : ℤ) := by nlinarith
      rw [abs_mul, abs_of_pos hG0] at habs
      omega
    dsimp only [d] at hd0; omega
  · refine ⟨0, fun A₁ A₂ hu hv hB1 hA1 hB2 hA2 heq => ?_⟩
    exact absurd ⟨A₁, A₂, hu, hv, hB1, hA1, hB2, hA2, heq⟩ hex

/-- **Power-of-two `b`-bit bad-seed density transfer** matching `CatalyticHashCompressCompile`'s
`hdens` obligation: if `r * |Bad| ≤ K * M`, `M ≤ 2 ^ b`, and `2 * K * 2 ^ s ≤ r`, then at most
`2 ^ (b - s)` seeds in `List.range (2 ^ b)` fail `good`. -/
theorem filter_range_bad_cwHashBits_le {m r b s K : ℕ}
    (hr : 0 < r) (hsb : s ≤ b)
    (hM_le : cwSeedSpace m r ≤ 2 ^ b)
    (hr_ge : 2 * K * 2 ^ s ≤ r)
    (Bad : Fin (cwPrime m r - 1) × Fin (cwPrime m r) → Prop) [DecidablePred Bad]
    (hBad : r * (Finset.univ.filter Bad).card ≤ K * cwSeedSpace m r)
    (good : ℕ → Bool)
    (hgood : ∀ seed < 2 ^ b, good seed = false →
      Bad (⟨(seed % cwSeedSpace m r) / cwPrime m r, Nat.div_lt_of_lt_mul (by
          rw [mul_comm]; exact Nat.mod_lt _ (cwSeedSpace_pos m r))⟩,
        ⟨(seed % cwSeedSpace m r) % cwPrime m r, Nat.mod_lt _ (cwPrime_spec m r).1.pos⟩)) :
    ((List.range (2 ^ b)).filter fun h => !good h).length ≤ 2 ^ (b - s) := by
  classical
  have hMpos : 0 < cwSeedSpace m r := cwSeedSpace_pos m r
  have hlist_eq : ((List.range (2 ^ b)).filter fun h => !good h).length =
      (Finset.univ.filter fun x : Fin (2 ^ b) => !good x.val).card := by
    have hmap : List.range (2 ^ b) = (List.finRange (2 ^ b)).map Fin.val := by
      apply List.ext_getElem <;> simp
    rw [hmap, List.filter_map, List.length_map]
    change ((List.finRange (2 ^ b)).filter fun x : Fin (2 ^ b) => !good x.val).length = _
    have hnodup : ((List.finRange (2 ^ b)).filter (fun x : Fin (2 ^ b) => !good x.val)).Nodup :=
      (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext x; simp
  rw [hlist_eq]
  have hsub : (Finset.univ.filter fun x : Fin (2 ^ b) => !good x.val) ⊆
      Finset.univ.filter fun x : Fin (2 ^ b) =>
        Bad (⟨(x.val % cwSeedSpace m r) / cwPrime m r,
            Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.mod_lt _ hMpos)⟩,
          ⟨(x.val % cwSeedSpace m r) % cwPrime m r, Nat.mod_lt _ (cwPrime_spec m r).1.pos⟩) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hx ⊢
    exact hgood x.val x.isLt hx
  have hcard1 := (Finset.card_le_card hsub).trans (card_bad_cwHashBits_le m r b Bad)
  have hq1 : 1 ≤ 2 ^ b / cwSeedSpace m r := Nat.div_pos hM_le hMpos
  have hq2 : 2 ^ b / cwSeedSpace m r + 1 ≤ 2 * (2 ^ b / cwSeedSpace m r) := by omega
  have hr_mul : r * (Finset.univ.filter fun x : Fin (2 ^ b) => !good x.val).card ≤
      2 * K * 2 ^ b := by
    calc r * (Finset.univ.filter fun x : Fin (2 ^ b) => !good x.val).card
        ≤ r * ((2 ^ b / cwSeedSpace m r + 1) * (Finset.univ.filter Bad).card) :=
          Nat.mul_le_mul_left r hcard1
      _ ≤ r * ((2 * (2 ^ b / cwSeedSpace m r)) * (Finset.univ.filter Bad).card) :=
          Nat.mul_le_mul_left r (Nat.mul_le_mul_right _ hq2)
      _ = 2 * (2 ^ b / cwSeedSpace m r) * (r * (Finset.univ.filter Bad).card) := by ring
      _ ≤ 2 * (2 ^ b / cwSeedSpace m r) * (K * cwSeedSpace m r) := Nat.mul_le_mul_left _ hBad
      _ = 2 * K * (cwSeedSpace m r * (2 ^ b / cwSeedSpace m r)) := by ring
      _ ≤ 2 * K * 2 ^ b := Nat.mul_le_mul_left _ (Nat.mul_div_le (2 ^ b) (cwSeedSpace m r))
  have hpow_split : 2 ^ b = 2 ^ s * 2 ^ (b - s) := by
    rw [← pow_add, Nat.add_sub_of_le hsb]
  by_cases hK0 : K = 0
  · subst hK0; simp only [zero_mul, mul_zero] at hr_mul
    have hc0 : (Finset.univ.filter fun x : Fin (2 ^ b) => !good x.val).card = 0 :=
      (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hr_mul)).resolve_left hr.ne'
    rw [hc0]; exact Nat.zero_le _
  · have h2K_pos : 0 < 2 * K := by omega
    have hstep : 2 * K * 2 ^ s *
        (Finset.univ.filter fun x : Fin (2 ^ b) => !good x.val).card ≤
        2 * K * 2 ^ s * 2 ^ (b - s) := by
      calc 2 * K * 2 ^ s * (Finset.univ.filter fun x : Fin (2 ^ b) => !good x.val).card
          ≤ r * (Finset.univ.filter fun x : Fin (2 ^ b) => !good x.val).card :=
            Nat.mul_le_mul_right _ hr_ge
        _ ≤ 2 * K * 2 ^ b := hr_mul
        _ = 2 * K * 2 ^ s * 2 ^ (b - s) := by rw [hpow_split]; ring
    exact Nat.le_of_mul_le_mul_left hstep (Nat.mul_pos h2K_pos (by positivity))

end ShiftPerturbation

/-! ### Semantic API Lemmas -/

theorem shiftBound_zero (r γ : ℕ) : shiftBound r γ 0 = 0 := rfl

theorem shiftBound_succ (r γ j : ℕ) :
    shiftBound r γ (j + 1) = 2 * shiftBound r γ j + r * γ ^ j := rfl

end Papers.arxiv_2512_09374
