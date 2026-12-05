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

public import Papers.arxiv_2512_09374.TC1ZModIMM
public import Papers.arxiv_2512_09374.TC1BoolIMM
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith

/-!
# Logspace-Uniform `LayeredBlock` Composition Calculus (`UniformBlockSpec`)

Provides a composable logspace-uniformity calculus (`UniformBlockSpec`) over `LayeredBlock`:
`comap`, `oneLayer`, `routeLayer`, `seq`, `padRight`, `shift`, `parRep`, `immZMod`, `boolImm`, and
`toUniformTC1Family`. Composing circuit stages via `UniformBlockSpec` automatically discharges
all `UniformTC1Family` logspace-uniformity obligations (`depth`, `width`, `fanIn`, `wireWeight`,
`thresh`, `neg`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity

/-! ### 1. Tuple Encodings, Conditional Helpers, and Logspace Projections -/

section TupleEnc

/-- Match a non-dependent `if P` against a dependent `if hq : Q` under `P ↔ Q`. -/
theorem ite_eq_dite_of_iff {α : Type*} {P Q : Prop} [Decidable P] [Decidable Q]
    {a : α} {b : Q → α} {c : α} (h : P ↔ Q) (hb : ∀ hq, a = b hq) :
    (if P then a else c) = (if hq : Q then b hq else c) := by
  by_cases hp : P
  · have hq : Q := h.mp hp
    simp only [hp, hq, ↓reduceIte, ↓reduceDIte, hb hq]
  · have hnq : ¬ Q := mt h.mpr hp
    simp only [hp, hnq, ↓reduceIte, ↓reduceDIte]

/-- Match a non-dependent `if P` against a non-dependent `if Q` under `P ↔ Q`. -/
theorem ite_eq_ite_of_iff {α : Type*} {P Q : Prop} [Decidable P] [Decidable Q]
    {a b c d : α} (h : P ↔ Q) (h1 : P → a = b) (h2 : ¬ P → c = d) :
    (if P then a else c) = (if Q then b else d) := by
  by_cases hp : P
  · have hq : Q := h.mp hp
    simp only [hp, hq, ↓reduceIte, h1 hp]
  · have hnq : ¬ Q := mt h.mpr hp
    simp only [hp, hnq, ↓reduceIte, h2 hp]

/-- Parameterized wire-weight query tuple `(x, ℓ, dst, src)`. -/
abbrev WWTuple (β : Type) := β × ℕ × ℕ × ℕ

/-- Parameterized threshold/negation query tuple `(x, ℓ, dst)`. -/
abbrev ThTuple (β : Type) := β × ℕ × ℕ

/-- Standard nested-pair encoding for `WWTuple β`. -/
@[expose] def encWWTuple {β : Type} (encB : β ↪ List Bool) : WWTuple β ↪ List Bool :=
  encPair encB (encPair encNat (encPair encNat encNat))

/-- Standard nested-pair encoding for `ThTuple β`. -/
@[expose] def encThTuple {β : Type} (encB : β ↪ List Bool) : ThTuple β ↪ List Bool :=
  encPair encB (encPair encNat encNat)

theorem ww_fst {β : Type} (encB : β ↪ List Bool) :
    ComputableInSpace (fun p : WWTuple β => p.1) (encWWTuple encB) encB
      (fun p => (encWWTuple encB p).length) :=
  ComputableInSpace.fst encB (encPair encNat (encPair encNat encNat))

theorem ww_layer {β : Type} (encB : β ↪ List Bool) :
    ComputableInSpace (fun p : WWTuple β => p.2.1) (encWWTuple encB) encNat
      (fun p => (encWWTuple encB p).length) :=
  budget_comp_linear (ComputableInSpace.fst encNat (encPair encNat encNat))
    (ComputableInSpace.snd encB (encPair encNat (encPair encNat encNat)))

theorem ww_dst {β : Type} (encB : β ↪ List Bool) :
    ComputableInSpace (fun p : WWTuple β => p.2.2.1) (encWWTuple encB) encNat
      (fun p => (encWWTuple encB p).length) :=
  budget_comp_linear (ComputableInSpace.fst encNat encNat)
    (budget_comp_linear (ComputableInSpace.snd encNat (encPair encNat encNat))
      (ComputableInSpace.snd encB (encPair encNat (encPair encNat encNat))))

theorem ww_src {β : Type} (encB : β ↪ List Bool) :
    ComputableInSpace (fun p : WWTuple β => p.2.2.2) (encWWTuple encB) encNat
      (fun p => (encWWTuple encB p).length) :=
  budget_comp_linear (ComputableInSpace.snd encNat encNat)
    (budget_comp_linear (ComputableInSpace.snd encNat (encPair encNat encNat))
      (ComputableInSpace.snd encB (encPair encNat (encPair encNat encNat))))

theorem th_fst {β : Type} (encB : β ↪ List Bool) :
    ComputableInSpace (fun p : ThTuple β => p.1) (encThTuple encB) encB
      (fun p => (encThTuple encB p).length) :=
  ComputableInSpace.fst encB (encPair encNat encNat)

theorem th_layer {β : Type} (encB : β ↪ List Bool) :
    ComputableInSpace (fun p : ThTuple β => p.2.1) (encThTuple encB) encNat
      (fun p => (encThTuple encB p).length) :=
  budget_comp_linear (ComputableInSpace.fst encNat encNat)
    (ComputableInSpace.snd encB (encPair encNat encNat))

theorem th_dst {β : Type} (encB : β ↪ List Bool) :
    ComputableInSpace (fun p : ThTuple β => p.2.2) (encThTuple encB) encNat
      (fun p => (encThTuple encB p).length) :=
  budget_comp_linear (ComputableInSpace.snd encNat encNat)
    (ComputableInSpace.snd encB (encPair encNat encNat))

theorem lift_ww {β γ : Type} {encB : β ↪ List Bool} {encC : γ ↪ List Bool} {f : β → γ}
    (hf : ComputableInSpace f encB encC (fun x => (encB x).length)) :
    ComputableInSpace (fun p : WWTuple β => f p.1) (encWWTuple encB) encC
      (fun p => (encWWTuple encB p).length) :=
  budget_comp_linear hf (ww_fst encB)

theorem lift_th {β γ : Type} {encB : β ↪ List Bool} {encC : γ ↪ List Bool} {f : β → γ}
    (hf : ComputableInSpace f encB encC (fun x => (encB x).length)) :
    ComputableInSpace (fun p : ThTuple β => f p.1) (encThTuple encB) encC
      (fun p => (encThTuple encB p).length) :=
  budget_comp_linear hf (th_fst encB)

theorem length_encNat_le_budget {α : Type} {encA : α ↪ List Bool}
    (f : α → ℕ) (h : ∀ x, (encNat (f x)).length ≤ (encA x).length) :
    (fun x => (encNat (f x)).length) ≼ (fun x => (encA x).length) :=
  ⟨1, fun x => by dsimp only; have := h x; omega⟩

theorem nat_log2_le_of_le_pow_size (n : ℕ) : Nat.log2 n ≤ (encNat n).length := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  by_cases h0 : n = 0
  · simp [h0]
  · have hlt := Nat.lt_size_self n
    have h1 := (Nat.log2_lt h0).mpr hlt
    omega

/-- `Nat.log2 (a x)` is `ComputableInSpace` within any budget `Bs` covering `a`. -/
theorem budget_natLog2 {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {a : α → ℕ}
    (ha : ComputableInSpace a encIn encNat Bs) :
    ComputableInSpace (fun x => Nat.log2 (a x)) encIn encNat Bs := by
  let step : ℕ × ℕ → ℕ × ℕ := fun p => if 1 < p.1 then (p.1 / 2, p.2 + 1) else p
  have hstep : ComputableInSpace step (encPair encNat encNat) (encPair encNat encNat)
      (fun p => (encPair encNat encNat p).length) := by
    have hf := ComputableInSpace.fst encNat encNat
    have hs := ComputableInSpace.snd encNat encNat
    have hcond := budget_natLt (budget_const (encB := encNat) 1) hf
    have hbody := budget_prod (budget_natDiv hf (budget_const (encB := encNat) 2))
      (budget_natSucc hs)
    have hcur := budget_prod hf hs
    refine (budget_ite hcond hbody hcur).of_enc_eq fun p => congrArg (encPair encNat encNat) ?_
    dsimp only [step]
    by_cases h : 1 < p.1
    · simp [h]
    · simp [h]
  have hinv : ∀ (k m c : ℕ),
      (step^[k] (m, c)).1 ≤ m ∧ (step^[k] (m, c)).2 ≤ c + m ∧
      (m ≤ k → (step^[k] (m, c)).2 = c + Nat.log2 m) := by
    intro k
    induction k with
    | zero =>
      intro m c
      refine ⟨le_rfl, by simp, fun hm => ?_⟩
      have hm0 : m = 0 := by omega
      subst hm0; rfl
    | succ k ih =>
      intro m c
      rw [Function.iterate_succ_apply]
      by_cases hm : 1 < m
      · have hst : step (m, c) = (m / 2, c + 1) := by dsimp [step]; rw [ite_eq_left hm]
        rw [hst]
        obtain ⟨h1, h2, h3⟩ := ih (m / 2) (c + 1)
        refine ⟨h1.trans (Nat.div_le_self m 2), by omega, fun hmk => ?_⟩
        rw [h3 (by omega)]; conv_rhs => rw [Nat.log2_def, ite_eq_left (by omega : 2 ≤ m)]
        omega
      · have hst : step (m, c) = (m, c) := by dsimp [step]; rw [ite_eq_right hm]
        rw [hst]
        have hfix : ∀ j, step^[j] (m, c) = (m, c) := fun j => by
          induction j with
          | zero => rfl
          | succ j ihj => rw [Function.iterate_succ_apply', ihj, hst]
        rw [hfix k]
        refine ⟨le_rfl, by omega, fun _ => ?_⟩
        conv_rhs => rw [Nat.log2_def, ite_eq_right (by omega : ¬ 2 ≤ m)]
        omega
  have hB : (fun x => 2 * (encNat (a x)).length + 2 * (encNat (a x)).length + 4) ≼ Bs := by
    obtain ⟨c, hc⟩ := ha.length_le
    exact ⟨4 * c + 4, fun x => by have := hc x; dsimp only; nlinarith⟩
  have hiter : ComputableInSpace (fun x => step^[a x] (a x, 0)) encIn (encPair encNat encNat) Bs :=
    budget_iterate ha (budget_prod ha (budget_const (encB := encNat) 0)) hstep
      (fun x k _ => by
        obtain ⟨h1, h2, _⟩ := hinv k (a x) 0
        have hl1 : (encNat (step^[k] (a x, 0)).1).length ≤ (encNat (a x)).length :=
          length_encNat_mono h1
        have hl2 : (encNat (step^[k] (a x, 0)).2).length ≤ (encNat (a x)).length :=
          length_encNat_mono (by omega)
        simp only [length_encPair]; omega) hB
  refine (budget_comp_linear (ComputableInSpace.snd encNat encNat) hiter).of_enc_eq fun x => ?_
  obtain ⟨_, _, h3⟩ := hinv (a x) (a x) 0
  exact congrArg encNat (by simpa using (h3 le_rfl).symm)

end TupleEnc

/-! ### 2. Single-Layer Routing / Constant Block (`LayeredBlock.routeLayer`) -/

section RouteLayer

/-- Single-layer fan-in-`≤ 1` wire-routing and constant block: wire `dst` copies `src0` if
`srcFn dst = some src0`, or outputs constant `constFn dst` if `srcFn dst = none`. -/
@[expose] def LayeredBlock.routeLayer (W : ℕ) (srcFn : ℕ → Option ℕ) (constFn : ℕ → Bool) :
    LayeredBlock W :=
  LayeredBlock.oneLayer
    (fun dst src => match srcFn dst.val with | some s0 => if src.val = s0 then 1 else 0 | none => 0)
    (fun dst => match srcFn dst.val with | some _ => 1 | none => if constFn dst.val then 0 else 1)
    (fun _ => false) 1 fun dst => by
      cases h : srcFn dst.val with
      | none => simp
      | some s0 =>
        rw [Finset.sum_boole]
        exact Finset.card_le_one.mpr fun a ha b hb => Fin.ext (by simp at ha hb; omega)

theorem LayeredBlock.eval_routeLayer (W : ℕ) (srcFn : ℕ → Option ℕ) (constFn : ℕ → Bool)
    (x : Fin W → Bool) (r : Fin W) :
    (LayeredBlock.routeLayer W srcFn constFn).eval x r =
      match srcFn r.val with
      | some s0 => if h : s0 < W then x ⟨s0, h⟩ else false
      | none => constFn r.val := by
  unfold LayeredBlock.routeLayer
  rw [LayeredBlock.eval_oneLayer]
  cases h : srcFn r.val with
  | none => cases constFn r.val <;> simp
  | some s0 =>
    simp only [Bool.false_xor]
    by_cases hs : s0 < W
    · simp only [hs, ↓reduceDIte]
      have hsum : (∑ src : Fin W, (if src.val = s0 then 1 else 0) * (x src).toNat) =
          (x ⟨s0, hs⟩).toNat := by
        rw [Finset.sum_eq_single ⟨s0, hs⟩]
        · simp
        · intro src _ hne; simp [show src.val ≠ s0 from fun he => hne (Fin.ext he)]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum]
      cases x ⟨s0, hs⟩ <;> rfl
    · simp only [hs, ↓reduceDIte]
      have hsum : (∑ src : Fin W, (if src.val = s0 then 1 else 0) * (x src).toNat) = 0 :=
        Finset.sum_eq_zero fun src _ => by simp [show src.val ≠ s0 by omega]
      rw [hsum]; rfl

@[simp]
theorem LayeredBlock.routeLayer_depth (W : ℕ) (srcFn : ℕ → Option ℕ) (constFn : ℕ → Bool) :
    (LayeredBlock.routeLayer W srcFn constFn).depth = 1 := rfl

theorem LayeredBlock.routeLayer_fanInBound (W : ℕ) (srcFn : ℕ → Option ℕ) (constFn : ℕ → Bool) :
    (LayeredBlock.routeLayer W srcFn constFn).fanInBound = 1 := rfl

theorem LayeredBlock.routeLayer_eq (W : ℕ) (srcFn : ℕ → Option ℕ) (constFn : ℕ → Bool) :
    LayeredBlock.routeLayer W srcFn constFn =
      LayeredBlock.oneLayer
        (fun dst src =>
          match srcFn dst.val with | some s0 => if src.val = s0 then 1 else 0 | none => 0)
        (fun dst =>
          match srcFn dst.val with | some _ => 1 | none => if constFn dst.val then 0 else 1)
        (fun _ => false) 1 fun dst => by
          cases h : srcFn dst.val with
          | none => simp
          | some s0 =>
            rw [Finset.sum_boole]
            exact Finset.card_le_one.mpr fun a ha b hb => Fin.ext (by simp at ha hb; omega) := rfl

end RouteLayer

/-! ### 3. `UniformBlockSpec` and Composition Combinators -/

section UniformBlocks

/-- A logspace-uniform family of width-`W x` `LayeredBlock`s parameterized by `x : β`. -/
structure UniformBlockSpec {β : Type} (encB : β ↪ List Bool) (W : β → ℕ) where
  /-- Family of fixed-width layered threshold blocks indexed by `x : β`. -/
  block : ∀ x : β, LayeredBlock (W x)
  width_inSpace : ComputableInSpace W encB encNat (fun x => (encB x).length)
  depth_inSpace :
    ComputableInSpace (fun x => (block x).depth) encB encNat (fun x => (encB x).length)
  fanIn_inSpace :
    ComputableInSpace (fun x => (block x).fanInBound) encB encNat (fun x => (encB x).length)
  ww_inSpace :
    ComputableInSpace
      (fun p : WWTuple β =>
        if h : p.2.1 < (block p.1).depth ∧ p.2.2.1 < W p.1 ∧ p.2.2.2 < W p.1 then
          (block p.1).wireWeight ⟨p.2.1, h.1⟩ ⟨p.2.2.1, h.2.1⟩ ⟨p.2.2.2, h.2.2⟩
        else 0)
      (encWWTuple encB) encNat (fun p => (encWWTuple encB p).length)
  th_inSpace :
    ComputableInSpace
      (fun p : ThTuple β =>
        if h : p.2.1 < (block p.1).depth ∧ p.2.2 < W p.1 then
          (block p.1).thresh ⟨p.2.1, h.1⟩ ⟨p.2.2, h.2⟩
        else 0)
      (encThTuple encB) encNat (fun p => (encThTuple encB p).length)
  neg_inSpace :
    ComputableInSpace
      (fun p : ThTuple β =>
        if h : p.2.1 < (block p.1).depth ∧ p.2.2 < W p.1 then
          (block p.1).neg ⟨p.2.1, h.1⟩ ⟨p.2.2, h.2⟩
        else false)
      (encThTuple encB) encBool (fun p => (encThTuple encB p).length)

namespace UniformBlockSpec

/-- Pull back a `UniformBlockSpec` along a logspace-computable parameter map `f : α → β`. -/
@[expose] def comap {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {W : β → ℕ}
    (B : UniformBlockSpec encB W) (f : α → β)
    (hf : ComputableInSpace f encA encB (fun a => (encA a).length)) :
    UniformBlockSpec encA (fun a => W (f a)) where
  block a := B.block (f a)
  width_inSpace := budget_comp_linear B.width_inSpace hf
  depth_inSpace := budget_comp_linear B.depth_inSpace hf
  fanIn_inSpace := budget_comp_linear B.fanIn_inSpace hf
  ww_inSpace :=
    budget_comp_linear B.ww_inSpace
      (budget_prod (lift_ww hf) (budget_prod (ww_layer encA) (budget_prod (ww_dst encA)
        (ww_src encA))))
  th_inSpace :=
    budget_comp_linear B.th_inSpace
      (budget_prod (lift_th hf) (budget_prod (th_layer encA) (th_dst encA)))
  neg_inSpace :=
    budget_comp_linear B.neg_inSpace
      (budget_prod (lift_th hf) (budget_prod (th_layer encA) (th_dst encA)))

/-- Construct a single-layer `UniformBlockSpec` from logspace-computable `ww`, `th`, `ng`, `fb`. -/
@[expose] def oneLayer {β : Type} {encB : β ↪ List Bool} (W : β → ℕ)
    (ww : β → ℕ → ℕ → ℕ) (th : β → ℕ → ℕ) (ng : β → ℕ → Bool) (fb : β → ℕ)
    (hfb : ∀ x (dst : Fin (W x)), ∑ src : Fin (W x), ww x dst.val src.val ≤ fb x)
    (hW : ComputableInSpace W encB encNat (fun x => (encB x).length))
    (hfbS : ComputableInSpace fb encB encNat (fun x => (encB x).length))
    (hww : ComputableInSpace (fun p : β × ℕ × ℕ => ww p.1 p.2.1 p.2.2)
      (encPair encB (encPair encNat encNat)) encNat
      (fun p => (encPair encB (encPair encNat encNat) p).length))
    (hth : ComputableInSpace (fun p : β × ℕ => th p.1 p.2)
      (encPair encB encNat) encNat (fun p => (encPair encB encNat p).length))
    (hng : ComputableInSpace (fun p : β × ℕ => ng p.1 p.2)
      (encPair encB encNat) encBool (fun p => (encPair encB encNat p).length)) :
    UniformBlockSpec encB W where
  block x := LayeredBlock.oneLayer
    (fun dst src => ww x dst.val src.val) (fun dst => th x dst.val) (fun dst => ng x dst.val)
    (fb x) (hfb x)
  width_inSpace := hW
  depth_inSpace := budget_const (encB := encNat) 1
  fanIn_inSpace := hfbS
  ww_inSpace := by
    have hcond := budget_boolAnd (budget_natIsZero (ww_layer encB))
      (budget_boolAnd (budget_natLt (ww_dst encB) (lift_ww hW))
        (budget_natLt (ww_src encB) (lift_ww hW)))
    have hval := budget_comp_linear hww
      (budget_prod (ww_fst encB) (budget_prod (ww_dst encB) (ww_src encB)))
    refine (budget_ite hcond hval (budget_const (encB := encNat) 0)).of_enc_eq fun p =>
      congrArg encNat ?_
    dsimp only [LayeredBlock.oneLayer_depth, LayeredBlock.oneLayer_wireWeight]
    exact ite_eq_dite_of_iff
      (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega) (fun _ => rfl)
  th_inSpace := by
    have hcond := budget_boolAnd (budget_natIsZero (th_layer encB))
      (budget_natLt (th_dst encB) (lift_th hW))
    have hval := budget_comp_linear hth (budget_prod (th_fst encB) (th_dst encB))
    refine (budget_ite hcond hval (budget_const (encB := encNat) 0)).of_enc_eq fun p =>
      congrArg encNat ?_
    dsimp only [LayeredBlock.oneLayer_depth, LayeredBlock.oneLayer_thresh]
    exact ite_eq_dite_of_iff
      (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega) (fun _ => rfl)
  neg_inSpace := by
    have hcond := budget_boolAnd (budget_natIsZero (th_layer encB))
      (budget_natLt (th_dst encB) (lift_th hW))
    have hval := budget_comp_linear hng (budget_prod (th_fst encB) (th_dst encB))
    refine (budget_ite hcond hval (budget_const (encB := encBool) false)).of_enc_eq fun p =>
      congrArg encBool ?_
    dsimp only [LayeredBlock.oneLayer_depth, LayeredBlock.oneLayer_neg]
    exact ite_eq_dite_of_iff
      (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega) (fun _ => rfl)

/-- Logspace-uniform single-layer routing/constant block (`LayeredBlock.routeLayer`). -/
@[expose] def routeLayer {β : Type} {encB : β ↪ List Bool} (W : β → ℕ)
    (srcFn : β → ℕ → Option ℕ) (constFn : β → ℕ → Bool)
    (hW : ComputableInSpace W encB encNat (fun x => (encB x).length))
    (hsrc : ComputableInSpace (fun p : β × ℕ => srcFn p.1 p.2)
      (encPair encB encNat) (encOption encNat) (fun p => (encPair encB encNat p).length))
    (hconst : ComputableInSpace (fun p : β × ℕ => constFn p.1 p.2)
      (encPair encB encNat) encBool (fun p => (encPair encB encNat p).length)) :
    UniformBlockSpec encB W :=
  oneLayer W
    (fun x dst src => match srcFn x dst with | some s0 => if src = s0 then 1 else 0 | none => 0)
    (fun x dst => match srcFn x dst with | some _ => 1 | none => if constFn x dst then 0 else 1)
    (fun _ _ => false) (fun _ => 1)
    (fun x dst => by
      cases h : srcFn x dst.val with
      | none => simp
      | some s0 =>
        rw [Finset.sum_boole]
        exact Finset.card_le_one.mpr fun a ha b hb => Fin.ext (by simp at ha hb; omega))
    hW (budget_const (encB := encNat) 1)
    (by
      have h1 := ComputableInSpace.fst encB (encPair encNat encNat)
      have h23 := ComputableInSpace.snd encB (encPair encNat encNat)
      have hdst := budget_comp_linear (ComputableInSpace.fst encNat encNat) h23
      have hsrcV := budget_comp_linear (ComputableInSpace.snd encNat encNat) h23
      have hopt := budget_comp_linear hsrc (budget_prod h1 hdst)
      have his := budget_optionIsSome hopt
      have hget := budget_optionGetD 0 hopt
      refine (budget_ite his
        (budget_ite (budget_natEq hsrcV hget)
          (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
        (budget_const (encB := encNat) 0)).of_enc_eq fun p => congrArg encNat ?_
      cases h : srcFn p.1 p.2.1 with
      | none => simp
      | some s0 => simp [decide_eq_true_eq])
    (by
      have his := budget_optionIsSome hsrc
      refine (budget_ite his (budget_const (encB := encNat) 1)
        (budget_ite hconst (budget_const (encB := encNat) 0)
          (budget_const (encB := encNat) 1))).of_enc_eq fun p => congrArg encNat ?_
      cases h : srcFn p.1 p.2 with
      | none => cases constFn p.1 p.2 <;> simp
      | some _ => simp)
    (budget_const (encB := encBool) false)

/-- Sequential composition of two width-`W` `UniformBlockSpec`s. -/
@[expose] def seq {β : Type} {encB : β ↪ List Bool} {W : β → ℕ}
    (B₁ B₂ : UniformBlockSpec encB W) : UniformBlockSpec encB W where
  block x := (B₁.block x).seq (B₂.block x)
  width_inSpace := B₁.width_inSpace
  depth_inSpace := budget_natAdd B₁.depth_inSpace B₂.depth_inSpace
  fanIn_inSpace := budget_natMax B₁.fanIn_inSpace B₂.fanIn_inSpace
  ww_inSpace := by
    have hd1 := lift_ww B₁.depth_inSpace
    have hlt := budget_natLt (ww_layer encB) hd1
    have h2 := budget_comp_linear B₂.ww_inSpace
      (budget_prod (ww_fst encB)
        (budget_prod (budget_natSub (ww_layer encB) hd1)
          (budget_prod (ww_dst encB) (ww_src encB))))
    refine (budget_ite hlt B₁.ww_inSpace h2).of_enc_eq fun p => congrArg encNat ?_
    by_cases h1 : p.2.1 < (B₁.block p.1).depth
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true h1))]
      by_cases hw : p.2.2.1 < W p.1 ∧ p.2.2.2 < W p.1
      · have hA : p.2.1 < (B₁.block p.1).depth ∧ p.2.2.1 < W p.1 ∧ p.2.2.2 < W p.1 :=
          ⟨h1, hw.1, hw.2⟩
        have hB : p.2.1 < ((B₁.block p.1).seq (B₂.block p.1)).depth ∧
            p.2.2.1 < W p.1 ∧ p.2.2.2 < W p.1 :=
          ⟨by dsimp only [LayeredBlock.seq_depth]; omega, hw.1, hw.2⟩
        rw [dite_eq_left hA, dite_eq_left hB]
        dsimp only [LayeredBlock.seq_wireWeight]; rw [dite_eq_left h1]
      · have hA : ¬ (p.2.1 < (B₁.block p.1).depth ∧ p.2.2.1 < W p.1 ∧ p.2.2.2 < W p.1) :=
          fun hc => hw ⟨hc.2.1, hc.2.2⟩
        have hB : ¬ (p.2.1 < ((B₁.block p.1).seq (B₂.block p.1)).depth ∧
            p.2.2.1 < W p.1 ∧ p.2.2.2 < W p.1) := fun hc => hw ⟨hc.2.1, hc.2.2⟩
        rw [dite_eq_right hA, dite_eq_right hB]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [h1]))]
      by_cases hB : p.2.1 < ((B₁.block p.1).seq (B₂.block p.1)).depth ∧
          p.2.2.1 < W p.1 ∧ p.2.2.2 < W p.1
      · have hA : p.2.1 - (B₁.block p.1).depth < (B₂.block p.1).depth ∧
            p.2.2.1 < W p.1 ∧ p.2.2.2 < W p.1 :=
          ⟨by have := hB.1; dsimp only [LayeredBlock.seq_depth] at this; omega, hB.2.1, hB.2.2⟩
        rw [dite_eq_left hA, dite_eq_left hB]
        dsimp only [LayeredBlock.seq_wireWeight]; rw [dite_eq_right h1]
      · have hA : ¬ (p.2.1 - (B₁.block p.1).depth < (B₂.block p.1).depth ∧
            p.2.2.1 < W p.1 ∧ p.2.2.2 < W p.1) :=
          fun hc => hB ⟨by dsimp only [LayeredBlock.seq_depth]; omega, hc.2.1, hc.2.2⟩
        rw [dite_eq_right hA, dite_eq_right hB]
  th_inSpace := by
    have hd1 := lift_th B₁.depth_inSpace
    have hlt := budget_natLt (th_layer encB) hd1
    have h2 := budget_comp_linear B₂.th_inSpace
      (budget_prod (th_fst encB) (budget_prod (budget_natSub (th_layer encB) hd1) (th_dst encB)))
    refine (budget_ite hlt B₁.th_inSpace h2).of_enc_eq fun p => congrArg encNat ?_
    by_cases h1 : p.2.1 < (B₁.block p.1).depth
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true h1))]
      by_cases hw : p.2.2 < W p.1
      · have hA : p.2.1 < (B₁.block p.1).depth ∧ p.2.2 < W p.1 := ⟨h1, hw⟩
        have hB : p.2.1 < ((B₁.block p.1).seq (B₂.block p.1)).depth ∧ p.2.2 < W p.1 :=
          ⟨by dsimp only [LayeredBlock.seq_depth]; omega, hw⟩
        rw [dite_eq_left hA, dite_eq_left hB]
        dsimp only [LayeredBlock.seq_thresh]; rw [dite_eq_left h1]
      · have hA : ¬ (p.2.1 < (B₁.block p.1).depth ∧ p.2.2 < W p.1) := fun hc => hw hc.2
        have hB : ¬ (p.2.1 < ((B₁.block p.1).seq (B₂.block p.1)).depth ∧ p.2.2 < W p.1) :=
          fun hc => hw hc.2
        rw [dite_eq_right hA, dite_eq_right hB]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [h1]))]
      by_cases hB : p.2.1 < ((B₁.block p.1).seq (B₂.block p.1)).depth ∧ p.2.2 < W p.1
      · have hA : p.2.1 - (B₁.block p.1).depth < (B₂.block p.1).depth ∧ p.2.2 < W p.1 :=
          ⟨by have := hB.1; dsimp only [LayeredBlock.seq_depth] at this; omega, hB.2⟩
        rw [dite_eq_left hA, dite_eq_left hB]
        dsimp only [LayeredBlock.seq_thresh]; rw [dite_eq_right h1]
      · have hA : ¬ (p.2.1 - (B₁.block p.1).depth < (B₂.block p.1).depth ∧ p.2.2 < W p.1) :=
          fun hc => hB ⟨by dsimp only [LayeredBlock.seq_depth]; omega, hc.2⟩
        rw [dite_eq_right hA, dite_eq_right hB]
  neg_inSpace := by
    have hd1 := lift_th B₁.depth_inSpace
    have hlt := budget_natLt (th_layer encB) hd1
    have h2 := budget_comp_linear B₂.neg_inSpace
      (budget_prod (th_fst encB) (budget_prod (budget_natSub (th_layer encB) hd1) (th_dst encB)))
    refine (budget_ite hlt B₁.neg_inSpace h2).of_enc_eq fun p => congrArg encBool ?_
    by_cases h1 : p.2.1 < (B₁.block p.1).depth
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true h1))]
      by_cases hw : p.2.2 < W p.1
      · have hA : p.2.1 < (B₁.block p.1).depth ∧ p.2.2 < W p.1 := ⟨h1, hw⟩
        have hB : p.2.1 < ((B₁.block p.1).seq (B₂.block p.1)).depth ∧ p.2.2 < W p.1 :=
          ⟨by dsimp only [LayeredBlock.seq_depth]; omega, hw⟩
        rw [dite_eq_left hA, dite_eq_left hB]
        dsimp only [LayeredBlock.seq_neg]; rw [dite_eq_left h1]
      · have hA : ¬ (p.2.1 < (B₁.block p.1).depth ∧ p.2.2 < W p.1) := fun hc => hw hc.2
        have hB : ¬ (p.2.1 < ((B₁.block p.1).seq (B₂.block p.1)).depth ∧ p.2.2 < W p.1) :=
          fun hc => hw hc.2
        rw [dite_eq_right hA, dite_eq_right hB]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [h1]))]
      by_cases hB : p.2.1 < ((B₁.block p.1).seq (B₂.block p.1)).depth ∧ p.2.2 < W p.1
      · have hA : p.2.1 - (B₁.block p.1).depth < (B₂.block p.1).depth ∧ p.2.2 < W p.1 :=
          ⟨by have := hB.1; dsimp only [LayeredBlock.seq_depth] at this; omega, hB.2⟩
        rw [dite_eq_left hA, dite_eq_left hB]
        dsimp only [LayeredBlock.seq_neg]; rw [dite_eq_right h1]
      · have hA : ¬ (p.2.1 - (B₁.block p.1).depth < (B₂.block p.1).depth ∧ p.2.2 < W p.1) :=
          fun hc => hB ⟨by dsimp only [LayeredBlock.seq_depth]; omega, hc.2⟩
        rw [dite_eq_right hA, dite_eq_right hB]

/-- Pad a width-`W` `UniformBlockSpec` on the right to width `W' ≥ W`. -/
@[expose] def padRight {β : Type} {encB : β ↪ List Bool} {W : β → ℕ}
    (B : UniformBlockSpec encB W) (W' : β → ℕ) (hW : ∀ x, W x ≤ W' x)
    (hW' : ComputableInSpace W' encB encNat (fun x => (encB x).length)) :
    UniformBlockSpec encB W' where
  block x := (B.block x).padRight (hW x)
  width_inSpace := hW'
  depth_inSpace := B.depth_inSpace
  fanIn_inSpace := budget_natMax B.fanIn_inSpace (budget_const (encB := encNat) 1)
  ww_inSpace := by
    have hD := lift_ww B.depth_inSpace
    have hWb := lift_ww B.width_inSpace
    have hW'b := lift_ww hW'
    have hIn := budget_boolAnd (budget_natLt (ww_layer encB) hD)
      (budget_boolAnd (budget_natLt (ww_dst encB) hW'b) (budget_natLt (ww_src encB) hW'b))
    have hId := budget_ite (budget_natEq (ww_src encB) (ww_dst encB))
      (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0)
    have hBody := budget_ite (budget_natLt (ww_dst encB) hWb) B.ww_inSpace hId
    refine (budget_ite hIn hBody (budget_const (encB := encNat) 0)).of_enc_eq fun p =>
      congrArg encNat ?_
    symm; apply ite_eq_dite_of_iff
    · simp only [Bool.and_eq_true, decide_eq_true_eq]; rfl
    · intro htot
      dsimp only [LayeredBlock.padRight_depth, LayeredBlock.padRight_wireWeight] at htot ⊢
      by_cases hd : p.2.2.1 < W p.1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hd)), dite_eq_left hd]
        by_cases hs : p.2.2.2 < W p.1
        · rw [dite_eq_left ⟨htot.1, hd, hs⟩, dite_eq_left hs]
        · rw [dite_eq_right (fun hc => hs hc.2.2), dite_eq_right hs]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hd])), dite_eq_right hd]
        exact ite_eq_ite_of_iff (by simp [Fin.ext_iff]) (fun _ => rfl) (fun _ => rfl)
  th_inSpace := by
    have hD := lift_th B.depth_inSpace
    have hWb := lift_th B.width_inSpace
    have hW'b := lift_th hW'
    have hIn := budget_boolAnd (budget_natLt (th_layer encB) hD) (budget_natLt (th_dst encB) hW'b)
    have hBody := budget_ite (budget_natLt (th_dst encB) hWb) B.th_inSpace
      (budget_const (encB := encNat) 1)
    refine (budget_ite hIn hBody (budget_const (encB := encNat) 0)).of_enc_eq fun p =>
      congrArg encNat ?_
    symm; apply ite_eq_dite_of_iff
    · simp only [Bool.and_eq_true, decide_eq_true_eq]; rfl
    · intro htot
      dsimp only [LayeredBlock.padRight_depth, LayeredBlock.padRight_thresh] at htot ⊢
      by_cases hd : p.2.2 < W p.1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hd)),
          dite_eq_left ⟨htot.1, hd⟩, dite_eq_left hd]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hd])), dite_eq_right hd]
  neg_inSpace := by
    have hD := lift_th B.depth_inSpace
    have hWb := lift_th B.width_inSpace
    have hW'b := lift_th hW'
    have hIn := budget_boolAnd (budget_natLt (th_layer encB) hD) (budget_natLt (th_dst encB) hW'b)
    have hBody := budget_ite (budget_natLt (th_dst encB) hWb) B.neg_inSpace
      (budget_const (encB := encBool) false)
    refine (budget_ite hIn hBody (budget_const (encB := encBool) false)).of_enc_eq fun p =>
      congrArg encBool ?_
    symm; apply ite_eq_dite_of_iff
    · simp only [Bool.and_eq_true, decide_eq_true_eq]; rfl
    · intro htot
      dsimp only [LayeredBlock.padRight_depth, LayeredBlock.padRight_neg] at htot ⊢
      by_cases hd : p.2.2 < W p.1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hd)),
          dite_eq_left ⟨htot.1, hd⟩, dite_eq_left hd]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hd])), dite_eq_right hd]

/-- Shift a width-`W` `UniformBlockSpec` by offset `off : β → ℕ`. -/
@[expose] def shift {β : Type} {encB : β ↪ List Bool} {W : β → ℕ}
    (off : β → ℕ) (hoff : ComputableInSpace off encB encNat (fun x => (encB x).length))
    (B : UniformBlockSpec encB W) : UniformBlockSpec encB (fun x => off x + W x) where
  block x := (B.block x).shift (off x)
  width_inSpace := budget_natAdd hoff B.width_inSpace
  depth_inSpace := B.depth_inSpace
  fanIn_inSpace := budget_natMax B.fanIn_inSpace (budget_const (encB := encNat) 1)
  ww_inSpace := by
    have hD := lift_ww B.depth_inSpace
    have hO := lift_ww hoff
    have hWt := budget_natAdd hO (lift_ww B.width_inSpace)
    have hIn := budget_boolAnd (budget_natLt (ww_layer encB) hD)
      (budget_boolAnd (budget_natLt (ww_dst encB) hWt) (budget_natLt (ww_src encB) hWt))
    have hId := budget_ite (budget_natEq (ww_src encB) (ww_dst encB))
      (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0)
    have hSh := budget_comp_linear B.ww_inSpace
      (budget_prod (ww_fst encB)
        (budget_prod (ww_layer encB)
          (budget_prod (budget_natSub (ww_dst encB) hO) (budget_natSub (ww_src encB) hO))))
    have hBody := budget_ite (budget_natLt (ww_dst encB) hO) hId
      (budget_ite (budget_natLt (ww_src encB) hO) (budget_const (encB := encNat) 0) hSh)
    refine (budget_ite hIn hBody (budget_const (encB := encNat) 0)).of_enc_eq fun p =>
      congrArg encNat ?_
    symm; apply ite_eq_dite_of_iff
    · simp only [Bool.and_eq_true, decide_eq_true_eq]; rfl
    · intro htot
      dsimp only [LayeredBlock.shift_depth, LayeredBlock.shift_wireWeight] at htot ⊢
      by_cases hd : p.2.2.1 < off p.1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hd)), dite_eq_left hd]
        exact ite_eq_ite_of_iff (by simp [Fin.ext_iff]) (fun _ => rfl) (fun _ => rfl)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hd])), dite_eq_right hd]
        by_cases hs : p.2.2.2 < off p.1
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hs)), dite_eq_left hs]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hs])), dite_eq_right hs]
          have hin2 : p.2.1 < (B.block p.1).depth ∧ p.2.2.1 - off p.1 < W p.1 ∧
              p.2.2.2 - off p.1 < W p.1 := ⟨htot.1, by omega, by omega⟩
          rw [dite_eq_left hin2]
  th_inSpace := by
    have hD := lift_th B.depth_inSpace
    have hO := lift_th hoff
    have hWt := budget_natAdd hO (lift_th B.width_inSpace)
    have hIn := budget_boolAnd (budget_natLt (th_layer encB) hD) (budget_natLt (th_dst encB) hWt)
    have hSh := budget_comp_linear B.th_inSpace
      (budget_prod (th_fst encB)
        (budget_prod (th_layer encB) (budget_natSub (th_dst encB) hO)))
    have hBody := budget_ite (budget_natLt (th_dst encB) hO) (budget_const (encB := encNat) 1) hSh
    refine (budget_ite hIn hBody (budget_const (encB := encNat) 0)).of_enc_eq fun p =>
      congrArg encNat ?_
    symm; apply ite_eq_dite_of_iff
    · simp only [Bool.and_eq_true, decide_eq_true_eq]; rfl
    · intro htot
      dsimp only [LayeredBlock.shift_depth, LayeredBlock.shift_thresh] at htot ⊢
      by_cases hd : p.2.2 < off p.1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hd)), dite_eq_left hd]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hd])), dite_eq_right hd]
        rw [dite_eq_left ⟨htot.1, by omega⟩]
  neg_inSpace := by
    have hD := lift_th B.depth_inSpace
    have hO := lift_th hoff
    have hWt := budget_natAdd hO (lift_th B.width_inSpace)
    have hIn := budget_boolAnd (budget_natLt (th_layer encB) hD) (budget_natLt (th_dst encB) hWt)
    have hSh := budget_comp_linear B.neg_inSpace
      (budget_prod (th_fst encB)
        (budget_prod (th_layer encB) (budget_natSub (th_dst encB) hO)))
    have hBody := budget_ite (budget_natLt (th_dst encB) hO)
      (budget_const (encB := encBool) false) hSh
    refine (budget_ite hIn hBody (budget_const (encB := encBool) false)).of_enc_eq fun p =>
      congrArg encBool ?_
    symm; apply ite_eq_dite_of_iff
    · simp only [Bool.and_eq_true, decide_eq_true_eq]; rfl
    · intro htot
      dsimp only [LayeredBlock.shift_depth, LayeredBlock.shift_neg] at htot ⊢
      by_cases hd : p.2.2 < off p.1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hd)), dite_eq_left hd]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hd])), dite_eq_right hd]
        rw [dite_eq_left ⟨htot.1, by omega⟩]

/-- Parallel repetition of `K x` width-`W x` blocks of uniform depth `D x` and fan-in bound `fb x`.
-/
@[expose] def parRep {β : Type} {encB : β ↪ List Bool}
    (K W D fb : β → ℕ)
    (B : UniformBlockSpec (encPair encB encNat) (fun p => W p.1))
    (hD : ∀ x (q : Fin (K x)), (B.block (x, q.val)).depth = D x)
    (hfb : ∀ x (q : Fin (K x)), (B.block (x, q.val)).fanInBound ≤ fb x)
    (hK : ComputableInSpace K encB encNat (fun x => (encB x).length))
    (hW : ComputableInSpace W encB encNat (fun x => (encB x).length))
    (hDS : ComputableInSpace D encB encNat (fun x => (encB x).length))
    (hfbS : ComputableInSpace fb encB encNat (fun x => (encB x).length)) :
    UniformBlockSpec encB (fun x => K x * W x) where
  block x := LayeredBlock.parRep (fun q : Fin (K x) => B.block (x, q.val)) (hD x) (fb x) (hfb x)
  width_inSpace := budget_natMul hK hW
  depth_inSpace := hDS
  fanIn_inSpace := hfbS
  ww_inSpace := by
    have hDl := lift_ww hDS
    have hWl := lift_ww hW
    have hKl := lift_ww hK
    have hKW := budget_natMul hKl hWl
    have hqD := budget_natDiv (ww_dst encB) hWl
    have hqS := budget_natDiv (ww_src encB) hWl
    have hrD := budget_natMod (ww_dst encB) hWl
    have hrS := budget_natMod (ww_src encB) hWl
    have hIn := budget_boolAnd (budget_natLt (ww_layer encB) hDl)
      (budget_boolAnd (budget_natLt (ww_dst encB) hKW) (budget_natLt (ww_src encB) hKW))
    have hCond := budget_boolAnd hIn
      (budget_boolAnd (budget_natLt (budget_const (encB := encNat) 0) hWl) (budget_natEq hqD hqS))
    have hCall := budget_comp_linear B.ww_inSpace
      (budget_prod (budget_prod (ww_fst encB) hqD)
        (budget_prod (ww_layer encB) (budget_prod hrD hrS)))
    refine (budget_ite hCond hCall (budget_const (encB := encNat) 0)).of_enc_eq fun p =>
      congrArg encNat ?_
    let blks : Fin (K p.1) → LayeredBlock (W p.1) := fun q => B.block (p.1, q.val)
    by_cases htot : p.2.1 < (LayeredBlock.parRep blks (hD p.1) (fb p.1) (hfb p.1)).depth ∧
        p.2.2.1 < K p.1 * W p.1 ∧ p.2.2.2 < K p.1 * W p.1
    · rw [dite_eq_left htot]
      dsimp only [LayeredBlock.parRep_depth, LayeredBlock.parRep_wireWeight, blks] at htot ⊢
      have hWpos : 0 < W p.1 := by
        by_contra h0; have hW0 : W p.1 = 0 := by omega
        have := htot.2.1; rw [hW0, mul_zero] at this; omega
      rw [dite_eq_left hWpos]
      by_cases hq : p.2.2.1 / W p.1 = p.2.2.2 / W p.1
      · have hc : ((decide (p.2.1 < D p.1) &&
            (decide (p.2.2.1 < K p.1 * W p.1) && decide (p.2.2.2 < K p.1 * W p.1))) &&
            (decide (0 < W p.1) && decide (p.2.2.1 / W p.1 = p.2.2.2 / W p.1))) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨htot.1, htot.2.1, htot.2.2⟩, hWpos, hq⟩
        have hqLt : p.2.2.1 / W p.1 < K p.1 := LayeredBlock.div_lt_of_lt_mul_right htot.2.1
        have hDeq := hD p.1 ⟨p.2.2.1 / W p.1, hqLt⟩
        have hinB : p.2.1 < (B.block (p.1, p.2.2.1 / W p.1)).depth ∧
            p.2.2.1 % W p.1 < W p.1 ∧ p.2.2.2 % W p.1 < W p.1 :=
          ⟨hDeq.symm ▸ htot.1, Nat.mod_lt _ hWpos, Nat.mod_lt _ hWpos⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc), dite_eq_left hinB,
          ite_eq_left_of_eq_true _ _ (eq_true hq)]
      · have hc : ¬ ((decide (p.2.1 < D p.1) &&
            (decide (p.2.2.1 < K p.1 * W p.1) && decide (p.2.2.2 < K p.1 * W p.1))) &&
            (decide (0 < W p.1) && decide (p.2.2.1 / W p.1 = p.2.2.2 / W p.1))) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; tauto
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hq)]
    · have hc : ¬ ((decide (p.2.1 < D p.1) &&
          (decide (p.2.2.1 < K p.1 * W p.1) && decide (p.2.2.2 < K p.1 * W p.1))) &&
          (decide (0 < W p.1) && decide (p.2.2.1 / W p.1 = p.2.2.2 / W p.1))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        dsimp only [LayeredBlock.parRep_depth, blks] at htot
        tauto
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc), dite_eq_right htot]
  th_inSpace := by
    have hDl := lift_th hDS
    have hWl := lift_th hW
    have hKW := budget_natMul (lift_th hK) hWl
    have hqD := budget_natDiv (th_dst encB) hWl
    have hrD := budget_natMod (th_dst encB) hWl
    have hCond := budget_boolAnd (budget_natLt (th_layer encB) hDl)
      (budget_boolAnd (budget_natLt (th_dst encB) hKW)
        (budget_natLt (budget_const (encB := encNat) 0) hWl))
    have hCall := budget_comp_linear B.th_inSpace
      (budget_prod (budget_prod (th_fst encB) hqD) (budget_prod (th_layer encB) hrD))
    refine (budget_ite hCond hCall (budget_const (encB := encNat) 0)).of_enc_eq fun p =>
      congrArg encNat ?_
    symm; apply ite_eq_dite_of_iff
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        have hWpos : 0 < W p.1 := by
          by_contra h0; have hW0 : W p.1 = 0 := by omega
          rw [hW0, mul_zero] at h2; omega
        exact ⟨h1, h2, hWpos⟩
    · intro htot
      dsimp only [LayeredBlock.parRep_depth, LayeredBlock.parRep_thresh] at htot ⊢
      have hWpos : 0 < W p.1 := by
        by_contra h0; have hW0 : W p.1 = 0 := by omega
        have := htot.2; rw [hW0, mul_zero] at this; omega
      have hqLt : p.2.2 / W p.1 < K p.1 := LayeredBlock.div_lt_of_lt_mul_right htot.2
      have hDeq := hD p.1 ⟨p.2.2 / W p.1, hqLt⟩
      have hinB : p.2.1 < (B.block (p.1, p.2.2 / W p.1)).depth ∧ p.2.2 % W p.1 < W p.1 :=
        ⟨hDeq.symm ▸ htot.1, Nat.mod_lt _ hWpos⟩
      rw [dite_eq_left hinB, dite_eq_left hWpos]
  neg_inSpace := by
    have hDl := lift_th hDS
    have hWl := lift_th hW
    have hKW := budget_natMul (lift_th hK) hWl
    have hqD := budget_natDiv (th_dst encB) hWl
    have hrD := budget_natMod (th_dst encB) hWl
    have hCond := budget_boolAnd (budget_natLt (th_layer encB) hDl)
      (budget_boolAnd (budget_natLt (th_dst encB) hKW)
        (budget_natLt (budget_const (encB := encNat) 0) hWl))
    have hCall := budget_comp_linear B.neg_inSpace
      (budget_prod (budget_prod (th_fst encB) hqD) (budget_prod (th_layer encB) hrD))
    refine (budget_ite hCond hCall (budget_const (encB := encBool) false)).of_enc_eq fun p =>
      congrArg encBool ?_
    symm; apply ite_eq_dite_of_iff
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        have hWpos : 0 < W p.1 := by
          by_contra h0; have hW0 : W p.1 = 0 := by omega
          rw [hW0, mul_zero] at h2; omega
        exact ⟨h1, h2, hWpos⟩
    · intro htot
      dsimp only [LayeredBlock.parRep_depth, LayeredBlock.parRep_neg] at htot ⊢
      have hWpos : 0 < W p.1 := by
        by_contra h0; have hW0 : W p.1 = 0 := by omega
        have := htot.2; rw [hW0, mul_zero] at this; omega
      have hqLt : p.2.2 / W p.1 < K p.1 := LayeredBlock.div_lt_of_lt_mul_right htot.2
      have hDeq := hD p.1 ⟨p.2.2 / W p.1, hqLt⟩
      have hinB : p.2.1 < (B.block (p.1, p.2.2 / W p.1)).depth ∧ p.2.2 % W p.1 < W p.1 :=
        ⟨hDeq.symm ▸ htot.1, Nat.mod_lt _ hWpos⟩
      rw [dite_eq_left hinB, dite_eq_left hWpos]

/-- Logspace-uniform wrapper for `immZModBlock (p x) (s x) (L x)`. -/
@[expose] def immZMod {β : Type} {encB : β ↪ List Bool} (p s L : β → ℕ)
    (hp : ComputableInSpace p encB encNat (fun x => (encB x).length))
    (hs : ComputableInSpace s encB encNat (fun x => (encB x).length))
    (hL : ComputableInSpace L encB encNat (fun x => (encB x).length))
    (hLB : L ≼ fun x => (encB x).length) :
    UniformBlockSpec encB (fun x => immWidth (p x) (s x) (L x)) where
  block x := immZModBlock (p x) (s x) (L x)
  width_inSpace :=
    budget_natSucc
      (budget_natMul
        (budget_natMul
          (budget_natMul (budget_const (encB := encNat) 2) (budget_twoPow hL hLB))
          (budget_natPow (budget_natSucc hs) 3))
        (budget_natPow (budget_natSucc hp) 2))
  depth_inSpace := budget_natMul hL (budget_const (encB := encNat) 4)
  fanIn_inSpace :=
    budget_natAdd
      (budget_natAdd (budget_natMul hs (budget_natPow hp 3)) (budget_natMul hs hp))
      (budget_const (encB := encNat) 3)
  ww_inSpace := by
    have hLB' : (fun t : WWTuple β => L t.1) ≼ (fun t => (encWWTuple encB t).length) := by
      obtain ⟨c, hc⟩ := hLB
      exact ⟨c, fun t => (hc t.1).trans (by
        simp only [encWWTuple, length_encPair]; nlinarith)⟩
    have hW := lift_ww
      (budget_natSucc (budget_natMul (budget_natMul
        (budget_natMul (budget_const (encB := encNat) 2) (budget_twoPow hL hLB))
        (budget_natPow (budget_natSucc hs) 3)) (budget_natPow (budget_natSucc hp) 2)))
    have hD := budget_natMul (lift_ww hL) (budget_const (encB := encNat) 4)
    have hIn := budget_boolAnd (budget_natLt (ww_layer encB) hD)
      (budget_boolAnd (budget_natLt (ww_dst encB) hW) (budget_natLt (ww_src encB) hW))
    have hVal := budget_immStepWW (lift_ww hp) (lift_ww hs) (lift_ww hL) hLB'
      (budget_natMod (ww_layer encB) (budget_const (encB := encNat) 4))
      (ww_dst encB) (ww_src encB)
    refine (budget_ite hIn hVal (budget_const (encB := encNat) 0)).of_enc_eq fun t =>
      congrArg encNat ?_
    symm
    refine ite_eq_dite_of_iff ?_ (fun _ => by rw [immZModBlock_wireWeight])
    simp only [Bool.and_eq_true, decide_eq_true_eq, immZModBlock_depth_eq, immWidth_eq]
  th_inSpace := by
    have hLB' : (fun t : ThTuple β => L t.1) ≼ (fun t => (encThTuple encB t).length) := by
      obtain ⟨c, hc⟩ := hLB
      exact ⟨c, fun t => (hc t.1).trans (by
        simp only [encThTuple, length_encPair]; nlinarith)⟩
    have hW := lift_th
      (budget_natSucc (budget_natMul (budget_natMul
        (budget_natMul (budget_const (encB := encNat) 2) (budget_twoPow hL hLB))
        (budget_natPow (budget_natSucc hs) 3)) (budget_natPow (budget_natSucc hp) 2)))
    have hD := budget_natMul (lift_th hL) (budget_const (encB := encNat) 4)
    have hIn := budget_boolAnd (budget_natLt (th_layer encB) hD) (budget_natLt (th_dst encB) hW)
    have hVal := budget_immStepTh (lift_th hp) (lift_th hs) (lift_th hL) hLB'
      (budget_natMod (th_layer encB) (budget_const (encB := encNat) 4)) (th_dst encB)
    refine (budget_ite hIn hVal (budget_const (encB := encNat) 0)).of_enc_eq fun t =>
      congrArg encNat ?_
    symm
    refine ite_eq_dite_of_iff ?_ (fun _ => by rw [immZModBlock_thresh])
    simp only [Bool.and_eq_true, decide_eq_true_eq, immZModBlock_depth_eq, immWidth_eq]
  neg_inSpace := by
    have hW := lift_th
      (budget_natSucc (budget_natMul (budget_natMul
        (budget_natMul (budget_const (encB := encNat) 2) (budget_twoPow hL hLB))
        (budget_natPow (budget_natSucc hs) 3)) (budget_natPow (budget_natSucc hp) 2)))
    have hD := budget_natMul (lift_th hL) (budget_const (encB := encNat) 4)
    have hIn := budget_boolAnd (budget_natLt (th_layer encB) hD) (budget_natLt (th_dst encB) hW)
    have hVal := budget_immStepNeg (lift_th hp) (lift_th hs) (lift_th hL)
      (budget_natMod (th_layer encB) (budget_const (encB := encNat) 4)) (th_dst encB)
    refine (budget_ite hIn hVal (budget_const (encB := encBool) false)).of_enc_eq fun t =>
      congrArg encBool ?_
    symm
    refine ite_eq_dite_of_iff ?_ (fun _ => by rw [immZModBlock_neg])
    simp only [Bool.and_eq_true, decide_eq_true_eq, immZModBlock_depth_eq, immWidth_eq]

/-- Logspace-uniform wrapper for `boolImmBlock (s x) (L x)`. -/
@[expose] def boolImm {β : Type} {encB : β ↪ List Bool} (s L : β → ℕ)
    (hs : ComputableInSpace s encB encNat (fun x => (encB x).length))
    (hL : ComputableInSpace L encB encNat (fun x => (encB x).length))
    (hLB : L ≼ fun x => (encB x).length) :
    UniformBlockSpec encB (fun x => boolImmWidth (s x) (L x)) where
  block x := boolImmBlock (s x) (L x)
  width_inSpace :=
    budget_natSucc (budget_natMul (budget_twoPow hL hLB) (budget_natPow (budget_natSucc hs) 3))
  depth_inSpace := budget_natMul hL (budget_const (encB := encNat) 2)
  fanIn_inSpace := budget_natAdd hs (budget_const (encB := encNat) 2)
  ww_inSpace := by
    have hLB' : (fun t : WWTuple β => L t.1) ≼ (fun t => (encWWTuple encB t).length) := by
      obtain ⟨c, hc⟩ := hLB
      exact ⟨c, fun t => (hc t.1).trans (by
        simp only [encWWTuple, length_encPair]; nlinarith)⟩
    have hW := lift_ww
      (budget_natSucc (budget_natMul (budget_twoPow hL hLB) (budget_natPow (budget_natSucc hs) 3)))
    have hD := budget_natMul (lift_ww hL) (budget_const (encB := encNat) 2)
    have hIn := budget_boolAnd (budget_natLt (ww_layer encB) hD)
      (budget_boolAnd (budget_natLt (ww_dst encB) hW) (budget_natLt (ww_src encB) hW))
    have hVal := budget_boolStepWW (lift_ww hs) (lift_ww hL) hLB'
      (budget_natMod (ww_layer encB) (budget_const (encB := encNat) 2))
      (ww_dst encB) (ww_src encB)
    refine (budget_ite hIn hVal (budget_const (encB := encNat) 0)).of_enc_eq fun t =>
      congrArg encNat ?_
    symm
    refine ite_eq_dite_of_iff ?_ (fun _ => by rw [boolImmBlock_wireWeight])
    simp only [Bool.and_eq_true, decide_eq_true_eq, boolImmBlock_depth_eq, boolImmWidth_eq]
  th_inSpace := by
    have hLB' : (fun t : ThTuple β => L t.1) ≼ (fun t => (encThTuple encB t).length) := by
      obtain ⟨c, hc⟩ := hLB
      exact ⟨c, fun t => (hc t.1).trans (by
        simp only [encThTuple, length_encPair]; nlinarith)⟩
    have hW := lift_th
      (budget_natSucc (budget_natMul (budget_twoPow hL hLB) (budget_natPow (budget_natSucc hs) 3)))
    have hD := budget_natMul (lift_th hL) (budget_const (encB := encNat) 2)
    have hIn := budget_boolAnd (budget_natLt (th_layer encB) hD) (budget_natLt (th_dst encB) hW)
    have hVal := budget_boolStepTh (lift_th hs) (lift_th hL) hLB'
      (budget_natMod (th_layer encB) (budget_const (encB := encNat) 2)) (th_dst encB)
    refine (budget_ite hIn hVal (budget_const (encB := encNat) 0)).of_enc_eq fun t =>
      congrArg encNat ?_
    symm
    refine ite_eq_dite_of_iff ?_ (fun _ => by rw [boolImmBlock_thresh])
    simp only [Bool.and_eq_true, decide_eq_true_eq, boolImmBlock_depth_eq, boolImmWidth_eq]
  neg_inSpace := budget_const (encB := encBool) false |>.of_enc_eq fun t => congrArg encBool <| by
    by_cases h : t.2.1 < (boolImmBlock (s t.1) (L t.1)).depth ∧ t.2.2 < boolImmWidth (s t.1) (L t.1)
    · rw [dite_eq_left h, boolImmBlock_neg]
    · rw [dite_eq_right h]

/-- Package a `UniformBlockSpec encNat W` with logspace output gate and polynomial/log bounds into
a `UniformTC1Family`. -/
@[expose] def toUniformTC1Family {W : ℕ → ℕ} (B : UniformBlockSpec encNat W)
    (out : ∀ n : ℕ, Fin (W n))
    (hout : ComputableInSpace (fun n => (out n).val) encNat encNat (fun n => (encNat n).length))
    (cD : ℕ) (pW pF : Polynomial ℕ)
    (hD : ∀ n, (B.block n).depth ≤ cD * (Nat.log2 n + 1))
    (hW : ∀ n, W n ≤ pW.eval n)
    (hF : ∀ n, (B.block n).fanInBound ≤ pF.eval n) : UniformTC1Family where
  circ n := (B.block n).toCircuit n (out n)
  cD := cD
  pW := pW
  pF := pF
  depth_le := hD
  width_le := hW
  fanIn_le := hF
  depth_inSpace := B.depth_inSpace
  width_inSpace := B.width_inSpace
  fanIn_inSpace := B.fanIn_inSpace
  outGate_inSpace := hout
  wireWeight_inSpace := B.ww_inSpace
  thresh_inSpace := B.th_inSpace
  neg_inSpace := B.neg_inSpace

theorem comap_block {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {W : β → ℕ}
    (B : UniformBlockSpec encB W) (f : α → β)
    (hf : ComputableInSpace f encA encB (fun a => (encA a).length)) (a : α) :
    (B.comap f hf).block a = B.block (f a) := rfl

theorem oneLayer_block {β : Type} {encB : β ↪ List Bool} (W : β → ℕ)
    (ww : β → ℕ → ℕ → ℕ) (th : β → ℕ → ℕ) (ng : β → ℕ → Bool) (fb : β → ℕ)
    (hfb : ∀ x (dst : Fin (W x)), ∑ src : Fin (W x), ww x dst.val src.val ≤ fb x)
    (hW : ComputableInSpace W encB encNat (fun x => (encB x).length))
    (hfbS : ComputableInSpace fb encB encNat (fun x => (encB x).length))
    (hww : ComputableInSpace (fun p : β × ℕ × ℕ => ww p.1 p.2.1 p.2.2)
      (encPair encB (encPair encNat encNat)) encNat
      (fun p => (encPair encB (encPair encNat encNat) p).length))
    (hth : ComputableInSpace (fun p : β × ℕ => th p.1 p.2)
      (encPair encB encNat) encNat (fun p => (encPair encB encNat p).length))
    (hng : ComputableInSpace (fun p : β × ℕ => ng p.1 p.2)
      (encPair encB encNat) encBool (fun p => (encPair encB encNat p).length)) (x : β) :
    (oneLayer W ww th ng fb hfb hW hfbS hww hth hng).block x =
      LayeredBlock.oneLayer (fun dst src => ww x dst.val src.val) (fun dst => th x dst.val)
        (fun dst => ng x dst.val) (fb x) (hfb x) := rfl

theorem routeLayer_block {β : Type} {encB : β ↪ List Bool} (W : β → ℕ)
    (srcFn : β → ℕ → Option ℕ) (constFn : β → ℕ → Bool)
    (hW : ComputableInSpace W encB encNat (fun x => (encB x).length))
    (hsrc : ComputableInSpace (fun p : β × ℕ => srcFn p.1 p.2)
      (encPair encB encNat) (encOption encNat) (fun p => (encPair encB encNat p).length))
    (hconst : ComputableInSpace (fun p : β × ℕ => constFn p.1 p.2)
      (encPair encB encNat) encBool (fun p => (encPair encB encNat p).length)) (x : β) :
    (routeLayer W srcFn constFn hW hsrc hconst).block x =
      LayeredBlock.routeLayer (W x) (srcFn x) (constFn x) := rfl

theorem seq_block {β : Type} {encB : β ↪ List Bool} {W : β → ℕ}
    (B₁ B₂ : UniformBlockSpec encB W) (x : β) :
    (B₁.seq B₂).block x = (B₁.block x).seq (B₂.block x) := rfl

theorem padRight_block {β : Type} {encB : β ↪ List Bool} {W : β → ℕ}
    (B : UniformBlockSpec encB W) (W' : β → ℕ) (hW : ∀ x, W x ≤ W' x)
    (hW' : ComputableInSpace W' encB encNat (fun x => (encB x).length)) (x : β) :
    (B.padRight W' hW hW').block x = (B.block x).padRight (hW x) := rfl

theorem shift_block {β : Type} {encB : β ↪ List Bool} {W : β → ℕ}
    (off : β → ℕ) (hoff : ComputableInSpace off encB encNat (fun x => (encB x).length))
    (B : UniformBlockSpec encB W) (x : β) :
    (B.shift off hoff).block x = (B.block x).shift (off x) := rfl

theorem parRep_block {β : Type} {encB : β ↪ List Bool}
    (K W D fb : β → ℕ)
    (B : UniformBlockSpec (encPair encB encNat) (fun p => W p.1))
    (hD : ∀ x (q : Fin (K x)), (B.block (x, q.val)).depth = D x)
    (hfb : ∀ x (q : Fin (K x)), (B.block (x, q.val)).fanInBound ≤ fb x)
    (hK : ComputableInSpace K encB encNat (fun x => (encB x).length))
    (hW : ComputableInSpace W encB encNat (fun x => (encB x).length))
    (hDS : ComputableInSpace D encB encNat (fun x => (encB x).length))
    (hfbS : ComputableInSpace fb encB encNat (fun x => (encB x).length)) (x : β) :
    (parRep K W D fb B hD hfb hK hW hDS hfbS).block x =
      LayeredBlock.parRep (fun q : Fin (K x) => B.block (x, q.val)) (hD x) (fb x) (hfb x) := rfl

theorem immZMod_block {β : Type} {encB : β ↪ List Bool} (p s L : β → ℕ)
    (hp : ComputableInSpace p encB encNat (fun x => (encB x).length))
    (hs : ComputableInSpace s encB encNat (fun x => (encB x).length))
    (hL : ComputableInSpace L encB encNat (fun x => (encB x).length))
    (hLB : L ≼ fun x => (encB x).length) (x : β) :
    (immZMod p s L hp hs hL hLB).block x = immZModBlock (p x) (s x) (L x) := rfl

theorem boolImm_block {β : Type} {encB : β ↪ List Bool} (s L : β → ℕ)
    (hs : ComputableInSpace s encB encNat (fun x => (encB x).length))
    (hL : ComputableInSpace L encB encNat (fun x => (encB x).length))
    (hLB : L ≼ fun x => (encB x).length) (x : β) :
    (boolImm s L hs hL hLB).block x = boolImmBlock (s x) (L x) := rfl

end UniformBlockSpec

end UniformBlocks

end Papers.arxiv_2512_09374
