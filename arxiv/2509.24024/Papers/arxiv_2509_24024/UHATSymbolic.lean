module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony W. Lin, Pablo Barcelo, "The Role of
   Logic and Automata in Understanding Transformers", arXiv:2509.24024,
   https://arxiv.org/abs/2509.24024. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24024.Defs
public import Papers.arxiv_2509_24024.UHATCircuits

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symbolic Polynomial Representation of UHATs

This module develops the discrete skeleton and bidegree-`(D, 2)` symbolic polynomial
branch-and-test representation used in `Papers.arxiv_2509_24024.UHATSeparation` to prove the
strict containment `UHAT_PE ⊊ AC0` of **Theorem 1** (`arXiv:2509.24024`, `main.tex:472`).

## Main definitions

* `PLSkel`, `LayerSkel`, `StackSkel`, `TransSkel`: discrete skeletons of piecewise linear maps,
  attention layers, layer stacks, and transformers.
* `VecPoly`, `ScorePoly`: combinatorial bidegree-`(D, 1)` and `(D, 2)` polynomials in real
  transformer weights and position embeddings.
* `SameSigns`: sign-agreement predicate on a list of test `ScorePoly`s.

## Main results

* `countable_transSkel`: the type of discrete UHAT skeletons is countable.
* `sym_stack_bound`: for every fixed `StackSkel`, polynomial-in-`n` lists of candidate vectors
  and degree-`(O(1), 2)` sign-test polynomials determine the exact UHAT evaluation.
-/

public section

namespace Papers.arxiv_2509_24024

open Cslib PiecewiseLinear

/-! ### Discrete skeletons of piecewise linear maps, stacks, and transformers -/

/-- Discrete skeleton of a `PiecewiseLinear r s` expression (forgetting real weights). -/
inductive PLSkel : ℕ → ℕ → Type
  | id (r : ℕ) : PLSkel r r
  | affine {r a : ℕ} (f : PLSkel r a) (b : ℕ) : PLSkel r b
  | relu {r a : ℕ} (f : PLSkel r a) (i : Fin a) : PLSkel r a
  deriving DecidableEq

/-- Extract the discrete skeleton of a `PiecewiseLinear` map. -/
noncomputable abbrev PiecewiseLinear.skel {r s : ℕ} (f : PiecewiseLinear r s) :
    PLSkel r s :=
  PiecewiseLinear.rec (motive := fun s _ => PLSkel r s) (PLSkel.id r)
    (fun {_ b} _ _ _ sk => .affine sk b) (fun _ i sk => .relu sk i) f

/-- Total number of scalar weight parameters in a `PLSkel`. -/
noncomputable abbrev PLSkel.weightCount {r s : ℕ} (sk : PLSkel r s) : ℕ :=
  PLSkel.rec (motive := fun _ _ => ℕ) 0
    (fun {a} _ b w => w + (b * a + b)) (fun _ _ w => w) sk

/-- Flatten all real weight parameters of a `PiecewiseLinear` map into a vector. -/
@[expose] noncomputable def PiecewiseLinear.extractWeights :
    {r s : ℕ} → (f : PiecewiseLinear r s) → Fin f.skel.weightCount → ℝ
  | _, _, .id _ => Fin.elim0
  | _, _, .affine f A c =>
    appendVec f.extractWeights
      (appendVec (fun p => A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) c)
  | _, _, .relu f _ => f.extractWeights

/-- Discrete skeleton of a bilinear `AttentionLayer r s` plus its masking mode. -/
structure LayerSkel (r s : ℕ) where
  /-- Masking mode of the layer. -/
  mode : MaskMode
  /-- Skeleton of the query transform `A`. -/
  A : PLSkel r r
  /-- Skeleton of the key transform `B`. -/
  B : PLSkel r r
  /-- Skeleton of the combine transform `C`. -/
  C : PLSkel (r + r) s
  deriving DecidableEq

/-- Total number of scalar weights in a `LayerSkel`. -/
noncomputable abbrev LayerSkel.weightCount {r s : ℕ} (L : LayerSkel r s) : ℕ :=
  L.A.weightCount + (L.B.weightCount + L.C.weightCount)

/-- Discrete skeleton of a `LayerStack d s`. -/
inductive StackSkel : ℕ → ℕ → Type
  | nil (d : ℕ) : StackSkel d d
  | snoc {d r s : ℕ} (prev : StackSkel d r) (L : LayerSkel r s) : StackSkel d s
  deriving DecidableEq

/-- Extract the discrete skeleton of a `LayerStack`. -/
noncomputable abbrev LayerStack.skel {d s : ℕ} (st : LayerStack d s) : StackSkel d s :=
  LayerStack.rec (motive := fun s _ => StackSkel d s) (StackSkel.nil d)
    (fun _ L mode sk => .snoc sk ⟨mode, L.A.skel, L.B.skel, L.C.skel⟩) st

/-- Total number of scalar weights in a `StackSkel`. -/
noncomputable abbrev StackSkel.weightCount {d s : ℕ} (sk : StackSkel d s) : ℕ :=
  StackSkel.rec (motive := fun _ _ => ℕ) 0 (fun _ L w => w + L.weightCount) sk

/-- Flatten all real weight parameters of a `LayerStack` into a vector. -/
@[expose] noncomputable def LayerStack.extractWeights :
    {d s : ℕ} → (st : LayerStack d s) → Fin st.skel.weightCount → ℝ
  | _, _, .nil _ => Fin.elim0
  | _, _, .snoc prev L _ =>
    appendVec prev.extractWeights
      (appendVec L.A.extractWeights (appendVec L.B.extractWeights L.C.extractWeights))

/-- Full discrete skeleton of a `Transformer Bool d s`. -/
structure TransSkel where
  /-- Input embedding dimension. -/
  d : ℕ
  /-- Output dimension. -/
  s : ℕ
  /-- Discrete skeleton of the layer stack. -/
  stack : StackSkel d s

/-- Extract the discrete skeleton of a `Transformer Bool d s`. -/
@[expose] noncomputable def Transformer.skel {d s : ℕ} (T : Transformer Bool d s) : TransSkel :=
  ⟨d, s, T.layers.skel⟩

/-- Total number of length-independent real weight parameters of a `TransSkel`. -/
noncomputable abbrev TransSkel.weightCount (σ : TransSkel) : ℕ :=
  (σ.d + (σ.d + σ.d)) + (σ.stack.weightCount + σ.s)

/-- Flatten all length-independent real parameters of a `Transformer Bool d s`. -/
@[expose] noncomputable def Transformer.extractWeights {d s : ℕ} (T : Transformer Bool d s) :
    Fin T.skel.weightCount → ℝ :=
  appendVec
    (appendVec (T.tokenEm (some true)) (appendVec (T.tokenEm (some false)) (T.tokenEm none)))
    (appendVec T.layers.extractWeights T.acceptVec)

/-- Extract the `(n + 1) * d` position-embedding entries at input length `n`. -/
@[expose] def Transformer.extractPE {d s : ℕ} (T : Transformer Bool d s) (n : ℕ) :
    Fin ((n + 1) * d) → ℝ :=
  fun p =>
    let q := finProdFinEquiv.symm p
    T.pe q.1.val (n + 1) q.2

private def PLSkel.encode : {r s : ℕ} → PLSkel r s → ℕ
  | _, _, .id r => Nat.pair 0 r
  | _, _, @PLSkel.affine _ a f b => Nat.pair 1 (Nat.pair a (Nat.pair b f.encode))
  | _, _, .relu f i => Nat.pair 2 (Nat.pair i.val f.encode)

private theorem PLSkel.encode_injective :
    ∀ {r₁ s₁ : ℕ} (f₁ : PLSkel r₁ s₁) {r₂ s₂ : ℕ} (f₂ : PLSkel r₂ s₂),
      f₁.encode = f₂.encode → (⟨r₁, s₁, f₁⟩ : Σ r s, PLSkel r s) = ⟨r₂, s₂, f₂⟩ := by
  intro r₁ s₁ f₁
  induction f₁ with
  | id =>
    intro r₂ s₂ f₂
    cases f₂ with
    | id =>
      intro h
      have hr : r₁ = r₂ := by
        have := congrArg (fun k => (Nat.unpair k).2) h
        simpa [PLSkel.encode] using this
      subst hr; rfl
    | affine _ _ =>
      intro h; have := congrArg (fun k => (Nat.unpair k).1) h; simp [PLSkel.encode] at this
    | relu _ _ =>
      intro h; have := congrArg (fun k => (Nat.unpair k).1) h; simp [PLSkel.encode] at this
  | affine f₁ b₁ ih =>
    intro r₂ s₂ f₂
    cases f₂ with
    | id =>
      intro h; have := congrArg (fun k => (Nat.unpair k).1) h; simp [PLSkel.encode] at this
    | affine f₂ b₂ =>
      intro h
      have h2 := congrArg (fun k => (Nat.unpair k).2) h
      simp only [PLSkel.encode, Nat.unpair_pair] at h2
      have ha := congrArg (fun k => (Nat.unpair k).1) h2
      have h3 := congrArg (fun k => (Nat.unpair k).2) h2
      simp only [Nat.unpair_pair] at ha h3
      have hb := congrArg (fun k => (Nat.unpair k).1) h3
      have hf := congrArg (fun k => (Nat.unpair k).2) h3
      simp only [Nat.unpair_pair] at hb hf
      have heq := ih f₂ hf
      subst ha; subst hb
      have hr := congrArg Sigma.fst heq
      subst hr
      cases heq
      rfl
    | relu _ _ =>
      intro h; have := congrArg (fun k => (Nat.unpair k).1) h; simp [PLSkel.encode] at this
  | relu f₁ i₁ ih =>
    intro r₂ s₂ f₂
    cases f₂ with
    | id =>
      intro h; have := congrArg (fun k => (Nat.unpair k).1) h; simp [PLSkel.encode] at this
    | affine _ _ =>
      intro h; have := congrArg (fun k => (Nat.unpair k).1) h; simp [PLSkel.encode] at this
    | relu f₂ i₂ =>
      intro h
      have h2 := congrArg (fun k => (Nat.unpair k).2) h
      simp only [PLSkel.encode, Nat.unpair_pair] at h2
      have hi := congrArg (fun k => (Nat.unpair k).1) h2
      have hf := congrArg (fun k => (Nat.unpair k).2) h2
      simp only [Nat.unpair_pair] at hi hf
      have heq := ih f₂ hf
      have hr := congrArg Sigma.fst heq
      subst hr
      have ha := congrArg (fun x => x.2.1) heq
      subst ha
      cases heq
      have hi' : i₁ = i₂ := Fin.ext hi
      subst hi'
      rfl

private def MaskMode.encode : MaskMode → ℕ
  | .unmasked => 0
  | .futureMasked => 1

private theorem MaskMode.encode_injective : Function.Injective MaskMode.encode := by
  intro m₁ m₂ h; cases m₁ <;> cases m₂ <;> simp [MaskMode.encode] at h ⊢

private def StackSkel.encode : {d s : ℕ} → StackSkel d s → ℕ
  | _, _, .nil d => Nat.pair 0 d
  | _, _, @StackSkel.snoc _ r s prev L =>
    Nat.pair 1 (Nat.pair r (Nat.pair s (Nat.pair prev.encode
      (Nat.pair L.mode.encode (Nat.pair L.A.encode (Nat.pair L.B.encode L.C.encode))))))

private theorem StackSkel.encode_injective :
    ∀ {d₁ s₁ : ℕ} (st₁ : StackSkel d₁ s₁) {d₂ s₂ : ℕ} (st₂ : StackSkel d₂ s₂),
      st₁.encode = st₂.encode → (⟨d₁, s₁, st₁⟩ : Σ d s, StackSkel d s) = ⟨d₂, s₂, st₂⟩ := by
  intro d₁ s₁ st₁
  induction st₁ with
  | nil =>
    intro d₂ s₂ st₂
    cases st₂ with
    | nil =>
      intro h
      have hd : d₁ = d₂ := by
        have := congrArg (fun k => (Nat.unpair k).2) h
        simpa [StackSkel.encode] using this
      subst hd; rfl
    | snoc _ _ =>
      intro h; have := congrArg (fun k => (Nat.unpair k).1) h; simp [StackSkel.encode] at this
  | snoc prev₁ L₁ ih =>
    intro d₂ s₂ st₂
    cases st₂ with
    | nil =>
      intro h; have := congrArg (fun k => (Nat.unpair k).1) h; simp [StackSkel.encode] at this
    | snoc prev₂ L₂ =>
      intro h
      have h1 := congrArg (fun k => (Nat.unpair k).2) h
      simp only [StackSkel.encode, Nat.unpair_pair] at h1
      have hr := congrArg (fun k => (Nat.unpair k).1) h1
      have h2 := congrArg (fun k => (Nat.unpair k).2) h1
      simp only [Nat.unpair_pair] at hr h2
      have hs := congrArg (fun k => (Nat.unpair k).1) h2
      have h3 := congrArg (fun k => (Nat.unpair k).2) h2
      simp only [Nat.unpair_pair] at hs h3
      have hprev := congrArg (fun k => (Nat.unpair k).1) h3
      have h4 := congrArg (fun k => (Nat.unpair k).2) h3
      simp only [Nat.unpair_pair] at hprev h4
      have hm := congrArg (fun k => (Nat.unpair k).1) h4
      have h5 := congrArg (fun k => (Nat.unpair k).2) h4
      simp only [Nat.unpair_pair] at hm h5
      have hA := congrArg (fun k => (Nat.unpair k).1) h5
      have h6 := congrArg (fun k => (Nat.unpair k).2) h5
      simp only [Nat.unpair_pair] at hA h6
      have hB := congrArg (fun k => (Nat.unpair k).1) h6
      have hC := congrArg (fun k => (Nat.unpair k).2) h6
      simp only [Nat.unpair_pair] at hB hC
      have hpeq := ih prev₂ hprev
      subst hr; subst hs
      have hd := congrArg Sigma.fst hpeq
      subst hd
      cases hpeq
      have hm' := MaskMode.encode_injective hm
      have hA' := PLSkel.encode_injective L₁.A L₂.A hA
      have hB' := PLSkel.encode_injective L₁.B L₂.B hB
      have hC' := PLSkel.encode_injective L₁.C L₂.C hC
      cases L₁; cases L₂
      simp only at hm' hA' hB' hC'
      subst hm'
      cases hA'; cases hB'; cases hC'
      rfl

/-- The type of discrete UHAT skeletons is countable. -/
theorem countable_transSkel : Countable TransSkel := by
  refine Function.Injective.countable (f := fun σ : TransSkel => σ.stack.encode) ?_
  intro σ₁ σ₂ h
  have heq := StackSkel.encode_injective σ₁.stack σ₂.stack h
  cases σ₁; cases σ₂
  simp only at heq
  cases heq
  rfl

/-! ### Combinatorial bidegree-`(D, 1)` and `(D, 2)` polynomials -/

/-- Index type for monomials of degree `≤ D` in `W` weight vars and `≤ 1` in `P` PE vars. -/
abbrev VecMonom (W P D : ℕ) := (Fin D → Option (Fin W)) × Option (Fin P)

/-- Index type for monomials of degree `≤ D` in `W` weight vars and `≤ 2` in `P` PE vars. -/
abbrev ScoreMonom (W P D : ℕ) :=
  (Fin D → Option (Fin W)) × (Option (Fin P) × Option (Fin P))

/-- Combinatorial polynomial of bidegree `≤ (D, 1)` in weights and position embeddings. -/
abbrev VecPoly (W P D : ℕ) := VecMonom W P D → ℝ

/-- Combinatorial polynomial of bidegree `≤ (D, 2)` in weights and position embeddings. -/
abbrev ScorePoly (W P D : ℕ) := ScoreMonom W P D → ℝ

/-- Evaluate an optional variable index (`none ↦ 1`, `some i ↦ v i`). -/
@[expose] def evalOpt {k : ℕ} (v : Fin k → ℝ) : Option (Fin k) → ℝ
  | none => 1
  | some i => v i

/-- Evaluate a degree-`≤ D` weight monomial. -/
@[expose] def evalWMonom {W D : ℕ} (w : Fin W → ℝ) (α : Fin D → Option (Fin W)) : ℝ :=
  ∏ t : Fin D, evalOpt w (α t)

private theorem evalWMonom_lift {W D₁ D₂ : ℕ} (h : D₁ ≤ D₂) (w : Fin W → ℝ)
    (α : Fin D₁ → Option (Fin W)) :
    evalWMonom w (fun t : Fin D₂ => if ht : t.val < D₁ then α ⟨t.val, ht⟩ else none) =
      evalWMonom w α := by
  classical
  simp only [evalWMonom]
  let g : Fin D₂ → ℝ := fun t => evalOpt w (if ht : t.val < D₁ then α ⟨t.val, ht⟩ else none)
  change (∏ t : Fin D₂, g t) = ∏ t : Fin D₁, evalOpt w (α t)
  have hprod : (∏ t : Fin D₂, g t) =
      ∏ t ∈ Finset.univ.filter (fun t : Fin D₂ => t.val < D₁), g t := by
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun t _ ht => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [g, ht, ↓reduceDIte, evalOpt]
  rw [hprod]
  let e : Fin D₁ ↪ Fin D₂ :=
    ⟨fun t => ⟨t.val, lt_of_lt_of_le t.isLt h⟩,
      fun a b hab => Fin.ext (by dsimp only at hab; exact congrArg (Fin.val : Fin D₂ → ℕ) hab)⟩
  have he : ∀ t : Fin D₁, e t = ⟨t.val, lt_of_lt_of_le t.isLt h⟩ := fun _ => rfl
  have hset : Finset.univ.filter (fun t : Fin D₂ => t.val < D₁) = Finset.univ.map e := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro ht; exact ⟨⟨t.val, ht⟩, rfl⟩
    · rintro ⟨a, ha⟩; rw [he] at ha; exact ha ▸ a.isLt
  rw [hset, Finset.prod_map]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [he]
  simp only [g, t.isLt, ↓reduceDIte]

/-- Evaluate a `VecMonom`. -/
@[expose] def evalVecMonom {W P D : ℕ} (w : Fin W → ℝ) (p : Fin P → ℝ)
    (m : VecMonom W P D) : ℝ :=
  evalWMonom w m.1 * evalOpt p m.2

/-- Evaluate a `ScoreMonom`. -/
@[expose] def evalScoreMonom {W P D : ℕ} (w : Fin W → ℝ) (p : Fin P → ℝ)
    (m : ScoreMonom W P D) : ℝ :=
  evalWMonom w m.1 * (evalOpt p m.2.1 * evalOpt p m.2.2)

/-- Evaluate a `VecPoly`. -/
@[expose] def evalVecPoly {W P D : ℕ} (w : Fin W → ℝ) (p : Fin P → ℝ) (f : VecPoly W P D) : ℝ :=
  ∑ m : VecMonom W P D, f m * evalVecMonom w p m

/-- Evaluate a `ScorePoly`. -/
@[expose] def evalScorePoly {W P D : ℕ} (w : Fin W → ℝ) (p : Fin P → ℝ)
    (f : ScorePoly W P D) : ℝ :=
  ∑ m : ScoreMonom W P D, f m * evalScoreMonom w p m

private def vecPolyWeight {W P : ℕ} (j : Fin W) : VecPoly W P 1 :=
  fun m => if m = (fun _ => some j, none) then 1 else 0

private def vecPolyPE {W P : ℕ} (r : Fin P) : VecPoly W P 0 :=
  fun m => if m = (Fin.elim0, some r) then 1 else 0

private def vecPolyLift {W P D₁ D₂ : ℕ} (h : D₁ ≤ D₂) (f : VecPoly W P D₁) : VecPoly W P D₂ :=
  fun m =>
    if ∀ t : Fin D₂, D₁ ≤ t.val → m.1 t = none then
      f (fun t : Fin D₁ => m.1 ⟨t.val, lt_of_lt_of_le t.isLt h⟩, m.2)
    else 0

/-- Multiply a `VecPoly` by weight variable `j`. -/
@[expose] def vecPolyMulWeight {W P D : ℕ} (j : Fin W) (f : VecPoly W P D) :
    VecPoly W P (D + 1) :=
  fun m =>
    if m.1 0 = some j then
      f (fun t : Fin D => m.1 t.succ, m.2)
    else 0

/-- Embed a `VecPoly` into `ScorePoly` of the same weight degree. -/
@[expose] def vecPolyToScore {W P D : ℕ} (f : VecPoly W P D) : ScorePoly W P D :=
  fun m => if m.2.2 = none then f (m.1, m.2.1) else 0

/-- Lift the weight-degree bound of a `ScorePoly` from `D₁` to `D₂ ≥ D₁`. -/
@[expose] def scorePolyLift {W P D₁ D₂ : ℕ} (h : D₁ ≤ D₂) (f : ScorePoly W P D₁) :
    ScorePoly W P D₂ :=
  fun m =>
    if ∀ t : Fin D₂, D₁ ≤ t.val → m.1 t = none then
      f (fun t : Fin D₁ => m.1 ⟨t.val, lt_of_lt_of_le t.isLt h⟩, m.2)
    else 0

private def vecPolyMul {W P D₁ D₂ : ℕ} (f : VecPoly W P D₁) (g : VecPoly W P D₂) :
    ScorePoly W P (D₁ + D₂) :=
  fun m =>
    f (fun t : Fin D₁ => m.1 (Fin.castAdd D₂ t), m.2.1) *
    g (fun t : Fin D₂ => m.1 (Fin.natAdd D₁ t), m.2.2)

private theorem evalVecPoly_zero {W P D : ℕ} (w : Fin W → ℝ) (p : Fin P → ℝ) :
    evalVecPoly w p (0 : VecPoly W P D) = 0 := by
  simp [evalVecPoly]

private theorem evalVecPoly_add {W P D : ℕ} (w : Fin W → ℝ) (p : Fin P → ℝ)
    (f g : VecPoly W P D) :
    evalVecPoly w p (f + g) = evalVecPoly w p f + evalVecPoly w p g := by
  simp only [evalVecPoly, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Linearity of `evalVecPoly` over finite sums. -/
theorem evalVecPoly_sum {ι : Type*} [Fintype ι] {W P D : ℕ} (w : Fin W → ℝ)
    (p : Fin P → ℝ) (f : ι → VecPoly W P D) :
    evalVecPoly w p (∑ k : ι, f k) = ∑ k : ι, evalVecPoly w p (f k) := by
  simp only [evalVecPoly, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem evalVecPoly_weight {W P : ℕ} (w : Fin W → ℝ) (p : Fin P → ℝ) (j : Fin W) :
    evalVecPoly w p (vecPolyWeight j) = w j := by
  simp [evalVecPoly, vecPolyWeight, evalVecMonom, evalWMonom, evalOpt]

private theorem evalVecPoly_pe {W P : ℕ} (w : Fin W → ℝ) (p : Fin P → ℝ) (r : Fin P) :
    evalVecPoly w p (vecPolyPE (W := W) r) = p r := by
  simp [evalVecPoly, vecPolyPE, evalVecMonom, evalWMonom, evalOpt]

private theorem evalVecPoly_lift {W P D₁ D₂ : ℕ} (h : D₁ ≤ D₂) (w : Fin W → ℝ) (p : Fin P → ℝ)
    (f : VecPoly W P D₁) :
    evalVecPoly w p (vecPolyLift h f) = evalVecPoly w p f := by
  classical
  simp only [evalVecPoly, vecPolyLift, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  let emb : VecMonom W P D₁ ↪ VecMonom W P D₂ :=
    ⟨fun m => (fun t : Fin D₂ => if ht : t.val < D₁ then m.1 ⟨t.val, ht⟩ else none, m.2),
      fun m₁ m₂ heq => by
        dsimp only at heq
        have hsnd : m₁.2 = m₂.2 := (Prod.mk.inj heq).2
        refine Prod.ext (funext fun t => ?_) hsnd
        have h1 := congrFun (Prod.mk.inj heq).1 ⟨t.val, lt_of_lt_of_le t.isLt h⟩
        simpa [t.isLt] using h1⟩
  have hemb : ∀ m, emb m =
      (fun t : Fin D₂ => if ht : t.val < D₁ then m.1 ⟨t.val, ht⟩ else none, m.2) := fun _ => rfl
  have hfilt : Finset.univ.filter (fun m : VecMonom W P D₂ =>
      ∀ t : Fin D₂, D₁ ≤ t.val → m.1 t = none) = Finset.univ.map emb := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hm
      refine ⟨(fun t : Fin D₁ => m.1 ⟨t.val, lt_of_lt_of_le t.isLt h⟩, m.2), ?_⟩
      rw [hemb]
      refine Prod.ext (funext fun t => ?_) rfl
      dsimp only
      split_ifs with ht
      · rfl
      · exact (hm t (not_lt.mp ht)).symm
    · rintro ⟨m', rfl⟩ t ht
      rw [hemb]
      simp [not_lt.mpr ht]
  rw [hfilt, Finset.sum_map]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hf : f (fun t : Fin D₁ => (emb m).1 ⟨t.val, lt_of_lt_of_le t.isLt h⟩, (emb m).2) = f m := by
    congr 1
    rw [hemb]
    exact Prod.ext (funext fun t => by simp [t.isLt]) rfl
  rw [hf, hemb]
  simp only [evalVecMonom, evalWMonom_lift h w m.1]

/-- Evaluation of `vecPolyMulWeight`. -/
theorem evalVecPoly_mulWeight {W P D : ℕ} (w : Fin W → ℝ) (p : Fin P → ℝ)
    (j : Fin W) (f : VecPoly W P D) :
    evalVecPoly w p (vecPolyMulWeight j f) = w j * evalVecPoly w p f := by
  classical
  simp only [evalVecPoly, vecPolyMulWeight, ite_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.mul_sum]
  let emb : VecMonom W P D ↪ VecMonom W P (D + 1) :=
    ⟨fun m => (Fin.cons (some j) m.1, m.2), fun m₁ m₂ heq => by
      dsimp only at heq
      have hsnd : m₁.2 = m₂.2 := (Prod.mk.inj heq).2
      refine Prod.ext (funext fun t => ?_) hsnd
      have := congrFun (Prod.mk.inj heq).1 t.succ
      simpa using this⟩
  have hemb : ∀ m, emb m = (Fin.cons (some j) m.1, m.2) := fun _ => rfl
  have hfilt : Finset.univ.filter (fun m : VecMonom W P (D + 1) => m.1 0 = some j) =
      Finset.univ.map emb := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hm
      refine ⟨(fun t : Fin D => m.1 t.succ, m.2), ?_⟩
      rw [hemb]
      refine Prod.ext (funext fun t => ?_) rfl
      refine Fin.cases ?_ (fun t' => ?_) t
      · simp [hm]
      · simp
    · rintro ⟨m', rfl⟩; rw [hemb]; simp
  rw [hfilt, Finset.sum_map]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hemb]
  simp only [evalVecMonom, evalWMonom, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, evalOpt]
  ring

/-- Evaluation of `vecPolyToScore`. -/
theorem evalScorePoly_vecPolyToScore {W P D : ℕ} (w : Fin W → ℝ) (p : Fin P → ℝ)
    (f : VecPoly W P D) :
    evalScorePoly w p (vecPolyToScore f) = evalVecPoly w p f := by
  classical
  simp only [evalScorePoly, vecPolyToScore, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  let emb : VecMonom W P D ↪ ScoreMonom W P D :=
    ⟨fun m => (m.1, (m.2, none)), fun a b h => by
      dsimp only at h
      have h1 : a.1 = b.1 := (Prod.mk.inj h).1
      have h2 : a.2 = b.2 := (Prod.mk.inj (Prod.mk.inj h).2).1
      exact Prod.ext h1 h2⟩
  have hemb : ∀ m, emb m = (m.1, (m.2, none)) := fun _ => rfl
  have hfilt : Finset.univ.filter (fun m : ScoreMonom W P D => m.2.2 = none) =
      Finset.univ.map emb := by
    ext ⟨α, o₁, o₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun h => ⟨(α, o₁), by rw [hemb, h]⟩, fun ⟨m, hm⟩ => by rw [hemb] at hm; cases hm; rfl⟩
  rw [hfilt, Finset.sum_map]
  refine Finset.sum_congr rfl fun m _ => by
    rw [hemb]
    simp [evalScoreMonom, evalVecMonom, evalOpt]

/-- Evaluation of `scorePolyLift`. -/
theorem evalScorePoly_lift {W P D₁ D₂ : ℕ} (h : D₁ ≤ D₂) (w : Fin W → ℝ) (p : Fin P → ℝ)
    (f : ScorePoly W P D₁) :
    evalScorePoly w p (scorePolyLift h f) = evalScorePoly w p f := by
  classical
  simp only [evalScorePoly, scorePolyLift, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  let emb : ScoreMonom W P D₁ ↪ ScoreMonom W P D₂ :=
    ⟨fun m => (fun t : Fin D₂ => if ht : t.val < D₁ then m.1 ⟨t.val, ht⟩ else none, m.2),
      fun m₁ m₂ heq => by
        dsimp only at heq
        have hsnd : m₁.2 = m₂.2 := (Prod.mk.inj heq).2
        refine Prod.ext (funext fun t => ?_) hsnd
        have h1 := congrFun (Prod.mk.inj heq).1 ⟨t.val, lt_of_lt_of_le t.isLt h⟩
        simpa [t.isLt] using h1⟩
  have hemb : ∀ m, emb m =
      (fun t : Fin D₂ => if ht : t.val < D₁ then m.1 ⟨t.val, ht⟩ else none, m.2) := fun _ => rfl
  have hfilt : Finset.univ.filter (fun m : ScoreMonom W P D₂ =>
      ∀ t : Fin D₂, D₁ ≤ t.val → m.1 t = none) = Finset.univ.map emb := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hm
      refine ⟨(fun t : Fin D₁ => m.1 ⟨t.val, lt_of_lt_of_le t.isLt h⟩, m.2), ?_⟩
      rw [hemb]
      refine Prod.ext (funext fun t => ?_) rfl
      dsimp only
      split_ifs with ht
      · rfl
      · exact (hm t (not_lt.mp ht)).symm
    · rintro ⟨m', rfl⟩ t ht
      rw [hemb]
      simp [not_lt.mpr ht]
  rw [hfilt, Finset.sum_map]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hf : f (fun t : Fin D₁ => (emb m).1 ⟨t.val, lt_of_lt_of_le t.isLt h⟩, (emb m).2) = f m := by
    congr 1
    rw [hemb]
    exact Prod.ext (funext fun t => by simp [t.isLt]) rfl
  rw [hf, hemb]
  simp only [evalScoreMonom, evalWMonom_lift h w m.1]

private theorem evalScorePoly_mul {W P D₁ D₂ : ℕ} (w : Fin W → ℝ) (p : Fin P → ℝ)
    (f : VecPoly W P D₁) (g : VecPoly W P D₂) :
    evalScorePoly w p (vecPolyMul f g) = evalVecPoly w p f * evalVecPoly w p g := by
  simp only [evalScorePoly, evalVecPoly, vecPolyMul, Finset.sum_mul_sum]
  let e : VecMonom W P D₁ × VecMonom W P D₂ ≃ ScoreMonom W P (D₁ + D₂) :=
    { toFun := fun p => (Fin.addCases p.1.1 p.2.1, (p.1.2, p.2.2))
      invFun := fun m =>
        ((fun t => m.1 (Fin.castAdd D₂ t), m.2.1), (fun t => m.1 (Fin.natAdd D₁ t), m.2.2))
      left_inv := fun ⟨⟨a₁, o₁⟩, ⟨a₂, o₂⟩⟩ =>
        Prod.ext (Prod.ext (funext fun t => by simp) rfl)
          (Prod.ext (funext fun t => by simp) rfl)
      right_inv := fun ⟨a, o₁, o₂⟩ => by
        refine Prod.ext (funext fun t => ?_) rfl
        refine Fin.addCases (fun t₁ => by simp) (fun t₂ => by simp) t }
  rw [← Equiv.sum_comp e, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun ⟨m₁, m₂⟩ _ => ?_
  simp only [e, Equiv.coe_fn_mk, evalScoreMonom, evalVecMonom, evalWMonom, Fin.prod_univ_add,
    Fin.addCases_left, Fin.addCases_right]
  ring

private theorem evalScorePoly_sub {W P D : ℕ} (w : Fin W → ℝ) (p : Fin P → ℝ)
    (f g : ScorePoly W P D) :
    evalScorePoly w p (f - g) = evalScorePoly w p f - evalScorePoly w p g := by
  simp only [evalScorePoly, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Negation commutes with `evalScorePoly`. -/
theorem evalScorePoly_neg {W P D : ℕ} (w : Fin W → ℝ) (p : Fin P → ℝ)
    (f : ScorePoly W P D) :
    evalScorePoly w p (-f) = -evalScorePoly w p f := by
  simp only [evalScorePoly, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private theorem evalScorePoly_sum {ι : Type*} [Fintype ι] {W P D : ℕ} (w : Fin W → ℝ)
    (p : Fin P → ℝ) (f : ι → ScorePoly W P D) :
    evalScorePoly w p (∑ k : ι, f k) = ∑ k : ι, evalScorePoly w p (f k) := by
  simp only [evalScorePoly, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Sign agreement on a list of `ScorePoly`s (recording `< 0`, `= 0`, `> 0` via `±q`). -/
@[expose] def SameSigns {W P D : ℕ} (tests : List (ScorePoly W P D))
    (w₁ w₂ : Fin W → ℝ) (p₁ p₂ : Fin P → ℝ) : Prop :=
  ∀ q ∈ tests,
    (0 < evalScorePoly w₁ p₁ q ↔ 0 < evalScorePoly w₂ p₂ q) ∧
    (0 < evalScorePoly w₁ p₁ (-q) ↔ 0 < evalScorePoly w₂ p₂ (-q))

private theorem SameSigns.mono {W P D : ℕ} {t₁ t₂ : List (ScorePoly W P D)}
    {w₁ w₂ : Fin W → ℝ} {p₁ p₂ : Fin P → ℝ}
    (hsub : ∀ q ∈ t₁, q ∈ t₂) (h : SameSigns t₂ w₁ w₂ p₁ p₂) :
    SameSigns t₁ w₁ w₂ p₁ p₂ :=
  fun q hq => h q (hsub q hq)

private theorem SameSigns.nonneg_iff {W P D : ℕ} {tests : List (ScorePoly W P D)}
    {w₁ w₂ : Fin W → ℝ} {p₁ p₂ : Fin P → ℝ}
    (h : SameSigns tests w₁ w₂ p₁ p₂) {q : ScorePoly W P D} (hq : q ∈ tests) :
    0 ≤ evalScorePoly w₁ p₁ q ↔ 0 ≤ evalScorePoly w₂ p₂ q := by
  have hneg := (h q hq).2
  rw [evalScorePoly_neg, evalScorePoly_neg] at hneg
  constructor <;> intro hle <;> by_contra hlt
  · have : 0 < -evalScorePoly w₂ p₂ q := by linarith
    have : 0 < -evalScorePoly w₁ p₁ q := hneg.mpr this
    linarith
  · have : 0 < -evalScorePoly w₁ p₁ q := by linarith
    have : 0 < -evalScorePoly w₂ p₂ q := hneg.mp this
    linarith

/-! ### Symbolic evaluation of piecewise linear maps and layer stacks -/

private theorem sym_pl_step {r s : ℕ} (sk : PLSkel r s) :
    ∃ (Δ : ℕ) (M_br M_tst : ℕ),
      ∀ (W P D : ℕ) (off : Fin sk.weightCount → Fin W) (v : Fin r → VecPoly W P D),
        ∃ (branches : List (Fin s → VecPoly W P (D + Δ)))
          (tests : List (ScorePoly W P (D + Δ))),
          branches.length ≤ M_br ∧ tests.length ≤ M_tst ∧
          ∀ (f₁ f₂ : PiecewiseLinear r s) (hf₁ : f₁.skel = sk) (hf₂ : f₂.skel = sk)
            (w₁ w₂ : Fin W → ℝ) (p₁ p₂ : Fin P → ℝ),
            (∀ k, w₁ (off k) = f₁.extractWeights (hf₁ ▸ k)) →
            (∀ k, w₂ (off k) = f₂.extractWeights (hf₂ ▸ k)) →
            SameSigns tests w₁ w₂ p₁ p₂ →
            ∃ u ∈ branches,
              (∀ c, f₁.eval (fun j => evalVecPoly w₁ p₁ (v j)) c = evalVecPoly w₁ p₁ (u c)) ∧
              (∀ c, f₂.eval (fun j => evalVecPoly w₂ p₂ (v j)) c = evalVecPoly w₂ p₂ (u c)) := by
  induction sk with
  | id =>
    refine ⟨0, 1, 0, fun W P D _ v => ⟨[v], [], le_rfl, le_rfl, ?_⟩⟩
    intro f₁ f₂ hf₁ hf₂ w₁ w₂ p₁ p₂ _ _ _
    cases f₁ <;> cases f₂ <;> simp [PiecewiseLinear.skel] at hf₁ hf₂
    exact ⟨v, by simp, fun _ => by simp, fun _ => by simp⟩
  | affine f b ih =>
    rename_i a
    obtain ⟨Δ, M_br, M_tst, hih⟩ := ih
    refine ⟨Δ + 1, M_br, M_tst, fun W P D off v => ?_⟩
    let off_f : Fin f.weightCount → Fin W := fun k => off (Fin.castAdd (b * a + b) k)
    let off_A : Fin b → Fin a → Fin W := fun j k =>
      off (Fin.natAdd f.weightCount (Fin.castAdd b (finProdFinEquiv (j, k))))
    let off_c : Fin b → Fin W := fun j =>
      off (Fin.natAdd f.weightCount (Fin.natAdd (b * a) j))
    obtain ⟨br_f, tst_f, hbr, htst, hspec⟩ := hih W P D off_f v
    let mapBr : (Fin a → VecPoly W P (D + Δ)) → (Fin b → VecPoly W P (D + (Δ + 1))) :=
      fun u j =>
        (∑ k : Fin a, vecPolyMulWeight (off_A j k) (u k)) +
          vecPolyLift (by omega : 1 ≤ D + (Δ + 1)) (vecPolyWeight (off_c j))
    let tst' : List (ScorePoly W P (D + (Δ + 1))) :=
      tst_f.map (scorePolyLift (by omega : D + Δ ≤ D + (Δ + 1)))
    refine ⟨br_f.map mapBr, tst', by simpa using hbr, by simpa [tst'] using htst, ?_⟩
    intro f₁ f₂ hf₁ hf₂ w₁ w₂ p₁ p₂ hw₁ hw₂ hss
    cases f₁ with
    | id => simp [PiecewiseLinear.skel] at hf₁
    | relu _ _ => simp [PiecewiseLinear.skel] at hf₁
    | affine g₁ A₁ c₁ =>
      cases f₂ with
      | id => simp [PiecewiseLinear.skel] at hf₂
      | relu _ _ => simp [PiecewiseLinear.skel] at hf₂
      | affine g₂ A₂ c₂ =>
        simp only [PiecewiseLinear.skel, PLSkel.affine.injEq] at hf₁ hf₂
        obtain ⟨ha₁, hg₁⟩ := hf₁
        obtain ⟨ha₂, hg₂⟩ := hf₂
        subst ha₁; subst ha₂
        have hg₁' : g₁.skel = f := by cases hg₁; rfl
        have hg₂' : g₂.skel = f := by cases hg₂; rfl
        have hss_f : SameSigns tst_f w₁ w₂ p₁ p₂ := by
          intro q hq
          have hq' : scorePolyLift (by omega) q ∈ tst' := List.mem_map.mpr ⟨q, hq, rfl⟩
          have := hss _ hq'
          simpa [evalScorePoly_lift, evalScorePoly_neg] using this
        have hw₁_g : ∀ k, w₁ (off_f k) = g₁.extractWeights (hg₁' ▸ k) := by
          intro k
          have h1 := hw₁ (Fin.castAdd (b * _ + b) k)
          subst hg₁'
          simpa [off_f, PiecewiseLinear.extractWeights] using h1
        have hw₂_g : ∀ k, w₂ (off_f k) = g₂.extractWeights (hg₂' ▸ k) := by
          intro k
          have h2 := hw₂ (Fin.castAdd (b * _ + b) k)
          subst hg₂'
          simpa [off_f, PiecewiseLinear.extractWeights] using h2
        obtain ⟨u, hu_mem, hu₁, hu₂⟩ := hspec g₁ g₂ hg₁' hg₂' w₁ w₂ p₁ p₂ hw₁_g hw₂_g hss_f
        refine ⟨mapBr u, List.mem_map.mpr ⟨u, hu_mem, rfl⟩, ?_, ?_⟩
        · intro j
          have hwA : ∀ k, w₁ (off_A j k) = A₁ j k := by
            intro k
            have h1 := hw₁ (Fin.natAdd f.weightCount (Fin.castAdd b (finProdFinEquiv (j, k))))
            subst hg₁'
            simp only [PiecewiseLinear.extractWeights, appendVec_natAdd, appendVec_castAdd,
              Equiv.symm_apply_apply] at h1
            exact h1
          have hwc : w₁ (off_c j) = c₁ j := by
            have h1 := hw₁ (Fin.natAdd f.weightCount (Fin.natAdd (b * _) j))
            subst hg₁'
            simpa [off_c, PiecewiseLinear.extractWeights] using h1
          simp only [PiecewiseLinear.eval_affine, mapBr, evalVecPoly_add, evalVecPoly_sum,
            evalVecPoly_mulWeight, evalVecPoly_lift, evalVecPoly_weight, hwA, hwc, hu₁]
        · intro j
          have hwA : ∀ k, w₂ (off_A j k) = A₂ j k := by
            intro k
            have h2 := hw₂ (Fin.natAdd f.weightCount (Fin.castAdd b (finProdFinEquiv (j, k))))
            subst hg₂'
            simp only [PiecewiseLinear.extractWeights, appendVec_natAdd, appendVec_castAdd,
              Equiv.symm_apply_apply] at h2
            exact h2
          have hwc : w₂ (off_c j) = c₂ j := by
            have h2 := hw₂ (Fin.natAdd f.weightCount (Fin.natAdd (b * _) j))
            subst hg₂'
            simpa [off_c, PiecewiseLinear.extractWeights] using h2
          simp only [PiecewiseLinear.eval_affine, mapBr, evalVecPoly_add, evalVecPoly_sum,
            evalVecPoly_mulWeight, evalVecPoly_lift, evalVecPoly_weight, hwA, hwc, hu₂]
  | relu f idx ih =>
    obtain ⟨Δ, M_br, M_tst, hih⟩ := ih
    refine ⟨Δ, 2 * M_br, M_tst + M_br, fun W P D off v => ?_⟩
    obtain ⟨br_f, tst_f, hbr, htst, hspec⟩ := hih W P D off v
    let br' := br_f.flatMap (fun u => [u, Function.update u idx 0])
    let tst' := tst_f ++ br_f.map (fun u => vecPolyToScore (u idx))
    have hbr_len : br'.length ≤ 2 * M_br := by
      have : br'.length = 2 * br_f.length := by
        induction br_f with
        | nil => simp [br']
        | cons u t iht => simp [br', List.flatMap_cons] at iht ⊢; omega
      omega
    have htst_len : tst'.length ≤ M_tst + M_br := by
      simp only [tst', List.length_append, List.length_map]; omega
    refine ⟨br', tst', hbr_len, htst_len, ?_⟩
    intro f₁ f₂ hf₁ hf₂ w₁ w₂ p₁ p₂ hw₁ hw₂ hss
    cases f₁ with
    | id => simp [PiecewiseLinear.skel] at hf₁
    | affine _ _ _ => simp [PiecewiseLinear.skel] at hf₁
    | relu g₁ i₁ =>
      cases f₂ with
      | id => simp [PiecewiseLinear.skel] at hf₂
      | affine _ _ _ => simp [PiecewiseLinear.skel] at hf₂
      | relu g₂ i₂ =>
        simp only [PiecewiseLinear.skel, PLSkel.relu.injEq] at hf₁ hf₂
        obtain ⟨hg₁, hi₁⟩ := hf₁
        obtain ⟨hg₂, hi₂⟩ := hf₂
        have hg₁' : g₁.skel = f := by cases hg₁; rfl
        have hg₂' : g₂.skel = f := by cases hg₂; rfl
        have hss_f : SameSigns tst_f w₁ w₂ p₁ p₂ :=
          hss.mono fun q hq => List.mem_append_left _ hq
        have hw₁' : ∀ k, w₁ (off k) = g₁.extractWeights (hg₁' ▸ k) := by
          intro k
          have h1 := hw₁ k
          cases hg₁'; cases hi₁
          simpa [PiecewiseLinear.extractWeights] using h1
        have hw₂' : ∀ k, w₂ (off k) = g₂.extractWeights (hg₂' ▸ k) := by
          intro k
          have h2 := hw₂ k
          cases hg₂'; cases hi₂
          simpa [PiecewiseLinear.extractWeights] using h2
        obtain ⟨u, hu_mem, hu₁, hu₂⟩ := hspec g₁ g₂ hg₁' hg₂' w₁ w₂ p₁ p₂ hw₁' hw₂' hss_f
        have hq_mem : vecPolyToScore (u idx) ∈ tst' :=
          List.mem_append_right _ (List.mem_map.mpr ⟨u, hu_mem, rfl⟩)
        have hnn_iff : 0 ≤ evalVecPoly w₁ p₁ (u idx) ↔ 0 ≤ evalVecPoly w₂ p₂ (u idx) := by
          simpa [evalScorePoly_vecPolyToScore] using hss.nonneg_iff hq_mem
        by_cases hnn₁ : 0 ≤ evalVecPoly w₁ p₁ (u idx)
        · have hnn₂ : 0 ≤ evalVecPoly w₂ p₂ (u idx) := hnn_iff.mp hnn₁
          refine ⟨u, List.mem_flatMap.mpr ⟨u, hu_mem, by simp⟩, ?_, ?_⟩
          · intro c
            simp only [PiecewiseLinear.eval_relu, hi₁]
            by_cases hc : c = idx
            · rw [hc]; simp [hu₁ idx, max_eq_right hnn₁]
            · simp [Function.update_of_ne hc, hu₁ c]
          · intro c
            simp only [PiecewiseLinear.eval_relu, hi₂]
            by_cases hc : c = idx
            · rw [hc]; simp [hu₂ idx, max_eq_right hnn₂]
            · simp [Function.update_of_ne hc, hu₂ c]
        · have hlt₁ : evalVecPoly w₁ p₁ (u idx) ≤ 0 := le_of_lt (not_le.mp hnn₁)
          have hlt₂ : evalVecPoly w₂ p₂ (u idx) ≤ 0 :=
            le_of_lt (not_le.mp (fun h => hnn₁ (hnn_iff.mpr h)))
          refine ⟨Function.update u idx 0, List.mem_flatMap.mpr ⟨u, hu_mem, by simp⟩, ?_, ?_⟩
          · intro c
            simp only [PiecewiseLinear.eval_relu, hi₁]
            by_cases hc : c = idx
            · rw [hc]; simp [hu₁ idx, max_eq_left hlt₁, evalVecPoly_zero]
            · simp [Function.update_of_ne hc, hu₁ c]
          · intro c
            simp only [PiecewiseLinear.eval_relu, hi₂]
            by_cases hc : c = idx
            · rw [hc]; simp [hu₂ idx, max_eq_left hlt₂, evalVecPoly_zero]
            · simp [Function.update_of_ne hc, hu₂ c]

/-- Symbolic degree-`(D, 2)` branch-and-test theorem for any `StackSkel`: for a fixed skeleton,
polynomially many candidate output vectors per position and polynomially many sign-test
polynomials determine the exact UHAT evaluation across all parameter realizations. -/
theorem sym_stack_bound {d s : ℕ} (sk : StackSkel d s) :
    ∃ (D C_br E_br C_tst E_tst : ℕ),
      ∀ (n : ℕ) (W : ℕ) (off_tok : Option Bool → Fin d → Fin W)
        (off_st : Fin sk.weightCount → Fin W),
        let P := (n + 1) * d
        ∃ (cands : Fin (n + 1) → List (Fin s → VecPoly W P D))
          (tests : List (ScorePoly W P (2 * D))),
          (∀ i, (cands i).length ≤ C_br * (n + 1) ^ E_br) ∧
          tests.length ≤ C_tst * (n + 1) ^ E_tst ∧
          ∀ (T₁ T₂ : Transformer Bool d s) (hst₁ : T₁.layers.skel = sk) (hst₂ : T₂.layers.skel = sk)
            (w₁ w₂ : Fin W → ℝ),
            (∀ tok c, w₁ (off_tok tok c) = T₁.tokenEm tok c) →
            (∀ tok c, w₂ (off_tok tok c) = T₂.tokenEm tok c) →
            (∀ k, w₁ (off_st k) = T₁.layers.extractWeights (hst₁ ▸ k)) →
            (∀ k, w₂ (off_st k) = T₂.layers.extractWeights (hst₂ ▸ k)) →
            SameSigns tests w₁ w₂ (T₁.extractPE n) (T₂.extractPE n) →
            ∀ (x : BitString n) (i : Fin (n + 1)),
              ∃ u ∈ cands i,
                (∀ c, T₁.layers.eval uhaLeft (inputSeqOfBitString T₁.tokenEm T₁.pe x) i c =
                  evalVecPoly w₁ (T₁.extractPE n) (u c)) ∧
                (∀ c, T₂.layers.eval uhaLeft (inputSeqOfBitString T₂.tokenEm T₂.pe x) i c =
                  evalVecPoly w₂ (T₂.extractPE n) (u c)) := by
  induction sk with
  | nil =>
    refine ⟨1, 3, 0, 0, 0, fun n W off_tok _ => ?_⟩
    let mkTok : Fin (n + 1) → Option Bool → Fin d → VecPoly W ((n + 1) * d) 1 :=
      fun i tok c =>
        vecPolyWeight (off_tok tok c) +
          vecPolyLift (by omega : 0 ≤ 1) (vecPolyPE (finProdFinEquiv (i, c)))
    refine ⟨fun i => [mkTok i (some true), mkTok i (some false), mkTok i none], [],
      fun _ => by simp, by simp, ?_⟩
    intro T₁ T₂ hst₁ hst₂ w₁ w₂ htok₁ htok₂ _ _ _ x i
    cases hL₁ : T₁.layers <;> simp [hL₁, LayerStack.skel] at hst₁
    cases hL₂ : T₂.layers <;> simp [hL₂, LayerStack.skel] at hst₂
    by_cases hi : i.val < n
    · cases hx : x ⟨i.val, hi⟩
      · refine ⟨mkTok i (some false), by simp, fun c => by
            simp [inputSeqOfBitString_eq_add, hi, hx, mkTok, evalVecPoly_add, evalVecPoly_weight,
              evalVecPoly_lift, evalVecPoly_pe, htok₁, Transformer.extractPE],
          fun c => by
            simp [inputSeqOfBitString_eq_add, hi, hx, mkTok, evalVecPoly_add, evalVecPoly_weight,
              evalVecPoly_lift, evalVecPoly_pe, htok₂, Transformer.extractPE]⟩
      · refine ⟨mkTok i (some true), by simp, fun c => by
            simp [inputSeqOfBitString_eq_add, hi, hx, mkTok, evalVecPoly_add, evalVecPoly_weight,
              evalVecPoly_lift, evalVecPoly_pe, htok₁, Transformer.extractPE],
          fun c => by
            simp [inputSeqOfBitString_eq_add, hi, hx, mkTok, evalVecPoly_add, evalVecPoly_weight,
              evalVecPoly_lift, evalVecPoly_pe, htok₂, Transformer.extractPE]⟩
    · refine ⟨mkTok i none, by simp, fun c => by
          simp [inputSeqOfBitString_eq_add, hi, mkTok, evalVecPoly_add, evalVecPoly_weight,
            evalVecPoly_lift, evalVecPoly_pe, htok₁, Transformer.extractPE],
        fun c => by
          simp [inputSeqOfBitString_eq_add, hi, mkTok, evalVecPoly_add, evalVecPoly_weight,
            evalVecPoly_lift, evalVecPoly_pe, htok₂, Transformer.extractPE]⟩
  | snoc prevSk LSk ih =>
    rename_i r s
    obtain ⟨D, C_br, E_br, C_tst, E_tst, hih⟩ := ih
    obtain ⟨ΔA, M_brA, M_tstA, hsymA⟩ := sym_pl_step LSk.A
    obtain ⟨ΔB, M_brB, M_tstB, hsymB⟩ := sym_pl_step LSk.B
    obtain ⟨ΔC, M_brC, M_tstC, hsymC⟩ := sym_pl_step LSk.C
    let D' := D + max ΔA (max ΔB ΔC)
    let C_br' := M_brC * (C_br + C_br * C_br)
    let E_br' := 2 * E_br + 1
    let C_tst' := C_tst + C_br * M_tstA + C_br * M_tstB +
      C_br * C_br * C_br * M_brA * M_brB * M_brB + (C_br + C_br * C_br) * M_tstC
    let E_tst' := max E_tst (max (E_br + 1) (max (3 * E_br + 3) (2 * E_br + 2)))
    refine ⟨D', C_br', E_br', C_tst', E_tst', fun n W off_tok off_st => ?_⟩
    let P := (n + 1) * d
    let off_prev : Fin prevSk.weightCount → Fin W := fun k =>
      off_st (Fin.castAdd LSk.weightCount k)
    let off_A : Fin LSk.A.weightCount → Fin W := fun k =>
      off_st (Fin.natAdd prevSk.weightCount
        (Fin.castAdd (LSk.B.weightCount + LSk.C.weightCount) k))
    let off_B : Fin LSk.B.weightCount → Fin W := fun k =>
      off_st (Fin.natAdd prevSk.weightCount
        (Fin.natAdd LSk.A.weightCount (Fin.castAdd LSk.C.weightCount k)))
    let off_C : Fin LSk.C.weightCount → Fin W := fun k =>
      off_st (Fin.natAdd prevSk.weightCount
        (Fin.natAdd LSk.A.weightCount (Fin.natAdd LSk.B.weightCount k)))
    obtain ⟨candsPrev, tstPrev, hbrPrev, htstPrev, hspecPrev⟩ := hih n W off_tok off_prev
    let runA (v : Fin r → VecPoly W P D) := hsymA W P D off_A v
    let runB (v : Fin r → VecPoly W P D) := hsymB W P D off_B v
    let brA (v : Fin r → VecPoly W P D) := (runA v).choose
    let tstA (v : Fin r → VecPoly W P D) := (runA v).choose_spec.choose
    let brB (v : Fin r → VecPoly W P D) := (runB v).choose
    let tstB (v : Fin r → VecPoly W P D) := (runB v).choose_spec.choose
    let liftD_prev : ScorePoly W P (2 * D) → ScorePoly W P (2 * D') :=
      scorePolyLift (by omega : 2 * D ≤ 2 * D')
    let liftD_A : ScorePoly W P (D + ΔA) → ScorePoly W P (2 * D') :=
      scorePolyLift (by omega : D + ΔA ≤ 2 * D')
    let liftD_B : ScorePoly W P (D + ΔB) → ScorePoly W P (2 * D') :=
      scorePolyLift (by omega : D + ΔB ≤ 2 * D')
    let liftD_AB : ScorePoly W P ((D + ΔA) + (D + ΔB)) → ScorePoly W P (2 * D') :=
      scorePolyLift (by omega : (D + ΔA) + (D + ΔB) ≤ 2 * D')
    let liftD_C : ScorePoly W P (D + ΔC) → ScorePoly W P (2 * D') :=
      scorePolyLift (by omega : D + ΔC ≤ 2 * D')
    let liftVec_C : VecPoly W P (D + ΔC) → VecPoly W P D' :=
      vecPolyLift (by omega : D + ΔC ≤ D')
    let allPos : List (Fin (n + 1)) := List.finRange (n + 1)
    let allTstA : List (ScorePoly W P (2 * D')) :=
      allPos.flatMap fun i => (candsPrev i).flatMap fun u => (tstA u).map liftD_A
    let allTstB : List (ScorePoly W P (2 * D')) :=
      allPos.flatMap fun j => (candsPrev j).flatMap fun v => (tstB v).map liftD_B
    let dotAB (uA : Fin r → VecPoly W P (D + ΔA)) (vB : Fin r → VecPoly W P (D + ΔB)) :
        ScorePoly W P (2 * D') :=
      liftD_AB (∑ c : Fin r, vecPolyMul (uA c) (vB c))
    let allScoreDiffs : List (ScorePoly W P (2 * D')) :=
      allPos.flatMap fun i => (candsPrev i).flatMap fun u => (brA u).flatMap fun uA =>
      allPos.flatMap fun j₁ => (candsPrev j₁).flatMap fun v₁ => (brB v₁).flatMap fun vB₁ =>
      allPos.flatMap fun j₂ => (candsPrev j₂).flatMap fun v₂ => (brB v₂).map fun vB₂ =>
        dotAB uA vB₁ - dotAB uA vB₂
    let pairInputs (i : Fin (n + 1)) : List (Fin (r + r) → VecPoly W P D) :=
      ((candsPrev i).map fun u => Fin.addCases u (fun _ => 0)) ++
      ((candsPrev i).flatMap fun u => allPos.flatMap fun j => (candsPrev j).map fun v =>
        Fin.addCases u v)
    let runC (z : Fin (r + r) → VecPoly W P D) := hsymC W P D off_C z
    let brC (z : Fin (r + r) → VecPoly W P D) := (runC z).choose
    let tstC (z : Fin (r + r) → VecPoly W P D) := (runC z).choose_spec.choose
    let candsNew (i : Fin (n + 1)) : List (Fin s → VecPoly W P D') :=
      (pairInputs i).flatMap fun z => (brC z).map fun out => fun c => liftVec_C (out c)
    let allTstC : List (ScorePoly W P (2 * D')) :=
      allPos.flatMap fun i => (pairInputs i).flatMap fun z => (tstC z).map liftD_C
    let testsNew : List (ScorePoly W P (2 * D')) :=
      tstPrev.map liftD_prev ++ allTstA ++ allTstB ++ allScoreDiffs ++ allTstC
    have hflat_le : ∀ {α β : Type} (l : List α) (f : α → List β) (K : ℕ),
        (∀ a ∈ l, (f a).length ≤ K) → (l.flatMap f).length ≤ l.length * K := by
      intro α β l f K hK
      induction l with
      | nil => simp
      | cons a t iht =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have h1 := hK a (by simp)
        have h2 := iht (fun x hx => hK x (by simp [hx]))
        omega
    have hpow_mono : ∀ {a b : ℕ}, a ≤ b → (n + 1) ^ a ≤ (n + 1) ^ b :=
      fun hab => Nat.pow_le_pow_right (Nat.succ_pos n) hab
    have hpair_len : ∀ i : Fin (n + 1),
        (pairInputs i).length ≤ (C_br + C_br * C_br) * (n + 1) ^ E_br' := by
      intro i
      simp only [pairInputs, List.length_append, List.length_map]
      have h1 : (candsPrev i).length ≤ C_br * (n + 1) ^ E_br := hbrPrev i
      have h2 : ((candsPrev i).flatMap fun u => allPos.flatMap fun j =>
          (candsPrev j).map fun v => (Fin.addCases u v : Fin (r + r) → VecPoly W P D)).length ≤
          (C_br * (n + 1) ^ E_br) * ((n + 1) * (C_br * (n + 1) ^ E_br)) := by
        refine le_trans (hflat_le _ _ ((n + 1) * (C_br * (n + 1) ^ E_br)) fun u _ => ?_) ?_
        · refine le_trans (hflat_le _ _ (C_br * (n + 1) ^ E_br) fun j _ => ?_) ?_
          · simpa using hbrPrev j
          · simp [allPos]
        · exact Nat.mul_le_mul_right _ h1
      have hE1 : E_br ≤ E_br' := by dsimp [E_br']; omega
      have h1' : C_br * (n + 1) ^ E_br ≤ C_br * (n + 1) ^ E_br' :=
        Nat.mul_le_mul_left _ (hpow_mono hE1)
      have h2' : (C_br * (n + 1) ^ E_br) * ((n + 1) * (C_br * (n + 1) ^ E_br)) =
          (C_br * C_br) * (n + 1) ^ E_br' := by
        dsimp [E_br']
        rw [pow_succ, two_mul, pow_add]
        ring
      have hadd : C_br * (n + 1) ^ E_br' + (C_br * C_br) * (n + 1) ^ E_br' =
          (C_br + C_br * C_br) * (n + 1) ^ E_br' := by ring
      omega
    have hcandsNew_len : ∀ i : Fin (n + 1), (candsNew i).length ≤ C_br' * (n + 1) ^ E_br' := by
      intro i
      dsimp only [candsNew]
      calc ((pairInputs i).flatMap fun z =>
            (brC z).map fun out => fun c => liftVec_C (out c)).length
          ≤ (pairInputs i).length * M_brC := hflat_le _ _ M_brC fun z _ => by
            simpa [brC] using (runC z).choose_spec.choose_spec.1
        _ ≤ ((C_br + C_br * C_br) * (n + 1) ^ E_br') * M_brC :=
            Nat.mul_le_mul_right _ (hpair_len i)
        _ = C_br' * (n + 1) ^ E_br' := by dsimp [C_br']; ring
    have htestsNew_len : testsNew.length ≤ C_tst' * (n + 1) ^ E_tst' := by
      simp only [testsNew, List.length_append, List.length_map]
      have hp0 : tstPrev.length ≤ C_tst * (n + 1) ^ E_tst' :=
        le_trans htstPrev (Nat.mul_le_mul_left _ (hpow_mono (le_max_left _ _)))
      have hpA : allTstA.length ≤ (C_br * M_tstA) * (n + 1) ^ E_tst' := by
        have hA1 : allTstA.length ≤ (n + 1) * (C_br * (n + 1) ^ E_br * M_tstA) := by
          dsimp only [allTstA]
          refine le_trans (hflat_le _ _ (C_br * (n + 1) ^ E_br * M_tstA) fun i _ => ?_) ?_
          · refine le_trans (hflat_le _ _ M_tstA fun u _ => by
              simpa [tstA] using (runA u).choose_spec.choose_spec.2.1) ?_
            exact Nat.mul_le_mul_right _ (hbrPrev i)
          · simp [allPos]
        have heq : (n + 1) * (C_br * (n + 1) ^ E_br * M_tstA) =
            (C_br * M_tstA) * (n + 1) ^ (E_br + 1) := by rw [pow_succ]; ring
        rw [heq] at hA1
        exact le_trans hA1 (Nat.mul_le_mul_left _
          (hpow_mono (le_trans (le_max_left _ _) (le_max_right _ _))))
      have hpB : allTstB.length ≤ (C_br * M_tstB) * (n + 1) ^ E_tst' := by
        have hB1 : allTstB.length ≤ (n + 1) * (C_br * (n + 1) ^ E_br * M_tstB) := by
          dsimp only [allTstB]
          refine le_trans (hflat_le _ _ (C_br * (n + 1) ^ E_br * M_tstB) fun j _ => ?_) ?_
          · refine le_trans (hflat_le _ _ M_tstB fun v _ => by
              simpa [tstB] using (runB v).choose_spec.choose_spec.2.1) ?_
            exact Nat.mul_le_mul_right _ (hbrPrev j)
          · simp [allPos]
        have heq : (n + 1) * (C_br * (n + 1) ^ E_br * M_tstB) =
            (C_br * M_tstB) * (n + 1) ^ (E_br + 1) := by rw [pow_succ]; ring
        rw [heq] at hB1
        exact le_trans hB1 (Nat.mul_le_mul_left _
          (hpow_mono (le_trans (le_max_left _ _) (le_max_right _ _))))
      have hpSD : allScoreDiffs.length ≤
          (C_br * C_br * C_br * M_brA * M_brB * M_brB) * (n + 1) ^ E_tst' := by
        let B1 := C_br * (n + 1) ^ E_br
        let K_j2 := (n + 1) * (B1 * M_brB)
        let K_j1 := (n + 1) * (B1 * (M_brB * K_j2))
        let K_i := (n + 1) * (B1 * (M_brA * K_j1))
        have hSD1 : allScoreDiffs.length ≤ K_i := by
          dsimp only [allScoreDiffs]
          refine le_trans (hflat_le _ _ (B1 * (M_brA * K_j1)) fun i _ => ?_)
            (by simp only [allPos, List.length_finRange, K_i, le_refl])
          refine le_trans (hflat_le _ _ (M_brA * K_j1) fun u _ => ?_)
            (Nat.mul_le_mul_right _ (hbrPrev i))
          refine le_trans (hflat_le _ _ K_j1 fun uA _ => ?_)
            (Nat.mul_le_mul_right _ (runA u).choose_spec.choose_spec.1)
          refine le_trans (hflat_le _ _ (B1 * (M_brB * K_j2)) fun j₁ _ => ?_)
            (by simp only [allPos, List.length_finRange, K_j1, le_refl])
          refine le_trans (hflat_le _ _ (M_brB * K_j2) fun v₁ _ => ?_)
            (Nat.mul_le_mul_right _ (hbrPrev j₁))
          refine le_trans (hflat_le _ _ K_j2 fun vB₁ _ => ?_)
            (Nat.mul_le_mul_right _ (runB v₁).choose_spec.choose_spec.1)
          refine le_trans (hflat_le _ _ (B1 * M_brB) fun j₂ _ => ?_)
            (by simp only [allPos, List.length_finRange, K_j2, le_refl])
          refine le_trans (hflat_le _ _ M_brB fun v₂ _ => ?_)
            (Nat.mul_le_mul_right _ (hbrPrev j₂))
          simpa [brB] using (runB v₂).choose_spec.choose_spec.1
        have heq : K_i = (C_br * C_br * C_br * M_brA * M_brB * M_brB) *
            (n + 1) ^ (3 * E_br + 3) := by
          dsimp only [K_i, K_j1, K_j2, B1]
          rw [show 3 * E_br + 3 = (E_br + E_br + E_br) + 3 by omega, pow_add, pow_add, pow_add]
          ring
        rw [heq] at hSD1
        exact le_trans hSD1 (Nat.mul_le_mul_left _
          (hpow_mono (le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _)))))
      have hpC : allTstC.length ≤ ((C_br + C_br * C_br) * M_tstC) * (n + 1) ^ E_tst' := by
        have hC1 : allTstC.length ≤
            (n + 1) * (((C_br + C_br * C_br) * (n + 1) ^ E_br') * M_tstC) := by
          dsimp only [allTstC]
          refine le_trans (hflat_le _ _ (((C_br + C_br * C_br) * (n + 1) ^ E_br') * M_tstC)
            fun i _ => ?_) (by simp [allPos])
          refine le_trans (hflat_le _ _ M_tstC fun z _ => by
            simpa [tstC] using (runC z).choose_spec.choose_spec.2.1) ?_
          exact Nat.mul_le_mul_right _ (hpair_len i)
        have heq : (n + 1) * (((C_br + C_br * C_br) * (n + 1) ^ E_br') * M_tstC) =
            ((C_br + C_br * C_br) * M_tstC) * (n + 1) ^ (2 * E_br + 2) := by
          dsimp [E_br']
          rw [show 2 * E_br + 2 = (2 * E_br + 1) + 1 by omega, pow_succ]
          ring
        rw [heq] at hC1
        exact le_trans hC1 (Nat.mul_le_mul_left _
          (hpow_mono (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _)))))
      have htot : C_tst * (n + 1) ^ E_tst' + (C_br * M_tstA) * (n + 1) ^ E_tst' +
          (C_br * M_tstB) * (n + 1) ^ E_tst' +
          (C_br * C_br * C_br * M_brA * M_brB * M_brB) * (n + 1) ^ E_tst' +
          ((C_br + C_br * C_br) * M_tstC) * (n + 1) ^ E_tst' =
          C_tst' * (n + 1) ^ E_tst' := by dsimp [C_tst']; ring
      omega
    refine ⟨candsNew, testsNew, hcandsNew_len, htestsNew_len, ?_⟩
    rintro ⟨layers₁, tok₁, pe₁, acc₁⟩ ⟨layers₂, tok₂, pe₂, acc₂⟩ hst₁ hst₂ w₁ w₂ htok₁ htok₂
      hws₁ hws₂ hss x i
    cases layers₁ with
    | nil => simp [LayerStack.skel] at hst₁
    | snoc prev₁ lay₁ m₁ =>
      cases layers₂ with
      | nil => simp [LayerStack.skel] at hst₂
      | snoc prev₂ lay₂ m₂ =>
        simp only [LayerStack.skel, StackSkel.snoc.injEq] at hst₁ hst₂
        obtain ⟨rfl, hprev₁, hlay₁⟩ := hst₁
        obtain ⟨rfl, hprev₂, hlay₂⟩ := hst₂
        have hprev₁' : prev₁.skel = prevSk := by cases hprev₁; rfl
        have hprev₂' : prev₂.skel = prevSk := by cases hprev₂; rfl
        have hlay₁' : LayerSkel.mk m₁ lay₁.A.skel lay₁.B.skel lay₁.C.skel = LSk := by
          cases hlay₁; rfl
        have hlay₂' : LayerSkel.mk m₂ lay₂.A.skel lay₂.B.skel lay₂.C.skel = LSk := by
          cases hlay₂; rfl
        have hm₁ : m₁ = LSk.mode := congrArg LayerSkel.mode hlay₁'
        have hm₂ : m₂ = LSk.mode := congrArg LayerSkel.mode hlay₂'
        have hA₁ : lay₁.A.skel = LSk.A := congrArg LayerSkel.A hlay₁'
        have hA₂ : lay₂.A.skel = LSk.A := congrArg LayerSkel.A hlay₂'
        have hB₁ : lay₁.B.skel = LSk.B := congrArg LayerSkel.B hlay₁'
        have hB₂ : lay₂.B.skel = LSk.B := congrArg LayerSkel.B hlay₂'
        have hC₁ : lay₁.C.skel = LSk.C := congrArg LayerSkel.C hlay₁'
        have hC₂ : lay₂.C.skel = LSk.C := congrArg LayerSkel.C hlay₂'
        have hws₁_prev : ∀ k, w₁ (off_prev k) = prev₁.extractWeights (hprev₁' ▸ k) := by
          intro k
          have h1 := hws₁ (Fin.castAdd LSk.weightCount k)
          subst hprev₁'; subst hlay₁'
          simpa [off_prev, LayerStack.extractWeights] using h1
        have hws₂_prev : ∀ k, w₂ (off_prev k) = prev₂.extractWeights (hprev₂' ▸ k) := by
          intro k
          have h2 := hws₂ (Fin.castAdd LSk.weightCount k)
          subst hprev₂'; subst hlay₂'
          simpa [off_prev, LayerStack.extractWeights] using h2
        have hws₁_A : ∀ k, w₁ (off_A k) = lay₁.A.extractWeights (hA₁ ▸ k) := by
          intro k
          have h1 := hws₁ (Fin.natAdd prevSk.weightCount
            (Fin.castAdd (LSk.B.weightCount + LSk.C.weightCount) k))
          subst hprev₁'; subst hlay₁'
          simpa [off_A, LayerStack.extractWeights] using h1
        have hws₂_A : ∀ k, w₂ (off_A k) = lay₂.A.extractWeights (hA₂ ▸ k) := by
          intro k
          have h2 := hws₂ (Fin.natAdd prevSk.weightCount
            (Fin.castAdd (LSk.B.weightCount + LSk.C.weightCount) k))
          subst hprev₂'; subst hlay₂'
          simpa [off_A, LayerStack.extractWeights] using h2
        have hws₁_B : ∀ k, w₁ (off_B k) = lay₁.B.extractWeights (hB₁ ▸ k) := by
          intro k
          have h1 := hws₁ (Fin.natAdd prevSk.weightCount
            (Fin.natAdd LSk.A.weightCount (Fin.castAdd LSk.C.weightCount k)))
          subst hprev₁'; subst hlay₁'
          simpa [off_B, LayerStack.extractWeights] using h1
        have hws₂_B : ∀ k, w₂ (off_B k) = lay₂.B.extractWeights (hB₂ ▸ k) := by
          intro k
          have h2 := hws₂ (Fin.natAdd prevSk.weightCount
            (Fin.natAdd LSk.A.weightCount (Fin.castAdd LSk.C.weightCount k)))
          subst hprev₂'; subst hlay₂'
          simpa [off_B, LayerStack.extractWeights] using h2
        have hws₁_C : ∀ k, w₁ (off_C k) = lay₁.C.extractWeights (hC₁ ▸ k) := by
          intro k
          have h1 := hws₁ (Fin.natAdd prevSk.weightCount
            (Fin.natAdd LSk.A.weightCount (Fin.natAdd LSk.B.weightCount k)))
          subst hprev₁'; subst hlay₁'
          simpa [off_C, LayerStack.extractWeights] using h1
        have hws₂_C : ∀ k, w₂ (off_C k) = lay₂.C.extractWeights (hC₂ ▸ k) := by
          intro k
          have h2 := hws₂ (Fin.natAdd prevSk.weightCount
            (Fin.natAdd LSk.A.weightCount (Fin.natAdd LSk.B.weightCount k)))
          subst hprev₂'; subst hlay₂'
          simpa [off_C, LayerStack.extractWeights] using h2
        let T₁ : Transformer Bool d _ := ⟨prev₁.snoc lay₁ m₁, tok₁, pe₁, acc₁⟩
        let T₂ : Transformer Bool d _ := ⟨prev₂.snoc lay₂ m₂, tok₂, pe₂, acc₂⟩
        let T₁' : Transformer Bool d _ := ⟨prev₁, tok₁, pe₁, 0⟩
        let T₂' : Transformer Bool d _ := ⟨prev₂, tok₂, pe₂, 0⟩
        have hss_prev : SameSigns tstPrev w₁ w₂ (T₁.extractPE n) (T₂.extractPE n) := by
          intro q hq
          have hq' : liftD_prev q ∈ testsNew := by
            simp only [testsNew, List.mem_append, List.mem_map]
            left; left; left; left; exact ⟨q, hq, rfl⟩
          have := hss _ hq'
          simpa [liftD_prev, evalScorePoly_lift, evalScorePoly_neg] using this
        have hprevMatch : ∀ k : Fin (n + 1), ∃ u ∈ candsPrev k,
            (∀ c, prev₁.eval uhaLeft (inputSeqOfBitString T₁.tokenEm T₁.pe x) k c =
              evalVecPoly w₁ (T₁.extractPE n) (u c)) ∧
            (∀ c, prev₂.eval uhaLeft (inputSeqOfBitString T₂.tokenEm T₂.pe x) k c =
              evalVecPoly w₂ (T₂.extractPE n) (u c)) :=
          fun k => hspecPrev T₁' T₂' hprev₁' hprev₂' w₁ w₂ htok₁ htok₂ hws₁_prev hws₂_prev
            hss_prev x k
        choose uPrev huPrev_mem huPrev₁ huPrev₂ using hprevMatch
        have hss_Ai : SameSigns (tstA (uPrev i)) w₁ w₂ (T₁.extractPE n) (T₂.extractPE n) := by
          intro q hq
          have hq' : liftD_A q ∈ testsNew := by
            simp only [testsNew, List.mem_append]
            left; left; left; right
            exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
              List.mem_flatMap.mpr ⟨uPrev i, huPrev_mem i, List.mem_map.mpr ⟨q, hq, rfl⟩⟩⟩
          have := hss _ hq'
          simpa [liftD_A, evalScorePoly_lift, evalScorePoly_neg] using this
        obtain ⟨uA, huA_mem, huA₁, huA₂⟩ := (runA (uPrev i)).choose_spec.choose_spec.2.2
          lay₁.A lay₂.A hA₁ hA₂ w₁ w₂ (T₁.extractPE n) (T₂.extractPE n) hws₁_A hws₂_A hss_Ai
        have hBMatch : ∀ j : Fin (n + 1), ∃ vB ∈ brB (uPrev j),
            (∀ c, lay₁.B.eval (fun r' => evalVecPoly w₁ (T₁.extractPE n) (uPrev j r')) c =
              evalVecPoly w₁ (T₁.extractPE n) (vB c)) ∧
            (∀ c, lay₂.B.eval (fun r' => evalVecPoly w₂ (T₂.extractPE n) (uPrev j r')) c =
              evalVecPoly w₂ (T₂.extractPE n) (vB c)) := by
          intro j
          have hss_Bj : SameSigns (tstB (uPrev j)) w₁ w₂ (T₁.extractPE n) (T₂.extractPE n) := by
            intro q hq
            have hq' : liftD_B q ∈ testsNew := by
              simp only [testsNew, List.mem_append]
              left; left; right
              exact List.mem_flatMap.mpr ⟨j, List.mem_finRange _,
                List.mem_flatMap.mpr ⟨uPrev j, huPrev_mem j, List.mem_map.mpr ⟨q, hq, rfl⟩⟩⟩
            have := hss _ hq'
            simpa [liftD_B, evalScorePoly_lift, evalScorePoly_neg] using this
          exact (runB (uPrev j)).choose_spec.choose_spec.2.2
            lay₁.B lay₂.B hB₁ hB₂ w₁ w₂ (T₁.extractPE n) (T₂.extractPE n) hws₁_B hws₂_B hss_Bj
        choose vB hvB_mem hvB₁ hvB₂ using hBMatch
        set p₁ := prev₁.eval uhaLeft (inputSeqOfBitString T₁.tokenEm T₁.pe x)
        set p₂ := prev₂.eval uhaLeft (inputSeqOfBitString T₂.tokenEm T₂.pe x)
        have hsc₁_eq : ∀ j : Fin (n + 1),
            lay₁.score (p₁ i) (p₁ j) = evalScorePoly w₁ (T₁.extractPE n) (dotAB uA (vB j)) := by
          intro j
          have hp₁i : p₁ i = fun c => evalVecPoly w₁ (T₁.extractPE n) (uPrev i c) :=
            funext (huPrev₁ i)
          have hp₁j : p₁ j = fun c => evalVecPoly w₁ (T₁.extractPE n) (uPrev j c) :=
            funext (huPrev₁ j)
          simp only [AttentionLayer.score_eq_dot, dot_eq_sum, hp₁i, hp₁j, huA₁, hvB₁, dotAB,
            liftD_AB, evalScorePoly_lift, evalScorePoly_sum, evalScorePoly_mul]
        have hsc₂_eq : ∀ j : Fin (n + 1),
            lay₂.score (p₂ i) (p₂ j) = evalScorePoly w₂ (T₂.extractPE n) (dotAB uA (vB j)) := by
          intro j
          have hp₂i : p₂ i = fun c => evalVecPoly w₂ (T₂.extractPE n) (uPrev i c) :=
            funext (huPrev₂ i)
          have hp₂j : p₂ j = fun c => evalVecPoly w₂ (T₂.extractPE n) (uPrev j c) :=
            funext (huPrev₂ j)
          simp only [AttentionLayer.score_eq_dot, dot_eq_sum, hp₂i, hp₂j, huA₂, hvB₂, dotAB,
            liftD_AB, evalScorePoly_lift, evalScorePoly_sum, evalScorePoly_mul]
        have hsc_le_iff : ∀ j₁ j₂ : Fin (n + 1),
            lay₁.score (p₁ i) (p₁ j₁) ≤ lay₁.score (p₁ i) (p₁ j₂) ↔
              lay₂.score (p₂ i) (p₂ j₁) ≤ lay₂.score (p₂ i) (p₂ j₂) := by
          intro j₁ j₂
          have hq_mem : dotAB uA (vB j₂) - dotAB uA (vB j₁) ∈ testsNew := by
            simp only [testsNew, List.mem_append]
            left; right
            refine List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
              List.mem_flatMap.mpr ⟨uPrev i, huPrev_mem i,
              List.mem_flatMap.mpr ⟨uA, huA_mem,
              List.mem_flatMap.mpr ⟨j₂, List.mem_finRange _,
              List.mem_flatMap.mpr ⟨uPrev j₂, huPrev_mem j₂,
              List.mem_flatMap.mpr ⟨vB j₂, hvB_mem j₂,
              List.mem_flatMap.mpr ⟨j₁, List.mem_finRange _,
              List.mem_flatMap.mpr ⟨uPrev j₁, huPrev_mem j₁,
              List.mem_map.mpr ⟨vB j₁, hvB_mem j₁, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩
          have hnn := hss.nonneg_iff hq_mem
          rw [evalScorePoly_sub, evalScorePoly_sub, ← hsc₁_eq, ← hsc₁_eq,
            ← hsc₂_eq, ← hsc₂_eq] at hnn
          constructor
          · intro h
            have h2 := hnn.mp (sub_nonneg.mpr h)
            exact sub_nonneg.mp h2
          · intro h
            have h1 := hnn.mpr (sub_nonneg.mpr h)
            exact sub_nonneg.mp h1
        have hsc_lt_iff : ∀ j₁ j₂ : Fin (n + 1),
            lay₁.score (p₁ i) (p₁ j₁) < lay₁.score (p₁ i) (p₁ j₂) ↔
              lay₂.score (p₂ i) (p₂ j₁) < lay₂.score (p₂ i) (p₂ j₂) := by
          intro j₁ j₂
          rw [← not_le, ← not_le, hsc_le_iff]
        have hz_exists : ∃ z ∈ pairInputs i,
            (lay₁.eval uhaLeft m₁ p₁ i =
              lay₁.C.eval (fun c => evalVecPoly w₁ (T₁.extractPE n) (z c))) ∧
            (lay₂.eval uhaLeft m₂ p₂ i =
              lay₂.C.eval (fun c => evalVecPoly w₂ (T₂.extractPE n) (z c))) := by
          rw [hm₁, hm₂]
          cases LSk.mode with
          | unmasked =>
            obtain ⟨j₀, ⟨hm, hl⟩, _⟩ := existsUnique_leftmost_max (Nat.succ_pos n)
              (fun j => lay₁.score (p₁ i) (p₁ j))
            have hm₂' : ∀ j, lay₂.score (p₂ i) (p₂ j) ≤ lay₂.score (p₂ i) (p₂ j₀) :=
              fun j => (hsc_le_iff j j₀).mp (hm j)
            have hl₂' : ∀ j, j < j₀ → lay₂.score (p₂ i) (p₂ j) < lay₂.score (p₂ i) (p₂ j₀) :=
              fun j hj => (hsc_lt_iff j j₀).mp (hl j hj)
            refine ⟨Fin.addCases (uPrev i) (uPrev j₀), ?_, ?_, ?_⟩
            · simp only [pairInputs, List.mem_append]
              right
              exact List.mem_flatMap.mpr ⟨uPrev i, huPrev_mem i,
                List.mem_flatMap.mpr ⟨j₀, List.mem_finRange _,
                  List.mem_map.mpr ⟨uPrev j₀, huPrev_mem j₀, rfl⟩⟩⟩
            · simp only [AttentionLayer.eval_unmasked]
              rw [sum_uhaLeft_smul _ p₁ j₀ hm hl]
              congr 1; funext c
              refine Fin.addCases
                (fun c₁ => by simp only [appendVec, Fin.addCases_left]; exact huPrev₁ i c₁)
                (fun c₂ => by simp only [appendVec, Fin.addCases_right]; exact huPrev₁ j₀ c₂) c
            · simp only [AttentionLayer.eval_unmasked]
              rw [sum_uhaLeft_smul _ p₂ j₀ hm₂' hl₂']
              congr 1; funext c
              refine Fin.addCases
                (fun c₁ => by simp only [appendVec, Fin.addCases_left]; exact huPrev₂ i c₁)
                (fun c₂ => by simp only [appendVec, Fin.addCases_right]; exact huPrev₂ j₀ c₂) c
          | futureMasked =>
            by_cases hi0 : i.val = 0
            · refine ⟨Fin.addCases (uPrev i) (fun _ => 0), ?_, ?_, ?_⟩
              · simp only [pairInputs, List.mem_append]
                left
                exact List.mem_map.mpr ⟨uPrev i, huPrev_mem i, rfl⟩
              · simp only [AttentionLayer.eval_futureMasked]
                congr 1; funext c
                refine Fin.addCases (fun c₁ => by simp [appendVec, huPrev₁ i])
                  (fun c₂ => by
                    simp only [appendVec, Fin.addCases_right, evalVecPoly_zero]
                    exact Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)) c
              · simp only [AttentionLayer.eval_futureMasked]
                congr 1; funext c
                refine Fin.addCases (fun c₁ => by simp [appendVec, huPrev₂ i])
                  (fun c₂ => by
                    simp only [appendVec, Fin.addCases_right, evalVecPoly_zero]
                    exact Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)) c
            · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
              obtain ⟨j₀, ⟨hm, hl⟩, _⟩ := existsUnique_leftmost_max hipos
                (fun j : Fin i.val => lay₁.score (p₁ i) (p₁ ⟨j.val, j.isLt.trans i.isLt⟩))
              let jStar : Fin (n + 1) := ⟨j₀.val, j₀.isLt.trans i.isLt⟩
              have hm₂' : ∀ j : Fin i.val,
                  lay₂.score (p₂ i) (p₂ ⟨j.val, j.isLt.trans i.isLt⟩) ≤
                    lay₂.score (p₂ i) (p₂ ⟨j₀.val, j₀.isLt.trans i.isLt⟩) :=
                fun j => (hsc_le_iff ⟨j.val, j.isLt.trans i.isLt⟩ jStar).mp (hm j)
              have hl₂' : ∀ j : Fin i.val, j < j₀ →
                  lay₂.score (p₂ i) (p₂ ⟨j.val, j.isLt.trans i.isLt⟩) <
                    lay₂.score (p₂ i) (p₂ ⟨j₀.val, j₀.isLt.trans i.isLt⟩) :=
                fun j hj => (hsc_lt_iff ⟨j.val, j.isLt.trans i.isLt⟩ jStar).mp (hl j hj)
              refine ⟨Fin.addCases (uPrev i) (uPrev jStar), ?_, ?_, ?_⟩
              · simp only [pairInputs, List.mem_append]
                right
                exact List.mem_flatMap.mpr ⟨uPrev i, huPrev_mem i,
                  List.mem_flatMap.mpr ⟨jStar, List.mem_finRange _,
                    List.mem_map.mpr ⟨uPrev jStar, huPrev_mem jStar, rfl⟩⟩⟩
              · simp only [AttentionLayer.eval_futureMasked]
                rw [sum_uhaLeft_smul _ (fun j : Fin i.val => p₁ ⟨j.val, j.isLt.trans i.isLt⟩)
                  j₀ hm hl]
                congr 1; funext c
                refine Fin.addCases
                  (fun c₁ => by simp only [appendVec, Fin.addCases_left]; exact huPrev₁ i c₁)
                  (fun c₂ => by simp only [appendVec, Fin.addCases_right]; exact huPrev₁ jStar c₂) c
              · simp only [AttentionLayer.eval_futureMasked]
                rw [sum_uhaLeft_smul _ (fun j : Fin i.val => p₂ ⟨j.val, j.isLt.trans i.isLt⟩)
                  j₀ hm₂' hl₂']
                congr 1; funext c
                refine Fin.addCases
                  (fun c₁ => by simp only [appendVec, Fin.addCases_left]; exact huPrev₂ i c₁)
                  (fun c₂ => by simp only [appendVec, Fin.addCases_right]; exact huPrev₂ jStar c₂) c
        obtain ⟨z, hz_mem, hz₁, hz₂⟩ := hz_exists
        have hss_Cz : SameSigns (tstC z) w₁ w₂ (T₁.extractPE n) (T₂.extractPE n) := by
          intro q hq
          have hq' : liftD_C q ∈ testsNew := by
            simp only [testsNew, List.mem_append]
            right
            exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
              List.mem_flatMap.mpr ⟨z, hz_mem, List.mem_map.mpr ⟨q, hq, rfl⟩⟩⟩
          have := hss _ hq'
          simpa [liftD_C, evalScorePoly_lift, evalScorePoly_neg] using this
        obtain ⟨out, hout_mem, hout₁, hout₂⟩ := (runC z).choose_spec.choose_spec.2.2
          lay₁.C lay₂.C hC₁ hC₂ w₁ w₂ (T₁.extractPE n) (T₂.extractPE n) hws₁_C hws₂_C hss_Cz
        refine ⟨fun c => liftVec_C (out c),
          List.mem_flatMap.mpr ⟨z, hz_mem, List.mem_map.mpr ⟨out, hout_mem, rfl⟩⟩, ?_, ?_⟩
        · intro c
          rw [LayerStack.eval_snoc, hz₁, hout₁ c]
          simp only [liftVec_C, evalVecPoly_lift]; rfl
        · intro c
          rw [LayerStack.eval_snoc, hz₂, hout₂ c]
          simp only [liftVec_C, evalVecPoly_lift]; rfl

theorem Transformer.skel_d {d s : ℕ} (T : Transformer Bool d s) : T.skel.d = d := rfl

theorem Transformer.skel_s {d s : ℕ} (T : Transformer Bool d s) : T.skel.s = s := rfl

theorem Transformer.skel_stack {d s : ℕ} (T : Transformer Bool d s) :
    T.skel.stack = T.layers.skel := rfl

theorem Transformer.extractWeights_eq {d s : ℕ} (T : Transformer Bool d s) :
    T.extractWeights =
      appendVec
        (appendVec (T.tokenEm (some true)) (appendVec (T.tokenEm (some false)) (T.tokenEm none)))
        (appendVec T.layers.extractWeights T.acceptVec) := rfl

theorem evalScorePoly_eq_sum {W P D : ℕ} (w : Fin W → ℝ) (p : Fin P → ℝ)
    (f : ScorePoly W P D) :
    evalScorePoly w p f = ∑ m : ScoreMonom W P D, f m * evalScoreMonom w p m := rfl

end Papers.arxiv_2509_24024
