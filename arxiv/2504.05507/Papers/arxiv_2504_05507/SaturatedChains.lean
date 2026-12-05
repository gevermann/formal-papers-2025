module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dale R. Worley, "On the structure of
   modular lattices -- Axioms for gluing", arXiv:2504.05507 (v1),
   https://arxiv.org/abs/2504.05507v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05507.PartialMaps
public import Mathlib.Order.RelSeries

import Mathlib.Order.OrderIsoNat

/-!
# Saturated Chains and Cover-Map Evaluation

This module formalizes finite saturated chains (`SatChain`) and the evaluation of cover-indexed
partial bijections along saturated chains from Section 4 of Dale R. Worley's *On the structure of
modular lattices -- Axioms for gluing* (`arXiv:2504.05507v1`):

- **Saturated chains (`SatChain`)**: finite covering chains `x₀ ⋖ x₁ ⋖ ⋯ ⋖ xₙ`, one-step chains
  `satChainOfCovBy`, triviality of equal-endpoint chains (`eq_singleton_of_head_eq_last`),
  existence in finite intervals (`exists_satChain_of_le`, `IsLffc.exists_satChain_of_le`), and
  order-dual reversal (`SatChain.dual`).
- **Chain evaluation (`chainEval`, `chainEvalBetween`)**: composition along saturated chains,
  singleton/cons/snoc/smash laws, prefix-suffix factorization (`chainEval_take_trans_drop`),
  order-dual transport (`chainEval_dual`), and preservation of `IsPartialLatticeIso`.

## Main declarations

- `Papers.arxiv_2504_05507.SatChain`, `Papers.arxiv_2504_05507.pequivCast`,
  `Papers.arxiv_2504_05507.satChainOfCovBy`, `Papers.arxiv_2504_05507.chainEval`,
  `Papers.arxiv_2504_05507.chainEvalBetween`
- `Papers.arxiv_2504_05507.chainEval_take_trans_drop`,
  `Papers.arxiv_2504_05507.eq_singleton_of_head_eq_last`,
  `Papers.arxiv_2504_05507.chainEvalBetween_eq_refl_of_eq`
- `Papers.arxiv_2504_05507.IsLffc.exists_satChain_of_le`,
  `Papers.arxiv_2504_05507.chainEval_dual`,
  `Papers.arxiv_2504_05507.isPartialLatticeIso_chainEval`

## Source correspondence

- `glue-axioms.v1.tex` (`arXiv:2504.05507v1`):
  - Section 4 (lines 587--596): `SatChain`, `chainEval`, `chainEvalBetween`
  - Section 4: `chainEval_take_trans_drop`,
    `chainEvalBetween_take_trans_drop`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_05507

universe u v w

/-- A saturated chain in a preorder `S` is a finite sequence `x₀ ⋖ x₁ ⋖ ⋯ ⋖ xₙ` of covering
steps, represented as `RelSeries {(x, y) : S × S | x ⋖ y}`. -/
abbrev SatChain (S : Type*) [Preorder S] : Type _ := RelSeries {(x, y) : S × S | x ⋖ y}

private theorem head_singleton_sat {S : Type*} [Preorder S] (x : S) :
    (RelSeries.singleton {(a, b) : S × S | a ⋖ b} x).head = x := RelSeries.head_singleton x
private theorem last_singleton_sat {S : Type*} [Preorder S] (x : S) :
    (RelSeries.singleton {(a, b) : S × S | a ⋖ b} x).last = x := RelSeries.last_singleton x

/-- Transport a partial bijection `A ≃. B` along type equalities `A = A'` and `B = B'`. -/
@[expose] def pequivCast {A A' : Type u} {B B' : Type v} (hA : A = A') (hB : B = B')
    (f : A ≃. B) : A' ≃. B' := hA ▸ hB ▸ f

@[simp] theorem pequivCast_rfl {A : Type u} {B : Type v} (f : A ≃. B) :
    pequivCast rfl rfl f = f := rfl
@[simp] theorem pequivCast_pequivCast {A₁ A₂ A₃ : Type u} {B₁ B₂ B₃ : Type v}
    (hA₁ : A₁ = A₂) (hA₂ : A₂ = A₃) (hB₁ : B₁ = B₂) (hB₂ : B₂ = B₃) (f : A₁ ≃. B₁) :
    pequivCast hA₂ hB₂ (pequivCast hA₁ hB₁ f) =
      pequivCast (hA₁.trans hA₂) (hB₁.trans hB₂) f := by subst hA₁ hA₂ hB₁ hB₂; rfl
@[simp] theorem pequivCast_trans {A A' : Type u} {B B' : Type v} {C C' : Type w}
    (hA : A = A') (hB : B = B') (hC : C = C') (f : A ≃. B) (g : B ≃. C) :
    (pequivCast hA hB f).trans (pequivCast hB hC g) = pequivCast hA hC (f.trans g) := by
  subst hA hB hC; rfl
@[simp] theorem pequivCast_refl {A A' : Type u} (hA : A = A') :
    pequivCast hA hA (PEquiv.refl A) = PEquiv.refl A' := by subst hA; rfl
@[simp] theorem pequivCast_symm {A A' : Type u} {B B' : Type v}
    (hA : A = A') (hB : B = B') (f : A ≃. B) :
    (pequivCast hA hB f).symm = pequivCast hB hA f.symm := by subst hA hB; rfl
@[simp] theorem pequivCast_bot {A A' : Type u} {B B' : Type v} (hA : A = A') (hB : B = B') :
    pequivCast hA hB (⊥ : A ≃. B) = (⊥ : A' ≃. B') := by subst hA hB; rfl
@[simp] theorem pequivCast_eq_bot_iff {A A' : Type u} {B B' : Type v}
    (hA : A = A') (hB : B = B') (f : A ≃. B) :
    pequivCast hA hB f = ⊥ ↔ f = ⊥ := by subst hA hB; rfl
@[simp] theorem pequivDual_pequivCast {A A' : Type u} {B B' : Type v}
    (hA : A = A') (hB : B = B') (f : A ≃. B) :
    pequivDual (pequivCast hA hB f) =
      pequivCast (congrArg OrderDual hB) (congrArg OrderDual hA) (pequivDual f) := by
  subst hA hB; rfl

private theorem pequivCast_injective {A A' : Type u} {B B' : Type v}
    (hA : A = A') (hB : B = B') {f g : A ≃. B}
    (h : pequivCast hA hB f = pequivCast hA hB g) : f = g := by subst hA hB; exact h
private theorem step_pequivCast {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y))
    {a₁ b₁ a₂ b₂ : S} (ha : a₁ = a₂) (hb : b₁ = b₂) (h₁ : a₁ ⋖ b₁) (h₂ : a₂ ⋖ b₂) :
    pequivCast (congrArg L ha) (congrArg L hb) (ω h₁) = ω h₂ := by subst ha hb; rfl
private theorem step_pequivCast_full {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) {a₁ b₁ a₂ b₂ a' b' : S}
    (h₁ : a₁ ⋖ b₁) (h₂ : a₂ ⋖ b₂) (ha₁ : a₁ = a') (ha₂ : a₂ = a')
    (hb₁ : b₁ = b') (hb₂ : b₂ = b') :
    pequivCast (congrArg L ha₁) (congrArg L hb₁) (ω h₁) =
      pequivCast (congrArg L ha₂) (congrArg L hb₂) (ω h₂) := by subst ha₁ ha₂ hb₁ hb₂; rfl
private theorem pequivCast_trans_congrArg {S : Type*} {L : S → Type v}
    {a a' b b' c c' : S} (ha : a = a') (hb₁ hb₂ : b = b') (hc : c = c')
    (f : L a ≃. L b) (g : L b ≃. L c) :
    (pequivCast (congrArg L ha) (congrArg L hb₁) f).trans
        (pequivCast (congrArg L hb₂) (congrArg L hc) g) =
      pequivCast (congrArg L ha) (congrArg L hc) (f.trans g) := by subst ha hb₁ hc; rfl

private def chainEvalPrefix {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (s : SatChain S) :
    ∀ (k : ℕ) (hk : k ≤ s.length),
      L (s ⟨0, Nat.zero_lt_succ s.length⟩) ≃. L (s ⟨k, Nat.lt_succ_of_le hk⟩)
  | 0, _ => PEquiv.refl (L (s ⟨0, Nat.zero_lt_succ s.length⟩))
  | k + 1, hk => (chainEvalPrefix ω s k (Nat.le_of_succ_le hk)).trans (ω (s.step ⟨k, hk⟩))

/-- Evaluate cover partial bijections `ω` along `s : SatChain S`. -/
def chainEval {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (s : SatChain S) : L s.head ≃. L s.last :=
  chainEvalPrefix ω s s.length le_rfl

/-- Evaluate cover partial bijections `ω` along `s : SatChain S` with endpoint equalities. -/
def chainEvalBetween {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (s : SatChain S)
    {a b : S} (ha : s.head = a) (hb : s.last = b) : L a ≃. L b :=
  pequivCast (congrArg L ha) (congrArg L hb) (chainEval ω s)

@[simp] theorem chainEvalBetween_rfl {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (s : SatChain S) :
    chainEvalBetween ω s rfl rfl = chainEval ω s := by rfl

/-- `chainEvalBetween` is obtained from `chainEval` by transporting along endpoint equalities. -/
theorem chainEvalBetween_eq_pequivCast {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (s : SatChain S)
    {a b : S} (ha : s.head = a) (hb : s.last = b) :
    chainEvalBetween ω s ha hb =
      pequivCast (congrArg L ha) (congrArg L hb) (chainEval ω s) := by rfl

/-- Transporting `chainEvalBetween` along endpoint equalities updates the endpoint proofs. -/
theorem chainEvalBetween_congr_endpoints {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (s : SatChain S)
    {a₁ a₂ b₁ b₂ : S} (ha₁ : s.head = a₁) (hb₁ : s.last = b₁) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    pequivCast (congrArg L ha) (congrArg L hb) (chainEvalBetween ω s ha₁ hb₁) =
      chainEvalBetween ω s (ha₁.trans ha) (hb₁.trans hb) := by subst ha hb; rfl

/-- Equal saturated chains have equal `chainEvalBetween`. -/
theorem chainEvalBetween_congr_chain {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) {s t : SatChain S} (hst : s = t)
    {a b : S} (ha₁ : s.head = a) (hb₁ : s.last = b) (ha₂ : t.head = a) (hb₂ : t.last = b) :
    chainEvalBetween ω s ha₁ hb₁ = chainEvalBetween ω t ha₂ hb₂ := by subst hst; rfl

/-- Changing endpoint equality proofs does not change `chainEvalBetween`. -/
theorem chainEvalBetween_congr_proofs {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (s : SatChain S)
    {a b : S} (ha₁ ha₂ : s.head = a) (hb₁ hb₂ : s.last = b) :
    chainEvalBetween ω s ha₁ hb₁ = chainEvalBetween ω s ha₂ hb₂ := rfl

/-- Evaluating `ω` along a singleton saturated chain yields `PEquiv.refl`. -/
@[simp] theorem chainEval_singleton {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (x : S) :
    chainEval ω (RelSeries.singleton _ x) = PEquiv.refl (L x) := by rfl

/-- Evaluating `ω` via `chainEvalBetween` along a singleton chain yields `PEquiv.refl`. -/
theorem chainEvalBetween_singleton {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (x : S) :
    chainEvalBetween ω (RelSeries.singleton _ x) rfl rfl = PEquiv.refl (L x) := by rfl

/-- Evaluating `ω` via `chainEvalBetween` along `RelSeries.singleton _ x` yields `PEquiv.refl`. -/
@[simp] theorem chainEvalBetween_singleton_of_eq {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (x : S)
    (ha : (RelSeries.singleton {(a, b) : S × S | a ⋖ b} x).head = x)
    (hb : (RelSeries.singleton {(a, b) : S × S | a ⋖ b} x).last = x) :
    chainEvalBetween ω (RelSeries.singleton _ x) ha hb = PEquiv.refl (L x) := by
  rw [Subsingleton.elim ha (head_singleton_sat x), Subsingleton.elim hb (last_singleton_sat x)]; rfl

private theorem chainEvalPrefix_congr {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (s t : SatChain S) :
    ∀ (n : ℕ) (hs : n ≤ s.length) (ht : n ≤ t.length)
      (hfun : ∀ (j : ℕ) (hj : j ≤ n),
        s ⟨j, Nat.lt_succ_of_le (hj.trans hs)⟩ = t ⟨j, Nat.lt_succ_of_le (hj.trans ht)⟩),
      pequivCast (congrArg L (hfun 0 (Nat.zero_le n)))
          (congrArg L (hfun n le_rfl)) (chainEvalPrefix ω s n hs) = chainEvalPrefix ω t n ht
  | 0, _, _, hfun => pequivCast_refl (congrArg L (hfun 0 (Nat.zero_le 0)))
  | k + 1, hs, ht, hfun => by
    have ih := chainEvalPrefix_congr ω s t k (Nat.le_of_succ_le hs) (Nat.le_of_succ_le ht)
      (fun j hj ↦ hfun j (Nat.le_succ_of_le hj))
    have hstep := step_pequivCast ω
      (hfun k (Nat.le_succ k)) (hfun (k + 1) le_rfl) (s.step ⟨k, hs⟩) (t.step ⟨k, ht⟩)
    simp only [chainEvalPrefix]; rw [← ih, ← hstep, pequivCast_trans]

private theorem chainEvalBetween_eq_prefix_succ {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (t : SatChain S)
    {m : ℕ} (ht : t.length = m + 1) (hm : m < t.length) {a b : S} (ha : t.head = a)
    (hb : t.last = b) (ha₀ : t ⟨0, Nat.zero_lt_succ t.length⟩ = a)
    (hb₀ : t (⟨m, hm⟩ : Fin t.length).succ = b) :
    chainEvalBetween ω t ha hb =
      pequivCast (congrArg L ha₀) (congrArg L hb₀)
        ((chainEvalPrefix ω t m (Nat.le_of_lt hm)).trans (ω (t.step ⟨m, hm⟩))) := by
  obtain ⟨len, f, step⟩ := t; dsimp [chainEvalBetween, chainEval] at ht hm ha hb ha₀ hb₀ ⊢
  subst ht ha; cases hb; cases ha₀; cases hb₀; rfl

private theorem chainEval_cast {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (s : SatChain S) {a b : S}
    (ha : s ⟨0, Nat.zero_lt_succ s.length⟩ = a) (hb : s ⟨s.length, Nat.lt_succ_of_le le_rfl⟩ = b)
    (ha' : s.head = a) (hb' : s.last = b) :
    pequivCast (congrArg L ha) (congrArg L hb) (chainEvalPrefix ω s s.length le_rfl) =
      pequivCast (congrArg L ha') (congrArg L hb') (chainEval ω s) := by
  obtain ⟨len, f, step⟩ := s; dsimp [chainEval] at ha hb ha' hb' ⊢
  subst ha; cases hb; cases ha'; cases hb'; rfl

/-- Evaluating `ω` along `s.snoc x hx` composes `chainEval ω s` with `ω hx`. -/
theorem chainEval_snoc {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (s : SatChain S) {x : S} (hx : s.last ⋖ x) :
    chainEvalBetween ω (s.snoc x hx) (RelSeries.head_snoc s x hx)
        (RelSeries.last_snoc s x hx) =
      (chainEval ω s).trans (ω hx) := by
  have ht_len : (s.snoc x hx).length = s.length + 1 := RelSeries.snoc_length s x hx
  have ht_lt : s.length < (s.snoc x hx).length := ht_len ▸ Nat.lt_succ_self s.length
  have hs_le : s.length ≤ (s.snoc x hx).length := Nat.le_of_lt ht_lt
  have hfun : ∀ (j : ℕ) (hj : j ≤ s.length),
      s ⟨j, Nat.lt_succ_of_le hj⟩ = (s.snoc x hx) ⟨j, Nat.lt_succ_of_le (hj.trans hs_le)⟩ :=
    fun j hj ↦ (RelSeries.snoc_castSucc s x hx ⟨j, Nat.lt_succ_of_le hj⟩).symm
  have hhd₀ : s.head = (s.snoc x hx) ⟨0, Nat.zero_lt_succ (s.snoc x hx).length⟩ :=
    hfun 0 (Nat.zero_le _)
  have h1 : s.last = (s.snoc x hx) ⟨s.length, Nat.lt_succ_of_le hs_le⟩ :=
    (RelSeries.snoc_castSucc s x hx (Fin.last s.length)).symm
  have hprefix : pequivCast (congrArg L hhd₀) (congrArg L h1) (chainEval ω s) =
      chainEvalPrefix ω (s.snoc x hx) s.length hs_le :=
    (chainEval_cast ω s (hfun 0 (Nat.zero_le _)) (hfun s.length le_rfl) hhd₀ h1).symm.trans
      (chainEvalPrefix_congr ω s (s.snoc x hx) s.length le_rfl hs_le hfun)
  have h2 : x = (s.snoc x hx) (⟨s.length, ht_lt⟩ : Fin (s.snoc x hx).length).succ :=
    (RelSeries.last_snoc s x hx).symm
  have hlast_step := step_pequivCast ω h1 h2 hx ((s.snoc x hx).step ⟨s.length, ht_lt⟩)
  rw [chainEvalBetween_eq_prefix_succ ω (s.snoc x hx) ht_len ht_lt (RelSeries.head_snoc s x hx)
      (RelSeries.last_snoc s x hx) hhd₀.symm h2.symm,
    ← hprefix, ← hlast_step, pequivCast_trans_congrArg hhd₀ h1 h1 h2, pequivCast_pequivCast]
  simp

/-- Evaluating `ω` via `chainEvalBetween` along `s.snoc x hx` with arbitrary endpoint
equalities. -/
theorem chainEvalBetween_snoc {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (s : SatChain S) {x : S} (hx : s.last ⋖ x)
    {a b : S} (ha : (s.snoc x hx).head = a) (hb : (s.snoc x hx).last = b) :
    chainEvalBetween ω (s.snoc x hx) ha hb =
      (chainEvalBetween ω s ((RelSeries.head_snoc s x hx).symm.trans ha) rfl).trans
        (pequivCast rfl (congrArg L ((RelSeries.last_snoc s x hx).symm.trans hb)) (ω hx)) := by
  have ha' : s.head = a := (RelSeries.head_snoc s x hx).symm.trans ha
  have hb' : x = b := (RelSeries.last_snoc s x hx).symm.trans hb
  subst ha' hb'; exact chainEval_snoc ω s hx

/-- Evaluating `ω` via `chainEvalBetween` along `s.snoc x hx` with an explicit midpoint `mid`. -/
theorem chainEvalBetween_snoc_mid {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (s : SatChain S) {x : S} (hx : s.last ⋖ x)
    {a mid b : S} (ha : (s.snoc x hx).head = a) (hmid : s.last = mid)
    (hb : (s.snoc x hx).last = b) :
    chainEvalBetween ω (s.snoc x hx) ha hb =
      (chainEvalBetween ω s ((RelSeries.head_snoc s x hx).symm.trans ha) hmid).trans
        (pequivCast (congrArg L hmid)
          (congrArg L ((RelSeries.last_snoc s x hx).symm.trans hb)) (ω hx)) := by
  subst hmid; exact chainEvalBetween_snoc ω s hx ha hb

/-- Evaluating `ω` via `chainEvalBetween` along `s.cons x hx` with arbitrary endpoint
equalities. -/
theorem chainEvalBetween_cons {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (s : SatChain S) {x : S} (hx : x ⋖ s.head)
    {a b : S} (ha : (s.cons x hx).head = a) (hb : (s.cons x hx).last = b) :
    chainEvalBetween ω (s.cons x hx) ha hb =
      (pequivCast (congrArg L ((RelSeries.head_cons s x hx).symm.trans ha)) rfl (ω hx)).trans
        (chainEvalBetween ω s rfl ((RelSeries.last_cons s x hx).symm.trans hb)) := by
  induction s using RelSeries.inductionOn' generalizing x a b with
  | singleton y =>
    let s₀ : SatChain S := RelSeries.singleton {(u, v) : S × S | u ⋖ v} y
    have ha' : x = a := (RelSeries.head_cons _ x hx).symm.trans ha
    have hb' : y = b :=
      (last_singleton_sat y).symm.trans ((RelSeries.last_cons _ x hx).symm.trans hb)
    subst ha' hb'
    have hx_xy : x ⋖ y := head_singleton_sat y ▸ hx
    have hx' : (RelSeries.singleton {(u, v) : S × S | u ⋖ v} x).last ⋖ y :=
      (last_singleton_sat x).symm ▸ hx_xy
    have hcons : s₀.cons x hx = (RelSeries.singleton _ x).snoc y hx' :=
      RelSeries.toList_injective (by simp [s₀])
    have hsnoc := chainEvalBetween_snoc_mid ω (RelSeries.singleton _ x) hx'
      ((RelSeries.head_snoc _ y hx').trans (head_singleton_sat x))
      (last_singleton_sat x) (RelSeries.last_snoc _ y hx')
    rw [chainEvalBetween_singleton_of_eq, PEquiv.refl_trans,
      step_pequivCast ω (last_singleton_sat x) rfl hx' hx_xy] at hsnoc
    rw [chainEvalBetween_congr_chain ω hcons ha hb
      ((RelSeries.head_snoc _ y hx').trans (head_singleton_sat x))
      (RelSeries.last_snoc _ y hx'), hsnoc]
    have hsing : chainEvalBetween ω s₀ rfl ((RelSeries.last_cons s₀ x hx).symm.trans hb) =
        pequivCast (congrArg L (head_singleton_sat y).symm) (congrArg L rfl)
          (PEquiv.refl (L y)) := by
      have h2 := chainEvalBetween_congr_endpoints ω s₀
        (head_singleton_sat y) (last_singleton_sat y) (head_singleton_sat y).symm
        ((last_singleton_sat y).symm.trans ((RelSeries.last_cons s₀ x hx).symm.trans hb))
      rw [chainEvalBetween_singleton_of_eq, Subsingleton.elim
        ((last_singleton_sat y).symm.trans ((RelSeries.last_cons s₀ x hx).symm.trans hb)) rfl] at h2
      exact h2.symm
    rw [hsing, step_pequivCast_full ω hx hx_xy
        ((RelSeries.head_cons s₀ x hx).symm.trans ha) rfl rfl (head_singleton_sat y).symm,
      pequivCast_trans_congrArg rfl (head_singleton_sat y).symm (head_singleton_sat y).symm rfl,
      pequivCast_rfl, PEquiv.trans_refl]
  | snoc s y hy ih =>
    have hhd_snoc : (s.snoc y hy).head = s.head := RelSeries.head_snoc s y hy
    have hx' : x ⋖ s.head := hhd_snoc ▸ hx
    have hy' : (s.cons x hx').last ⋖ y := (RelSeries.last_cons s x hx').symm ▸ hy
    have hcons : (s.snoc y hy).cons x hx = (s.cons x hx').snoc y hy' :=
      RelSeries.toList_injective (by simp)
    have ha' : ((s.cons x hx').snoc y hy').head = a :=
      (RelSeries.head_snoc (s.cons x hx') y hy').trans ((RelSeries.head_cons s x hx').trans
        ((RelSeries.head_cons (s.snoc y hy) x hx).symm.trans ha))
    have hb' : ((s.cons x hx').snoc y hy').last = b :=
      (RelSeries.last_snoc (s.cons x hx') y hy').trans ((RelSeries.last_snoc s y hy).symm.trans
        ((RelSeries.last_cons (s.snoc y hy) x hx).symm.trans hb))
    rw [chainEvalBetween_congr_chain ω hcons ha hb ha' hb',
      chainEvalBetween_snoc_mid ω (s.cons x hx') hy' ha' (RelSeries.last_cons s x hx') hb',
      ih hx' ((RelSeries.head_snoc (s.cons x hx') y hy').symm.trans ha')
        (RelSeries.last_cons s x hx'),
      chainEvalBetween_snoc ω s hy rfl ((RelSeries.last_cons (s.snoc y hy) x hx).symm.trans hb),
      PEquiv.trans_assoc,
      step_pequivCast_full ω hy' hy (RelSeries.last_cons s x hx') rfl
        ((RelSeries.last_snoc (s.cons x hx') y hy').symm.trans hb')
        ((RelSeries.last_snoc s y hy).symm.trans
          ((RelSeries.last_cons (s.snoc y hy) x hx).symm.trans hb))]
    have h1 := chainEvalBetween_congr_endpoints ω s rfl rfl hhd_snoc.symm (rfl : s.last = s.last)
    rw [← PEquiv.trans_assoc, ← PEquiv.trans_assoc, ← h1]
    congr 1

/-- Evaluating `ω` via `chainEvalBetween` along `s.cons x hx` with an explicit midpoint `mid`. -/
theorem chainEvalBetween_cons_mid {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (s : SatChain S) {x a mid b : S}
    (hx : x ⋖ s.head) (ha : (s.cons x hx).head = a) (hmid : s.head = mid)
    (hb : (s.cons x hx).last = b) :
    chainEvalBetween ω (s.cons x hx) ha hb =
      (pequivCast (congrArg L ((RelSeries.head_cons s x hx).symm.trans ha))
        (congrArg L hmid) (ω hx)).trans
        (chainEvalBetween ω s hmid ((RelSeries.last_cons s x hx).symm.trans hb)) := by
  subst hmid; exact chainEvalBetween_cons ω s hx ha hb

/-- Evaluating `ω` along `s.cons x hx` composes `ω hx` with `chainEval ω s`. -/
theorem chainEval_cons {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (s : SatChain S) {x : S} (hx : x ⋖ s.head) :
    chainEvalBetween ω (s.cons x hx) (RelSeries.head_cons s x hx) (RelSeries.last_cons s x hx) =
      (ω hx).trans (chainEval ω s) := by
  simpa using chainEvalBetween_cons ω s hx (RelSeries.head_cons s x hx) (RelSeries.last_cons s x hx)

/-- One-step saturated chain associated to a covering relation `h : x ⋖ y`. -/
def satChainOfCovBy {S : Type*} [Preorder S] {x y : S} (h : x ⋖ y) : SatChain S :=
  (RelSeries.singleton _ y).cons x ((head_singleton_sat y).symm ▸ h)

/-- Head of `satChainOfCovBy h`. -/
@[simp] theorem head_satChainOfCovBy {S : Type*} [Preorder S] {x y : S} (h : x ⋖ y) :
    (satChainOfCovBy h).head = x := RelSeries.head_cons _ x _

/-- Last element of `satChainOfCovBy h`. -/
@[simp] theorem last_satChainOfCovBy {S : Type*} [Preorder S] {x y : S} (h : x ⋖ y) :
    (satChainOfCovBy h).last = y :=
  (RelSeries.last_cons _ x _).trans (last_singleton_sat y)

/-- Length of `satChainOfCovBy h`. -/
@[simp] theorem length_satChainOfCovBy {S : Type*} [Preorder S] {x y : S} (h : x ⋖ y) :
    (satChainOfCovBy h).length = 1 := RelSeries.cons_length _ x _

/-- Evaluating `ω` along the one-step chain `satChainOfCovBy h` recovers `ω h`. -/
@[simp] theorem chainEvalBetween_satChainOfCovBy {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) {x y : S} (h : x ⋖ y) :
    chainEvalBetween ω (satChainOfCovBy h)
        (head_satChainOfCovBy h) (last_satChainOfCovBy h) = ω h := by
  let h' : x ⋖ (RelSeries.singleton {(a, b) : S × S | a ⋖ b} y).head :=
    (head_singleton_sat y).symm ▸ h
  have hcons := chainEvalBetween_cons_mid ω (RelSeries.singleton _ y) h'
    (head_satChainOfCovBy h) (head_singleton_sat y) (last_satChainOfCovBy h)
  change chainEvalBetween ω ((RelSeries.singleton _ y).cons x h')
    (head_satChainOfCovBy h) (last_satChainOfCovBy h) = ω h
  rw [hcons, chainEvalBetween_singleton_of_eq, PEquiv.trans_refl]
  exact step_pequivCast ω (head_satChainOfCovBy h) (head_singleton_sat y) h' h

private theorem head_le_last_of_satChain {S : Type*} [Preorder S] (s : SatChain S) :
    s.head ≤ s.last := by
  induction s using RelSeries.inductionOn' with
  | singleton x => rw [RelSeries.head_singleton, RelSeries.last_singleton]
  | snoc s x hx ih => rw [RelSeries.head_snoc, RelSeries.last_snoc]; exact ih.trans hx.le

/-- Any saturated chain with strictly ordered endpoints `s.head < s.last` has positive length. -/
theorem length_pos_of_lt {S : Type*} [PartialOrder S] (s : SatChain S) (hlt : s.head < s.last) :
    0 < s.length := by
  rcases Nat.eq_zero_or_pos s.length with h0 | hpos
  · exact absurd (congrArg s (show Fin.last s.length = 0 by ext; simp [h0])).symm hlt.ne
  · exact hpos

/-- Any saturated chain in a partial order with `s.head = s.last` equals the singleton chain at
`s.head`. -/
theorem eq_singleton_of_head_eq_last {S : Type*} [PartialOrder S] (s : SatChain S)
    (heq : s.head = s.last) : s = RelSeries.singleton _ s.head := by
  induction s using RelSeries.inductionOn' with
  | singleton x => congr 1
  | snoc s x hx _ =>
    rw [RelSeries.head_snoc, RelSeries.last_snoc] at heq
    exact absurd heq (lt_of_le_of_lt (head_le_last_of_satChain s) hx.lt).ne

/-- Evaluating `ω` along any saturated chain in a partial order whose head and last both equal `x`
yields `PEquiv.refl (L x)`. -/
theorem chainEvalBetween_eq_refl_of_eq {S : Type*} [PartialOrder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (s : SatChain S) {x : S}
    (ha : s.head = x) (hb : s.last = x) :
    chainEvalBetween ω s ha hb = PEquiv.refl (L x) := by
  subst ha
  rw [chainEvalBetween_congr_chain ω (eq_singleton_of_head_eq_last s hb.symm) rfl hb
    (head_singleton_sat s.head) (last_singleton_sat s.head)]
  exact chainEvalBetween_singleton_of_eq ω s.head _ _

private theorem toList_smash_eq {S : Type*} [Preorder S] (p q : SatChain S)
    (hpq : p.last = q.head) :
    (p.smash q hpq).toList = p.toList.dropLast ++ q.toList := by
  apply List.ext_getElem
  · have hp_pos : 0 < p.toList.length := List.length_pos_iff.mpr p.toList_ne_nil
    simp only [RelSeries.length_toList, RelSeries.smash_length, List.length_append,
      List.length_dropLast]; omega
  · intro i h₁ h₂
    rw [RelSeries.toList_getElem]
    by_cases hi : i < p.length
    · have hi_dl : i < p.toList.dropLast.length := by
        simp only [List.length_dropLast, RelSeries.length_toList]; omega
      rw [List.getElem_append_left hi_dl, List.getElem_dropLast hi_dl, RelSeries.toList_getElem]
      have hfin : (⟨i, by simpa using h₁⟩ : Fin ((p.smash q hpq).length + 1)) =
          (⟨i, Nat.lt_succ_of_lt hi⟩ : Fin (p.length + 1)).castLE (by simp) := by ext; rfl
      rw [hfin, RelSeries.smash_castLE]
    · have hi_ge : p.toList.dropLast.length ≤ i := by
        simp only [List.length_dropLast, RelSeries.length_toList]; omega
      rw [List.getElem_append_right hi_ge]
      have hk : i - p.length < q.length + 1 := by
        simp only [RelSeries.length_toList, RelSeries.smash_length] at h₁; omega
      have hfin : (⟨i, by simpa using h₁⟩ : Fin ((p.smash q hpq).length + 1)) =
          (⟨i - p.length, hk⟩ : Fin (q.length + 1)).natAdd p.length := by ext; simp; omega
      rw [hfin]
      change @Fin.addCases p.length (q.length + 1) (fun _ ↦ S) (p ∘ Fin.castSucc) q
          ((⟨i - p.length, hk⟩ : Fin (q.length + 1)).natAdd p.length) = _
      rw [Fin.addCases_right]
      simp [RelSeries.toList_getElem]

private theorem smash_singleton_right {S : Type*} [Preorder S] (p : SatChain S)
    {y : S} (hp : p.last = (RelSeries.singleton _ y).head) :
    p.smash (RelSeries.singleton _ y) hp = p := by
  apply RelSeries.toList_injective
  rw [toList_smash_eq, RelSeries.toList_singleton,
    show y = p.toList.getLast p.toList_ne_nil by
      rw [RelSeries.getLast_toList, hp, RelSeries.head_singleton]]
  exact List.dropLast_append_getLast p.toList_ne_nil

private theorem smash_snoc_right {S : Type*} [Preorder S] (p q : SatChain S)
    {y : S} {hy : q.last ⋖ y} (hpq : p.last = (q.snoc y hy).head) :
    p.smash (q.snoc y hy) hpq =
      (p.smash q (hpq.trans (RelSeries.head_snoc q y hy))).snoc y
        ((RelSeries.last_smash (hpq.trans (RelSeries.head_snoc q y hy))).symm ▸ hy) := by
  apply RelSeries.toList_injective
  rw [toList_smash_eq, RelSeries.toList_snoc, RelSeries.toList_snoc, toList_smash_eq,
    List.append_assoc]

/-- Evaluating `ω` via `chainEvalBetween` along `p.smash q hpq` with arbitrary endpoint
equalities. -/
theorem chainEvalBetween_smash {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (p q : SatChain S) (hpq : p.last = q.head)
    {a c : S} (ha : (p.smash q hpq).head = a) (hc : (p.smash q hpq).last = c) :
    chainEvalBetween ω (p.smash q hpq) ha hc =
      (chainEvalBetween ω p ((RelSeries.head_smash hpq).symm.trans ha) hpq).trans
        (chainEvalBetween ω q rfl ((RelSeries.last_smash hpq).symm.trans hc)) := by
  induction q using RelSeries.inductionOn' generalizing a c with
  | singleton y =>
    have hsm := smash_singleton_right p hpq
    have hc' : y = c := (last_singleton_sat y).symm.trans ((RelSeries.last_smash hpq).symm.trans hc)
    subst hc'
    have hpq' : p.last = y := hpq.trans (head_singleton_sat y)
    subst hpq'
    rw [chainEvalBetween_congr_chain ω hsm ha hc ((RelSeries.head_smash hpq).symm.trans ha) rfl]
    have hsing : chainEvalBetween ω (RelSeries.singleton {(u, v) : S × S | u ⋖ v} p.last) rfl
        ((RelSeries.last_smash hpq).symm.trans hc) =
        pequivCast (congrArg L (head_singleton_sat p.last).symm) (congrArg L rfl)
          (PEquiv.refl (L p.last)) := by
      have h2 := chainEvalBetween_congr_endpoints ω (RelSeries.singleton _ p.last)
        (head_singleton_sat p.last) (last_singleton_sat p.last) (head_singleton_sat p.last).symm
        ((last_singleton_sat p.last).symm.trans ((RelSeries.last_smash hpq).symm.trans hc))
      rw [chainEvalBetween_singleton_of_eq, Subsingleton.elim
        ((last_singleton_sat p.last).symm.trans ((RelSeries.last_smash hpq).symm.trans hc)) rfl]
        at h2
      exact h2.symm
    have hp_end := chainEvalBetween_congr_endpoints ω p
      ((RelSeries.head_smash hpq).symm.trans ha) rfl rfl hpq
    rw [← hp_end, hsing, pequivCast_trans_congrArg rfl hpq (head_singleton_sat p.last).symm rfl,
      pequivCast_rfl, PEquiv.trans_refl]
  | snoc q y hy ih =>
    have hq_hd : (q.snoc y hy).head = q.head := RelSeries.head_snoc q y hy
    have hpq' : p.last = q.head := hpq.trans hq_hd
    have hy' : (p.smash q hpq').last ⋖ y := (RelSeries.last_smash hpq').symm ▸ hy
    have hsm := smash_snoc_right p q hpq
    have ha' : ((p.smash q hpq').snoc y hy').head = a :=
      (RelSeries.head_snoc (p.smash q hpq') y hy').trans
        ((RelSeries.head_smash hpq').trans ((RelSeries.head_smash hpq).symm.trans ha))
    have hc' : ((p.smash q hpq').snoc y hy').last = c :=
      (RelSeries.last_snoc (p.smash q hpq') y hy').trans
        ((RelSeries.last_snoc q y hy).symm.trans ((RelSeries.last_smash hpq).symm.trans hc))
    rw [chainEvalBetween_congr_chain ω hsm ha hc ha' hc',
      chainEvalBetween_snoc_mid ω (p.smash q hpq') hy' ha' (RelSeries.last_smash hpq') hc',
      ih hpq' ((RelSeries.head_snoc (p.smash q hpq') y hy').symm.trans ha')
        (RelSeries.last_smash hpq'),
      chainEvalBetween_snoc_mid ω q hy hq_hd.symm rfl ((RelSeries.last_smash hpq).symm.trans hc),
      PEquiv.trans_assoc]
    have hp_end := chainEvalBetween_congr_endpoints ω p
      ((RelSeries.head_smash hpq).symm.trans ha) hpq (rfl : a = a) hq_hd
    have hq_end := chainEvalBetween_congr_endpoints ω q
      ((RelSeries.head_snoc q y hy).symm.trans hq_hd.symm) rfl
      (((RelSeries.head_snoc q y hy).symm.trans hq_hd.symm).symm.trans hq_hd)
      (rfl : q.last = q.last)
    have hq_rfl : chainEvalBetween ω q rfl rfl =
        pequivCast (congrArg L hq_hd) (congrArg L rfl)
          (chainEvalBetween ω q ((RelSeries.head_snoc q y hy).symm.trans hq_hd.symm) rfl) := by
      rw [hq_end]
    rw [← hp_end, hq_rfl, ← PEquiv.trans_assoc, ← PEquiv.trans_assoc,
      pequivCast_trans_congrArg rfl hq_hd hq_hd rfl, pequivCast_rfl,
      step_pequivCast_full ω hy' hy (RelSeries.last_smash hpq') rfl
        ((RelSeries.last_snoc (p.smash q hpq') y hy').symm.trans hc')
        ((RelSeries.last_snoc q y hy).symm.trans ((RelSeries.last_smash hpq).symm.trans hc))]

/-- Evaluating `ω` via `chainEvalBetween` along `p.smash q` with an explicit midpoint `mid`. -/
theorem chainEvalBetween_smash_mid {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (p q : SatChain S)
    {mid : S} (hmid₁ : p.last = mid) (hmid₂ : q.head = mid)
    {a c : S} (ha : (p.smash q (hmid₁.trans hmid₂.symm)).head = a)
    (hc : (p.smash q (hmid₁.trans hmid₂.symm)).last = c) :
    chainEvalBetween ω (p.smash q (hmid₁.trans hmid₂.symm)) ha hc =
      (chainEvalBetween ω p ((RelSeries.head_smash _).symm.trans ha) hmid₁).trans
        (chainEvalBetween ω q hmid₂ ((RelSeries.last_smash _).symm.trans hc)) := by
  subst hmid₂; exact chainEvalBetween_smash ω p q hmid₁ ha hc

/-- Evaluating `ω` along `p.smash q hpq` composes the evaluation on `p` with the evaluation on
`q`. -/
theorem chainEval_smash {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (p q : SatChain S) (hpq : p.last = q.head) :
    chainEvalBetween ω (p.smash q hpq) (RelSeries.head_smash hpq) (RelSeries.last_smash hpq) =
      (chainEvalBetween ω p rfl hpq).trans (chainEval ω q) := by
  simpa using chainEvalBetween_smash ω p q hpq (RelSeries.head_smash hpq) (RelSeries.last_smash hpq)

private theorem toList_smash_take_drop {S : Type*} [Preorder S] (s : SatChain S)
    (i : Fin (s.length + 1)) :
    ((s.take i).smash (s.drop i)
      ((RelSeries.last_take s i).trans (RelSeries.head_drop s i).symm)).toList = s.toList := by
  let hconn := (RelSeries.last_take s i).trans (RelSeries.head_drop s i).symm
  apply List.ext_getElem
  · simp [Nat.add_sub_of_le (Fin.is_le i)]
  · intro j h₁ h₂
    rw [RelSeries.toList_getElem, RelSeries.toList_getElem]
    by_cases hj : j < i.1 + 1
    · let j₁ : Fin ((s.take i).length + 1) := ⟨j, hj⟩
      have hfin : (⟨j, by simpa using h₁⟩ :
          Fin (((s.take i).smash (s.drop i) hconn).length + 1)) =
          j₁.castLE (by simp) := by ext; rfl
      rw [hfin, RelSeries.smash_castLE]; rfl
    · have hk_lt : j - i.1 < (s.drop i).length + 1 := by
        simp only [RelSeries.drop_length]; simp only [RelSeries.length_toList] at h₂; omega
      let k : Fin ((s.drop i).length + 1) := ⟨j - i.1, hk_lt⟩
      have hfin : (⟨j, by simpa using h₁⟩ :
          Fin (((s.take i).smash (s.drop i) hconn).length + 1)) =
          k.natAdd (s.take i).length := by ext; simp [k]; omega
      rw [hfin]
      change @Fin.addCases (s.take i).length ((s.drop i).length + 1) (fun _ ↦ S)
          ((s.take i) ∘ Fin.castSucc) (s.drop i) (k.natAdd (s.take i).length) = _
      rw [Fin.addCases_right]
      change s ⟨(j - i.1) + i.1, _⟩ = s ⟨j, _⟩
      congr 1; ext; simp only; exact Nat.sub_add_cancel (by omega)

/-- Concatenation law (`lem:concat`): splitting `s` at `i` factors `chainEval ω s`. -/
theorem chainEval_take_trans_drop {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (s : SatChain S) (i : Fin (s.length + 1)) :
    (chainEvalBetween ω (s.take i) (RelSeries.head_take s i) (RelSeries.last_take s i)).trans
        (chainEvalBetween ω (s.drop i) (RelSeries.head_drop s i) (RelSeries.last_drop s i)) =
      chainEval ω s := by
  have hchain : (s.take i).smash (s.drop i)
      ((RelSeries.last_take s i).trans (RelSeries.head_drop s i).symm) = s :=
    RelSeries.toList_injective (toList_smash_take_drop s i)
  have hhd := congrArg RelSeries.head hchain; have hlt := congrArg RelSeries.last hchain
  have hsm := chainEvalBetween_smash_mid ω (s.take i) (s.drop i)
    (RelSeries.last_take s i) (RelSeries.head_drop s i) hhd hlt
  have hcongr_lhs : (chainEvalBetween ω (s.take i) (RelSeries.head_take s i)
      (RelSeries.last_take s i)).trans
      (chainEvalBetween ω (s.drop i) (RelSeries.head_drop s i) (RelSeries.last_drop s i)) =
      (chainEvalBetween ω (s.take i) ((RelSeries.head_smash _).symm.trans hhd)
        (RelSeries.last_take s i)).trans (chainEvalBetween ω (s.drop i) (RelSeries.head_drop s i)
          ((RelSeries.last_smash _).symm.trans hlt)) := by congr 1
  rw [hcongr_lhs, ← hsm]; exact chainEvalBetween_congr_chain ω hchain hhd hlt rfl rfl

/-- Concatenation law for `chainEvalBetween` along `s.take i` and `s.drop i`. -/
theorem chainEvalBetween_take_trans_drop {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (s : SatChain S) (i : Fin (s.length + 1))
    {a b : S} (ha : (s.take i).head = a) (hb : (s.drop i).last = b) :
    (chainEvalBetween ω (s.take i) ha (RelSeries.last_take s i)).trans
        (chainEvalBetween ω (s.drop i) (RelSeries.head_drop s i) hb) =
      chainEvalBetween ω s ((RelSeries.head_take s i).symm.trans ha)
        ((RelSeries.last_drop s i).symm.trans hb) := by
  have ha' : s.head = a := (RelSeries.head_take s i).symm.trans ha
  have hb' : s.last = b := (RelSeries.last_drop s i).symm.trans hb
  subst ha' hb'; exact chainEval_take_trans_drop ω s i

/-- Any finite closed interval `Set.Icc a b` with `a ≤ b` admits a saturated chain from `a` to
`b`. -/
theorem exists_satChain_of_le {S : Type*} [PartialOrder S] {a b : S}
    (hfin : (Set.Icc a b).Finite) (hab : a ≤ b) : ∃ s : SatChain S, s.head = a ∧ s.last = b := by
  let I := Set.Icc a b; let _ : Finite I := hfin.to_subtype
  let _ : Nonempty I := ⟨⟨a, le_rfl, hab⟩⟩
  obtain ⟨f, hf0, n, hfn, hstep⟩ := exists_covBy_seq_of_wellFoundedLT_wellFoundedGT I
  have ha_le : (⟨a, le_rfl, hab⟩ : I) ≤ f 0 := (f 0).2.1
  have hb_le : f n ≤ (⟨b, hab, le_rfl⟩ : I) := (f n).2.2
  refine ⟨⟨n, fun k ↦ (f k.1).1, fun k ↦ ?_⟩,
    le_antisymm (hf0 ha_le) (f 0).2.1, le_antisymm (f n).2.2 (hfn hb_le)⟩
  have hk := hstep k.1 k.2
  exact ⟨hk.1, fun c h1 h2 ↦
    hk.2 (c := ⟨c, (f k.1).2.1.trans h1.le, h2.le.trans (f (k.1 + 1)).2.2⟩) h1 h2⟩

/-- In an `IsLffc` lattice, any comparable elements `a ≤ b` are joined by a saturated chain. -/
theorem IsLffc.exists_satChain_of_le {S : Type*} [Lattice S] (hS : IsLffc S)
    {a b : S} (hab : a ≤ b) : ∃ s : SatChain S, s.head = a ∧ s.last = b :=
  Papers.arxiv_2504_05507.exists_satChain_of_le (hS.icc_finite a b) hab

/-- Order-dual reversal of a saturated chain `s : SatChain S` to `SatChain Sᵒᵈ`. -/
@[expose] def SatChain.dual {S : Type*} [Preorder S] (s : SatChain S) : SatChain Sᵒᵈ where
  length := s.length
  toFun := OrderDual.toDual ∘ s ∘ Fin.rev
  step i := (s.reverse.step i).toDual

@[simp] theorem SatChain.length_dual {S : Type*} [Preorder S] (s : SatChain S) :
    s.dual.length = s.length := rfl
@[simp] theorem SatChain.dual_apply {S : Type*} [Preorder S] (s : SatChain S)
    (i : Fin (s.length + 1)) : s.dual i = OrderDual.toDual (s i.rev) := rfl

@[simp] theorem SatChain.head_dual {S : Type*} [Preorder S] (s : SatChain S) :
    s.dual.head = OrderDual.toDual s.last := by
  change OrderDual.toDual (s (Fin.rev 0)) = OrderDual.toDual (s (Fin.last s.length))
  rw [Fin.rev_zero]

@[simp] theorem SatChain.last_dual {S : Type*} [Preorder S] (s : SatChain S) :
    s.dual.last = OrderDual.toDual s.head := by
  change OrderDual.toDual (s (Fin.rev (Fin.last s.length))) = OrderDual.toDual (s 0)
  rw [Fin.rev_last]

@[simp] theorem SatChain.dual_dual {S : Type*} [Preorder S] (s : SatChain S) :
    s.dual.dual = s := by
  refine RelSeries.ext rfl (funext fun ⟨i, hi⟩ ↦ ?_)
  change OrderDual.toDual (OrderDual.toDual (s (⟨i, hi⟩ : Fin (s.length + 1)).rev.rev)) =
    s (Fin.cast rfl ⟨i, hi⟩)
  rw [Fin.cast_refl, Fin.rev_rev]; rfl

private theorem toList_dual_eq {S : Type*} [Preorder S] (s : SatChain S) :
    s.dual.toList = s.toList.reverse.map OrderDual.toDual := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    rw [RelSeries.toList_getElem]; simp only [List.getElem_map, List.getElem_reverse,
      RelSeries.length_toList]; rw [RelSeries.toList_getElem]
    change OrderDual.toDual (s (Fin.rev ⟨i, _⟩)) = OrderDual.toDual (s ⟨_, _⟩)
    congr 2; ext; simp only [Fin.val_rev]; omega

/-- Reversing a singleton saturated chain yields the dual singleton saturated chain. -/
theorem SatChain.dual_singleton {S : Type*} [Preorder S] (x : S) :
    SatChain.dual (RelSeries.singleton _ x) = RelSeries.singleton _ (OrderDual.toDual x) := by
  apply RelSeries.toList_injective
  rw [toList_dual_eq, RelSeries.toList_singleton, RelSeries.toList_singleton]; rfl

/-- Reversing `s.snoc x hx` prepends `OrderDual.toDual x` to `s.dual`. -/
theorem SatChain.dual_snoc {S : Type*} [Preorder S] (s : SatChain S) {x : S} (hx : s.last ⋖ x) :
    SatChain.dual (s.snoc x hx) = s.dual.cons (OrderDual.toDual x)
      (by simpa [SatChain.head_dual] using hx.toDual) := by
  apply RelSeries.toList_injective
  rw [toList_dual_eq, RelSeries.toList_snoc, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.map_cons, RelSeries.toList_cons, toList_dual_eq]

/-- Order-dual evaluation law: evaluating dual cover maps along `s.dual` equals `pequivDual`. -/
theorem chainEval_dual {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (s : SatChain S) :
    chainEvalBetween (L := fun x : Sᵒᵈ ↦ (L (OrderDual.ofDual x))ᵒᵈ)
        (fun _ _ h ↦ pequivDual (ω h.ofDual)) s.dual (SatChain.head_dual s) (SatChain.last_dual s) =
      pequivDual (chainEval ω s) := by
  let L' : Sᵒᵈ → Type v := fun y ↦ (L (OrderDual.ofDual y))ᵒᵈ
  let ω' : ∀ ⦃x y : Sᵒᵈ⦄, x ⋖ y → (L' x ≃. L' y) := fun _ _ h ↦ pequivDual (ω h.ofDual)
  induction s using RelSeries.inductionOn' with
  | singleton x =>
    have hds := SatChain.dual_singleton (S := S) x
    have hhd := (SatChain.head_dual _).trans (congrArg OrderDual.toDual (last_singleton_sat x))
    have hlt := (SatChain.last_dual _).trans (congrArg OrderDual.toDual (head_singleton_sat x))
    have h0 := chainEvalBetween_congr_endpoints (L := L') ω'
      (SatChain.dual (RelSeries.singleton _ x)) (SatChain.head_dual _) (SatChain.last_dual _)
      (congrArg OrderDual.toDual (last_singleton_sat x))
      (congrArg OrderDual.toDual (head_singleton_sat x))
    rw [chainEvalBetween_congr_chain (L := L') ω' hds hhd hlt
      (head_singleton_sat (OrderDual.toDual x)) (last_singleton_sat (OrderDual.toDual x)),
      chainEvalBetween_singleton_of_eq] at h0
    have h1 := chainEvalBetween_congr_endpoints ω (RelSeries.singleton _ x) rfl rfl
      (head_singleton_sat x) (last_singleton_sat x)
    rw [chainEvalBetween_singleton_of_eq] at h1
    have h2 := congrArg pequivDual h1; rw [pequivDual_pequivCast, pequivDual_refl] at h2
    exact pequivCast_injective _ _ (h0.trans h2.symm)
  | snoc s x hx ih =>
    let s' : SatChain S := s; have hx' : s'.last ⋖ x := hx
    have hcov_dual : OrderDual.toDual x ⋖ s'.dual.head := by
      simpa [SatChain.head_dual] using hx'.toDual
    have hhead_snoc : (s'.dual.cons (OrderDual.toDual x) hcov_dual).head = OrderDual.toDual x :=
      RelSeries.head_cons _ _ _
    have hlast_snoc : (s'.dual.cons (OrderDual.toDual x) hcov_dual).last =
        OrderDual.toDual s'.head :=
      (RelSeries.last_cons s'.dual (OrderDual.toDual x) hcov_dual).trans (SatChain.last_dual s')
    have h0 := chainEvalBetween_congr_endpoints (L := L') ω' (SatChain.dual (s'.snoc x hx'))
      (SatChain.head_dual (s'.snoc x hx')) (SatChain.last_dual (s'.snoc x hx'))
      (congrArg OrderDual.toDual (RelSeries.last_snoc s' x hx'))
      (congrArg OrderDual.toDual (RelSeries.head_snoc s' x hx'))
    rw [chainEvalBetween_congr_chain (L := L') ω' (SatChain.dual_snoc s' hx') _ _
        hhead_snoc hlast_snoc,
      chainEvalBetween_cons_mid (L := L') ω' s'.dual hcov_dual
        hhead_snoc (SatChain.head_dual s') hlast_snoc] at h0
    have hstep_dual : pequivCast
        (congrArg L' ((RelSeries.head_cons s'.dual (OrderDual.toDual x) hcov_dual).symm.trans
          hhead_snoc))
        (congrArg L' (SatChain.head_dual s')) (ω' hcov_dual) = pequivDual (ω hx') := by
      have hdual := congrArg pequivDual (step_pequivCast ω
        (congrArg OrderDual.ofDual (SatChain.head_dual s'))
        (congrArg OrderDual.ofDual
          ((RelSeries.head_cons s'.dual (OrderDual.toDual x) hcov_dual).symm.trans hhead_snoc))
        hcov_dual.ofDual hx')
      rwa [pequivDual_pequivCast] at hdual
    have hih_congr : chainEvalBetween (L := L') ω' s'.dual (SatChain.head_dual s')
        ((RelSeries.last_cons s'.dual (OrderDual.toDual x) hcov_dual).symm.trans hlast_snoc) =
        pequivDual (chainEval ω s') := by rw [← ih]
    rw [hstep_dual, hih_congr] at h0
    have h0' := h0.trans ((pequivDual_trans (chainEval ω s') (ω hx')).symm.trans
      (congrArg pequivDual (chainEval_snoc ω s' hx').symm))
    have hrhs : pequivCast (congrArg L' (congrArg OrderDual.toDual (RelSeries.last_snoc s' x hx')))
        (congrArg L' (congrArg OrderDual.toDual (RelSeries.head_snoc s' x hx')))
        (pequivDual (chainEval ω (s'.snoc x hx'))) =
        pequivDual (chainEvalBetween ω (s'.snoc x hx')
          (RelSeries.head_snoc s' x hx') (RelSeries.last_snoc s' x hx')) := by
      rw [chainEvalBetween_eq_pequivCast, pequivDual_pequivCast]; rfl
    exact pequivCast_injective _ _ (h0'.trans hrhs.symm)

/-- Order-dual evaluation law for `chainEvalBetween`. -/
theorem chainEvalBetween_dual {S : Type*} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (s : SatChain S)
    {a b : S} (ha : s.head = a) (hb : s.last = b) :
    chainEvalBetween (L := fun x : Sᵒᵈ ↦ (L (OrderDual.ofDual x))ᵒᵈ)
        (fun _ _ h ↦ pequivDual (ω h.ofDual)) s.dual
        ((SatChain.head_dual s).trans (congrArg OrderDual.toDual hb))
        ((SatChain.last_dual s).trans (congrArg OrderDual.toDual ha)) =
      pequivDual (chainEvalBetween ω s ha hb) := by subst ha hb; exact chainEval_dual ω s

private theorem isPartialLatticeIso_of_pequivCast {S : Type*} {L : S → Type v}
    [∀ x, Lattice (L x)] {a a' b b' : S} (ha : a = a') (hb : b = b') {f : L a ≃. L b}
    (hf : IsPartialLatticeIso (pequivCast (congrArg L ha) (congrArg L hb) f)) :
    IsPartialLatticeIso f := by subst ha hb; exact hf

/-- Any nonempty `chainEval ω s ≠ ⊥` of partial lattice isomorphisms is a partial lattice
isomorphism. -/
theorem isPartialLatticeIso_chainEval {S : Type*} [Preorder S] {L : S → Type v}
    [∀ x, Lattice (L x)] (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y))
    (hω : ∀ ⦃x y : S⦄ (h : x ⋖ y), IsPartialLatticeIso (ω h))
    (s : SatChain S) (hne : chainEval ω s ≠ ⊥) : IsPartialLatticeIso (chainEval ω s) := by
  induction s using RelSeries.inductionOn' with
  | singleton x => rw [chainEval_singleton] at hne ⊢; exact IsPartialLatticeIso.of_refl_ne_bot hne
  | snoc s x hx ih =>
    have hsnoc := chainEval_snoc ω s hx
    have hne_trans : (chainEval ω s).trans (ω hx) ≠ ⊥ := by
      rw [← hsnoc, chainEvalBetween_eq_pequivCast, ne_eq, pequivCast_eq_bot_iff]; exact hne
    have hne_s : chainEval ω s ≠ ⊥ := fun hs_bot ↦ hne_trans (by rw [hs_bot, PEquiv.bot_trans])
    have hiso := (ih hne_s).trans (hω hx) hne_trans
    rw [← hsnoc, chainEvalBetween_eq_pequivCast] at hiso
    exact isPartialLatticeIso_of_pequivCast
      (RelSeries.head_snoc s x hx) (RelSeries.last_snoc s x hx) hiso

/-- Any nonempty `chainEvalBetween ω s ha hb ≠ ⊥` of partial lattice isomorphisms is a partial
lattice isomorphism. -/
theorem isPartialLatticeIso_chainEvalBetween {S : Type*} [Preorder S] {L : S → Type v}
    [∀ x, Lattice (L x)] (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y))
    (hω : ∀ ⦃x y : S⦄ (h : x ⋖ y), IsPartialLatticeIso (ω h))
    (s : SatChain S) {a b : S} (ha : s.head = a) (hb : s.last = b)
    (hne : chainEvalBetween ω s ha hb ≠ ⊥) : IsPartialLatticeIso (chainEvalBetween ω s ha hb) := by
  subst ha hb; exact isPartialLatticeIso_chainEval ω hω s hne

end Papers.arxiv_2504_05507
