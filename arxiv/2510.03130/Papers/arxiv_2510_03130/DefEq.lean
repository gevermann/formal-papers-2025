module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Adams, Jean-Philippe Bernardy,
   Lorenzo Perticone, Jeremy Pope, "A Graded Modal Type Theory for Pulse Schedules",
   arXiv:2510.03130, https://arxiv.org/abs/2510.03130. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03130.Typing
import Mathlib.Tactic.Linarith

/-!
# Judgemental Equality and Well-Typedness for PSTT

This module formalizes judgemental equality `Γ ⊢ s = t : A` (`main.tex:148-244`), including
equivalence, exchange, congruence rules, beta/eta rules, and all 30 commuting conversions,
together with Proposition 3 (`main.tex:274-276`: well-typedness of judgemental equality) and
syntactic witnesses for two minor typos in the source preprint (`main.tex:304` and `main.tex:516`).

## Main definitions

- `DefEq`: judgemental equality relation `Γ ⊢ s = t : A`.

## Main results

- `DefEq.hasType_left`, `DefEq.hasType_right`, `DefEq.hasType_both`: Proposition 3
  (`main.tex:274-276`) — if `Γ ⊢ s = t : A` then `Γ ⊢ s : A` and `Γ ⊢ t : A`.
- `DefEq.perm`, `DefEq.rename`: context permutation and bijective variable renaming admissibility.
- `not_hasType_literal_prop5_letUnit`, `not_hasType_box_var_zero`: compiling witnesses for
  source typos at `main.tex:304` and `main.tex:516`.
-/

public section

namespace Papers.arxiv_2510_03130

universe u

variable {chip : QuantumChip.{u}}

lemma Term.rename_closeRec (σ : Equiv.Perm Var) (k : ℕ) (x : Var) (t : Term chip) :
    Term.rename σ (Term.closeRec k x t) = Term.closeRec k (σ x) (Term.rename σ t) := by
  induction t generalizing k with
  | bvar _ | unit => rfl
  | fvar y =>
    by_cases h : y = x
    · subst h; simp
    · have hne : σ y ≠ σ x := fun heq ↦ h (σ.injective heq)
      simp [h, hne]
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | letPair _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
    simp [ih₁, ih₂]
  | gate _ _ ih => simp only [closeRec_gate, rename_gate]; congr 1; funext i; exact ih i k
  | box _ _ ih => simp [ih]

lemma Term.rename_mkLetPair (σ : Equiv.Perm Var) (x y : Var) (s t : Term chip) :
    Term.rename σ (Term.mkLetPair x y s t) =
      Term.mkLetPair (σ x) (σ y) (Term.rename σ s) (Term.rename σ t) := by
  simp [Term.mkLetPair_eq, Term.rename_closeRec]

lemma Term.rename_mkLetBox (σ : Equiv.Perm Var) (d : ℤ) (x : Var) (s t : Term chip) :
    Term.rename σ (Term.mkLetBox d x s t) =
      Term.mkLetBox d (σ x) (Term.rename σ s) (Term.rename σ t) := by
  simp [Term.mkLetBox_eq, Term.rename_closeRec]

/-- Judgemental equality `Γ ⊢ s = t : A` for PSTT (`main.tex:148-244`), including equivalence,
exchange, primitive congruences, the 3 beta rules, the 3 eta rules, and all 30 commuting
conversions (with general distinct box grades `d, e` in the `let box`–`box`/`let box` rules,
generalizing `main.tex:239-243`). -/
inductive DefEq (chip : QuantumChip.{u}) :
    Ctx chip → Term chip → Term chip → Ty chip → Prop
  -- Equivalence and exchange
  | refl {Γ : Ctx chip} {t : Term chip} {A : Ty chip} :
      HasType chip Γ t A → DefEq chip Γ t t A
  | symm {Γ : Ctx chip} {s t : Term chip} {A : Ty chip} :
      DefEq chip Γ s t A → DefEq chip Γ t s A
  | trans {Γ : Ctx chip} {r s t : Term chip} {A : Ty chip} :
      DefEq chip Γ r s A → DefEq chip Γ s t A → DefEq chip Γ r t A
  | exchange {Γ₁ Γ₂ : Ctx chip} {x y : Var} {d e : ℤ} {A B C : Ty chip} {s t : Term chip} :
      DefEq chip (Γ₁ ++ (x, d, A) :: (y, e, B) :: Γ₂) s t C →
      DefEq chip (Γ₁ ++ (y, e, B) :: (x, d, A) :: Γ₂) s t C
  -- Congruences
  | letUnit_cong {Γ Δ : Ctx chip} {s₁ s₂ t₁ t₂ : Term chip} {A : Ty chip} (d : ℤ) :
      DefEq chip Γ s₁ s₂ .unit →
      DefEq chip Δ t₁ t₂ A →
      CtxValid (shiftCtx d Γ ++ Δ) →
      DefEq chip (shiftCtx d Γ ++ Δ) (.letUnit s₁ t₁) (.letUnit s₂ t₂) A
  | gate_cong (g : chip.G) (Γs : Fin (chip.arity g) → Ctx chip)
      (ts₁ ts₂ : Fin (chip.arity g) → Term chip) :
      (∀ i, DefEq chip (Γs i) (ts₁ i) (ts₂ i) (.qubit (chip.qubits g i))) →
      CtxValid (concatCtx fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (Γs i)) →
      DefEq chip (concatCtx fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (Γs i))
        (.gate g ts₁) (.gate g ts₂) (gateOutTy g)
  | pair_cong {Γ Δ : Ctx chip} {s₁ s₂ t₁ t₂ : Term chip} {A B : Ty chip} :
      DefEq chip Γ s₁ s₂ A →
      DefEq chip Δ t₁ t₂ B →
      CtxValid (Γ ++ Δ) →
      DefEq chip (Γ ++ Δ) (.pair s₁ t₁) (.pair s₂ t₂) (.tensor A B)
  | letPair_cong {Γ Δ : Ctx chip} {s₁ s₂ t₁ t₂ : Term chip} {A B C : Ty chip} (d : ℤ)
      (x y : Var) (hxy : x ≠ y)
      (hx₁ : x ∉ Term.fvSet t₁) (hy₁ : y ∉ Term.fvSet t₁)
      (hx₂ : x ∉ Term.fvSet t₂) (hy₂ : y ∉ Term.fvSet t₂)
      (hxΔ : x ∉ ctxVars Δ) (hyΔ : y ∉ ctxVars Δ) :
      DefEq chip Γ s₁ s₂ (.tensor A B) →
      DefEq chip ((x, d, A) :: (y, d, B) :: Δ)
        (Term.open2 t₁ (.fvar x) (.fvar y)) (Term.open2 t₂ (.fvar x) (.fvar y)) C →
      CtxValid (shiftCtx d Γ ++ Δ) →
      DefEq chip (shiftCtx d Γ ++ Δ) (.letPair s₁ t₁) (.letPair s₂ t₂) C
  | box_cong {Γ : Ctx chip} {t₁ t₂ : Term chip} {A : Ty chip} (d : ℤ) :
      DefEq chip Γ t₁ t₂ A →
      DefEq chip (shiftCtx d Γ) (.box d t₁) (.box d t₂) (.box d A)
  | letBox_cong {Γ Δ : Ctx chip} {s₁ s₂ t₁ t₂ : Term chip} {A B : Ty chip} (d e : ℤ)
      (x : Var) (hx₁ : x ∉ Term.fvSet t₁) (hx₂ : x ∉ Term.fvSet t₂) (hxΔ : x ∉ ctxVars Δ) :
      DefEq chip Γ s₁ s₂ (.box d A) →
      DefEq chip ((x, e, A) :: Δ) (Term.open1 t₁ (.fvar x)) (Term.open1 t₂ (.fvar x)) B →
      CtxValid (shiftCtx (e - d) Γ ++ Δ) →
      DefEq chip (shiftCtx (e - d) Γ ++ Δ) (.letBox d s₁ t₁) (.letBox d s₂ t₂) B
  -- Beta rules (`main.tex:152-170`)
  | beta_unit {Γ : Ctx chip} {t : Term chip} {A : Ty chip} :
      HasType chip Γ t A →
      DefEq chip Γ (.letUnit .unit t) t A
  | beta_pair {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B C : Ty chip} (d : ℤ)
      (x y : Var) (hxy : x ≠ y) (hyΓ : y ∉ ctxVars Γ) :
      HasType chip Γ s A →
      HasType chip Δ t B →
      HasType chip ((x, d, A) :: (y, d, B) :: Θ) u C →
      CtxValid (shiftCtx d Γ ++ shiftCtx d Δ ++ Θ) →
      DefEq chip (shiftCtx d Γ ++ shiftCtx d Δ ++ Θ)
        (Term.mkLetPair x y (.pair s t) u) (Term.subst (Term.subst u x s) y t) C
  | beta_box {Γ Δ : Ctx chip} {s t : Term chip} {A B : Ty chip} (d e : ℤ) (x : Var) :
      HasType chip Γ s A →
      HasType chip ((x, e, A) :: Δ) t B →
      CtxValid (shiftCtx e Γ ++ Δ) →
      DefEq chip (shiftCtx e Γ ++ Δ)
        (Term.mkLetBox d x (.box d s) t) (Term.subst t x s) B
  -- Eta rules (`main.tex:172-187`)
  | eta_unit {Γ : Ctx chip} {t : Term chip} :
      HasType chip Γ t .unit →
      DefEq chip Γ (.letUnit t .unit) t .unit
  | eta_pair {Γ : Ctx chip} {t : Term chip} {A B : Ty chip} :
      HasType chip Γ t (.tensor A B) →
      DefEq chip Γ (.letPair t (.pair (.bvar 0) (.bvar 1))) t (.tensor A B)
  | eta_box {Γ : Ctx chip} {t : Term chip} {A : Ty chip} (d : ℤ) :
      HasType chip Γ t (.box d A) →
      DefEq chip Γ (.letBox d t (.box d (.bvar 0))) t (.box d A)
  -- Commuting conversions, Group 1: `let *` outer (`main.tex:196-211`)
  | comm_unit_letUnit_l {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A : Ty chip} (c d : ℤ) :
      HasType chip Γ s .unit →
      HasType chip Δ t .unit →
      HasType chip Θ u A →
      CtxValid (shiftCtx c Γ ++ shiftCtx d Δ ++ Θ) →
      DefEq chip (shiftCtx c Γ ++ shiftCtx d Δ ++ Θ)
        (.letUnit s (.letUnit t u)) (.letUnit (.letUnit s t) u) A
  | comm_unit_letUnit_r {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A : Ty chip} (c d : ℤ) :
      HasType chip Γ s .unit →
      HasType chip Δ t .unit →
      HasType chip Θ u A →
      CtxValid (shiftCtx c Γ ++ shiftCtx d Δ ++ Θ) →
      DefEq chip (shiftCtx c Γ ++ shiftCtx d Δ ++ Θ)
        (.letUnit s (.letUnit t u)) (.letUnit t (.letUnit s u)) A
  | comm_unit_gate (g : chip.G) (i₀ : Fin (chip.arity g))
      (Γ : Ctx chip) (Δs : Fin (chip.arity g) → Ctx chip)
      (s : Term chip) (ts : Fin (chip.arity g) → Term chip) (c : ℤ) :
      HasType chip Γ s .unit →
      (∀ i, HasType chip (Δs i) (ts i) (.qubit (chip.qubits g i))) →
      CtxValid (shiftCtx c Γ ++ concatCtx fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (Δs i)) →
      DefEq chip (shiftCtx c Γ ++ concatCtx fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (Δs i))
        (.letUnit s (.gate g ts))
        (.gate g (Function.update ts i₀ (.letUnit s (ts i₀)))) (gateOutTy g)
  | comm_unit_pair_l {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B : Ty chip} (d : ℤ) :
      HasType chip Γ s .unit →
      HasType chip Δ t A →
      HasType chip Θ u B →
      CtxValid (shiftCtx d Γ ++ Δ ++ Θ) →
      DefEq chip (shiftCtx d Γ ++ Δ ++ Θ)
        (.letUnit s (.pair t u)) (.pair (.letUnit s t) u) (.tensor A B)
  | comm_unit_pair_r {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B : Ty chip} (d : ℤ) :
      HasType chip Γ s .unit →
      HasType chip Δ t A →
      HasType chip Θ u B →
      CtxValid (shiftCtx d Γ ++ Δ ++ Θ) →
      DefEq chip (shiftCtx d Γ ++ Δ ++ Θ)
        (.letUnit s (.pair t u)) (.pair t (.letUnit s u)) (.tensor A B)
  | comm_unit_letPair_l {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B C : Ty chip} (c d : ℤ)
      (x y : Var) (hxy : x ≠ y) :
      HasType chip Γ s .unit →
      HasType chip Δ t (.tensor A B) →
      HasType chip ((x, d, A) :: (y, d, B) :: Θ) u C →
      CtxValid (shiftCtx c Γ ++ shiftCtx d Δ ++ Θ) →
      DefEq chip (shiftCtx c Γ ++ shiftCtx d Δ ++ Θ)
        (.letUnit s (Term.mkLetPair x y t u)) (Term.mkLetPair x y (.letUnit s t) u) C
  | comm_unit_letPair_r {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B C : Ty chip} (c d : ℤ)
      (x y : Var) (hxy : x ≠ y) :
      HasType chip Γ s .unit →
      HasType chip Δ t (.tensor A B) →
      HasType chip ((x, d, A) :: (y, d, B) :: Θ) u C →
      x ∉ ctxVars Γ → y ∉ ctxVars Γ →
      CtxValid (shiftCtx c Γ ++ shiftCtx d Δ ++ Θ) →
      DefEq chip (shiftCtx c Γ ++ shiftCtx d Δ ++ Θ)
        (.letUnit s (Term.mkLetPair x y t u)) (Term.mkLetPair x y t (.letUnit s u)) C
  | comm_unit_box {Γ Δ : Ctx chip} {s t : Term chip} {A : Ty chip} (c d : ℤ) :
      HasType chip Γ s .unit →
      HasType chip Δ t A →
      CtxValid (shiftCtx (d + c) Γ ++ shiftCtx d Δ) →
      DefEq chip (shiftCtx (d + c) Γ ++ shiftCtx d Δ)
        (.letUnit s (.box d t)) (.box d (.letUnit s t)) (.box d A)
  | comm_unit_letBox_l {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B : Ty chip} (c d e : ℤ)
      (x : Var) :
      HasType chip Γ s .unit →
      HasType chip Δ t (.box d A) →
      HasType chip ((x, e, A) :: Θ) u B →
      CtxValid (shiftCtx c Γ ++ shiftCtx (e - d) Δ ++ Θ) →
      DefEq chip (shiftCtx c Γ ++ shiftCtx (e - d) Δ ++ Θ)
        (.letUnit s (Term.mkLetBox d x t u)) (Term.mkLetBox d x (.letUnit s t) u) B
  | comm_unit_letBox_r {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B : Ty chip} (c d e : ℤ)
      (x : Var) :
      HasType chip Γ s .unit →
      HasType chip Δ t (.box d A) →
      HasType chip ((x, e, A) :: Θ) u B →
      x ∉ ctxVars Γ →
      CtxValid (shiftCtx c Γ ++ shiftCtx (e - d) Δ ++ Θ) →
      DefEq chip (shiftCtx c Γ ++ shiftCtx (e - d) Δ ++ Θ)
        (.letUnit s (Term.mkLetBox d x t u)) (Term.mkLetBox d x t (.letUnit s u)) B
  -- Commuting conversions, Group 2: `let (x, y)` outer (`main.tex:212-227`)
  | comm_pair_letUnit_l {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B C : Ty chip} (c d : ℤ)
      (x y : Var) (hxy : x ≠ y) :
      HasType chip Γ s (.tensor A B) →
      HasType chip ((x, c, A) :: (y, c, B) :: Δ) t .unit →
      HasType chip Θ u C →
      x ∉ ctxVars Θ → y ∉ ctxVars Θ →
      CtxValid (shiftCtx (d + c) Γ ++ shiftCtx d Δ ++ Θ) →
      DefEq chip (shiftCtx (d + c) Γ ++ shiftCtx d Δ ++ Θ)
        (Term.mkLetPair x y s (.letUnit t u)) (.letUnit (Term.mkLetPair x y s t) u) C
  | comm_pair_letUnit_r {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B C : Ty chip} (c d : ℤ)
      (x y : Var) (hxy : x ≠ y) :
      HasType chip Γ s (.tensor A B) →
      HasType chip Δ t .unit →
      HasType chip ((x, c, A) :: (y, c, B) :: Θ) u C →
      x ∉ ctxVars Δ → y ∉ ctxVars Δ →
      CtxValid (shiftCtx c Γ ++ shiftCtx d Δ ++ Θ) →
      DefEq chip (shiftCtx c Γ ++ shiftCtx d Δ ++ Θ)
        (Term.mkLetPair x y s (.letUnit t u)) (.letUnit t (Term.mkLetPair x y s u)) C
  | comm_pair_gate (g : chip.G) (i₀ : Fin (chip.arity g))
      (Γ : Ctx chip) (Δs : Fin (chip.arity g) → Ctx chip)
      (s : Term chip) (ts : Fin (chip.arity g) → Term chip)
      {A B : Ty chip} (c : ℤ) (x y : Var) (hxy : x ≠ y) :
      HasType chip Γ s (.tensor A B) →
      HasType chip ((x, c, A) :: (y, c, B) :: Δs i₀) (ts i₀) (.qubit (chip.qubits g i₀)) →
      (∀ i, i ≠ i₀ → HasType chip (Δs i) (ts i) (.qubit (chip.qubits g i))) →
      (∀ i, i ≠ i₀ → x ∉ ctxVars (Δs i) ∧ y ∉ ctxVars (Δs i)) →
      CtxValid (shiftCtx (-(chip.duration g : ℤ) + c) Γ ++
        concatCtx fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (Δs i)) →
      DefEq chip (shiftCtx (-(chip.duration g : ℤ) + c) Γ ++
          concatCtx fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (Δs i))
        (Term.mkLetPair x y s (.gate g ts))
        (.gate g (Function.update ts i₀ (Term.mkLetPair x y s (ts i₀)))) (gateOutTy g)
  | comm_pair_pair_l {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B C D : Ty chip} (c : ℤ)
      (x y : Var) (hxy : x ≠ y) :
      HasType chip Γ s (.tensor A B) →
      HasType chip ((x, c, A) :: (y, c, B) :: Δ) t C →
      HasType chip Θ u D →
      x ∉ ctxVars Θ → y ∉ ctxVars Θ →
      CtxValid (shiftCtx c Γ ++ Δ ++ Θ) →
      DefEq chip (shiftCtx c Γ ++ Δ ++ Θ)
        (Term.mkLetPair x y s (.pair t u)) (.pair (Term.mkLetPair x y s t) u) (.tensor C D)
  | comm_pair_pair_r {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B C D : Ty chip} (c : ℤ)
      (x y : Var) (hxy : x ≠ y) :
      HasType chip Γ s (.tensor A B) →
      HasType chip Δ t C →
      HasType chip ((x, c, A) :: (y, c, B) :: Θ) u D →
      x ∉ ctxVars Δ → y ∉ ctxVars Δ →
      CtxValid (shiftCtx c Γ ++ Δ ++ Θ) →
      DefEq chip (shiftCtx c Γ ++ Δ ++ Θ)
        (Term.mkLetPair x y s (.pair t u)) (.pair t (Term.mkLetPair x y s u)) (.tensor C D)
  | comm_pair_letPair_l {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B C D E : Ty chip} (c d : ℤ)
      (x y z w : Var) (hxy : x ≠ y) (hzw : z ≠ w) :
      HasType chip Γ s (.tensor A B) →
      HasType chip ((x, c, A) :: (y, c, B) :: Δ) t (.tensor C D) →
      HasType chip ((z, d, C) :: (w, d, D) :: Θ) u E →
      x ∉ ctxVars Θ → y ∉ ctxVars Θ → x ≠ z → x ≠ w → y ≠ z → y ≠ w →
      CtxValid (shiftCtx (d + c) Γ ++ shiftCtx d Δ ++ Θ) →
      DefEq chip (shiftCtx (d + c) Γ ++ shiftCtx d Δ ++ Θ)
        (Term.mkLetPair x y s (Term.mkLetPair z w t u))
        (Term.mkLetPair z w (Term.mkLetPair x y s t) u) E
  | comm_pair_letPair_r {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B C D E : Ty chip} (c d : ℤ)
      (x y z w : Var) (hxy : x ≠ y) (hzw : z ≠ w) :
      HasType chip Γ s (.tensor A B) →
      HasType chip Δ t (.tensor C D) →
      HasType chip ((x, c, A) :: (y, c, B) :: (z, d, C) :: (w, d, D) :: Θ) u E →
      x ∉ ctxVars Δ → y ∉ ctxVars Δ → z ∉ ctxVars Γ → w ∉ ctxVars Γ →
      CtxValid (shiftCtx c Γ ++ shiftCtx d Δ ++ Θ) →
      DefEq chip (shiftCtx c Γ ++ shiftCtx d Δ ++ Θ)
        (Term.mkLetPair x y s (Term.mkLetPair z w t u))
        (Term.mkLetPair z w t (Term.mkLetPair x y s u)) E
  | comm_pair_box {Γ Δ : Ctx chip} {s t : Term chip} {A B C : Ty chip} (c d : ℤ)
      (x y : Var) (hxy : x ≠ y) :
      HasType chip Γ s (.tensor A B) →
      HasType chip ((x, c, A) :: (y, c, B) :: Δ) t C →
      CtxValid (shiftCtx (d + c) Γ ++ shiftCtx d Δ) →
      DefEq chip (shiftCtx (d + c) Γ ++ shiftCtx d Δ)
        (Term.mkLetPair x y s (.box d t)) (.box d (Term.mkLetPair x y s t)) (.box d C)
  | comm_pair_letBox_l {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B C D : Ty chip} (c d e : ℤ)
      (x y z : Var) (hxy : x ≠ y) :
      HasType chip Γ s (.tensor A B) →
      HasType chip ((x, c, A) :: (y, c, B) :: Δ) t (.box d C) →
      HasType chip ((z, e, C) :: Θ) u D →
      x ∉ ctxVars Θ → y ∉ ctxVars Θ → x ≠ z → y ≠ z →
      CtxValid (shiftCtx (e - d + c) Γ ++ shiftCtx (e - d) Δ ++ Θ) →
      DefEq chip (shiftCtx (e - d + c) Γ ++ shiftCtx (e - d) Δ ++ Θ)
        (Term.mkLetPair x y s (Term.mkLetBox d z t u))
        (Term.mkLetBox d z (Term.mkLetPair x y s t) u) D
  | comm_pair_letBox_r {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B C D : Ty chip} (c d e : ℤ)
      (x y z : Var) (hxy : x ≠ y) :
      HasType chip Γ s (.tensor A B) →
      HasType chip Δ t (.box d C) →
      HasType chip ((x, c, A) :: (y, c, B) :: (z, e, C) :: Θ) u D →
      x ∉ ctxVars Δ → y ∉ ctxVars Δ → z ∉ ctxVars Γ →
      CtxValid (shiftCtx c Γ ++ shiftCtx (e - d) Δ ++ Θ) →
      DefEq chip (shiftCtx c Γ ++ shiftCtx (e - d) Δ ++ Θ)
        (Term.mkLetPair x y s (Term.mkLetBox d z t u))
        (Term.mkLetBox d z t (Term.mkLetPair x y s u)) D
  -- Commuting conversions, Group 3: `let box d z` outer (`main.tex:228-243`)
  | comm_box_letUnit_l {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B : Ty chip} (d c f : ℤ)
      (z : Var) :
      HasType chip Γ s (.box d A) →
      HasType chip ((z, c, A) :: Δ) t .unit →
      HasType chip Θ u B →
      z ∉ ctxVars Θ →
      CtxValid (shiftCtx (f + c - d) Γ ++ shiftCtx f Δ ++ Θ) →
      DefEq chip (shiftCtx (f + c - d) Γ ++ shiftCtx f Δ ++ Θ)
        (Term.mkLetBox d z s (.letUnit t u)) (.letUnit (Term.mkLetBox d z s t) u) B
  | comm_box_letUnit_r {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B : Ty chip} (d c f : ℤ)
      (z : Var) :
      HasType chip Γ s (.box d A) →
      HasType chip Δ t .unit →
      HasType chip ((z, c, A) :: Θ) u B →
      z ∉ ctxVars Δ →
      CtxValid (shiftCtx (c - d) Γ ++ shiftCtx f Δ ++ Θ) →
      DefEq chip (shiftCtx (c - d) Γ ++ shiftCtx f Δ ++ Θ)
        (Term.mkLetBox d z s (.letUnit t u)) (.letUnit t (Term.mkLetBox d z s u)) B
  | comm_box_gate (g : chip.G) (i₀ : Fin (chip.arity g))
      (Γ : Ctx chip) (Δs : Fin (chip.arity g) → Ctx chip)
      (s : Term chip) (ts : Fin (chip.arity g) → Term chip)
      {A : Ty chip} (d c : ℤ) (z : Var) :
      HasType chip Γ s (.box d A) →
      HasType chip ((z, c, A) :: Δs i₀) (ts i₀) (.qubit (chip.qubits g i₀)) →
      (∀ i, i ≠ i₀ → HasType chip (Δs i) (ts i) (.qubit (chip.qubits g i))) →
      (∀ i, i ≠ i₀ → z ∉ ctxVars (Δs i)) →
      CtxValid (shiftCtx (-(chip.duration g : ℤ) + c - d) Γ ++
        concatCtx fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (Δs i)) →
      DefEq chip (shiftCtx (-(chip.duration g : ℤ) + c - d) Γ ++
          concatCtx fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (Δs i))
        (Term.mkLetBox d z s (.gate g ts))
        (.gate g (Function.update ts i₀ (Term.mkLetBox d z s (ts i₀)))) (gateOutTy g)
  | comm_box_pair_l {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B C : Ty chip} (d c : ℤ)
      (z : Var) :
      HasType chip Γ s (.box d A) →
      HasType chip ((z, c, A) :: Δ) t B →
      HasType chip Θ u C →
      z ∉ ctxVars Θ →
      CtxValid (shiftCtx (c - d) Γ ++ Δ ++ Θ) →
      DefEq chip (shiftCtx (c - d) Γ ++ Δ ++ Θ)
        (Term.mkLetBox d z s (.pair t u)) (.pair (Term.mkLetBox d z s t) u) (.tensor B C)
  | comm_box_pair_r {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B C : Ty chip} (d c : ℤ)
      (z : Var) :
      HasType chip Γ s (.box d A) →
      HasType chip Δ t B →
      HasType chip ((z, c, A) :: Θ) u C →
      z ∉ ctxVars Δ →
      CtxValid (shiftCtx (c - d) Γ ++ Δ ++ Θ) →
      DefEq chip (shiftCtx (c - d) Γ ++ Δ ++ Θ)
        (Term.mkLetBox d z s (.pair t u)) (.pair t (Term.mkLetBox d z s u)) (.tensor B C)
  | comm_box_letPair_l {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B C D : Ty chip} (d c f : ℤ)
      (z x y : Var) (hxy : x ≠ y) :
      HasType chip Γ s (.box d A) →
      HasType chip ((z, c, A) :: Δ) t (.tensor B C) →
      HasType chip ((x, f, B) :: (y, f, C) :: Θ) u D →
      z ∉ ctxVars Θ → z ≠ x → z ≠ y →
      CtxValid (shiftCtx (f + c - d) Γ ++ shiftCtx f Δ ++ Θ) →
      DefEq chip (shiftCtx (f + c - d) Γ ++ shiftCtx f Δ ++ Θ)
        (Term.mkLetBox d z s (Term.mkLetPair x y t u))
        (Term.mkLetPair x y (Term.mkLetBox d z s t) u) D
  | comm_box_letPair_r {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B C D : Ty chip} (d c f : ℤ)
      (z x y : Var) (hxy : x ≠ y) :
      HasType chip Γ s (.box d A) →
      HasType chip Δ t (.tensor B C) →
      HasType chip ((z, c, A) :: (x, f, B) :: (y, f, C) :: Θ) u D →
      z ∉ ctxVars Δ → x ∉ ctxVars Γ → y ∉ ctxVars Γ →
      CtxValid (shiftCtx (c - d) Γ ++ shiftCtx f Δ ++ Θ) →
      DefEq chip (shiftCtx (c - d) Γ ++ shiftCtx f Δ ++ Θ)
        (Term.mkLetBox d z s (Term.mkLetPair x y t u))
        (Term.mkLetPair x y t (Term.mkLetBox d z s u)) D
  | comm_box_box {Γ Δ : Ctx chip} {s t : Term chip} {A B : Ty chip} (d e c : ℤ) (z : Var) :
      HasType chip Γ s (.box d A) →
      HasType chip ((z, c, A) :: Δ) t B →
      CtxValid (shiftCtx (e + c - d) Γ ++ shiftCtx e Δ) →
      DefEq chip (shiftCtx (e + c - d) Γ ++ shiftCtx e Δ)
        (Term.mkLetBox d z s (.box e t)) (.box e (Term.mkLetBox d z s t)) (.box e B)
  | comm_box_letBox_l {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B C : Ty chip} (d e c f : ℤ)
      (z x : Var) :
      HasType chip Γ s (.box d A) →
      HasType chip ((z, c, A) :: Δ) t (.box e B) →
      HasType chip ((x, f, B) :: Θ) u C →
      z ∉ ctxVars Θ → z ≠ x →
      CtxValid (shiftCtx (f - e + c - d) Γ ++ shiftCtx (f - e) Δ ++ Θ) →
      DefEq chip (shiftCtx (f - e + c - d) Γ ++ shiftCtx (f - e) Δ ++ Θ)
        (Term.mkLetBox d z s (Term.mkLetBox e x t u))
        (Term.mkLetBox e x (Term.mkLetBox d z s t) u) C
  | comm_box_letBox_r {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B C : Ty chip} (d e c f : ℤ)
      (z x : Var) :
      HasType chip Γ s (.box d A) →
      HasType chip Δ t (.box e B) →
      HasType chip ((z, c, A) :: (x, f, B) :: Θ) u C →
      z ∉ ctxVars Δ → x ∉ ctxVars Γ →
      CtxValid (shiftCtx (c - d) Γ ++ shiftCtx (f - e) Δ ++ Θ) →
      DefEq chip (shiftCtx (c - d) Γ ++ shiftCtx (f - e) Δ ++ Θ)
        (Term.mkLetBox d z s (Term.mkLetBox e x t u))
        (Term.mkLetBox e x t (Term.mkLetBox d z s u)) C

namespace DefEq

lemma permAppendLeft {Γ Δ : Ctx chip} (hp : Γ.Perm Δ) :
    ∀ {Γ₁ : Ctx chip} {s t : Term chip} {A : Ty chip},
      DefEq chip (Γ₁ ++ Γ) s t A → DefEq chip (Γ₁ ++ Δ) s t A := by
  induction hp with
  | nil => intro _ _ _ _ h; exact h
  | @cons a l₁ l₂ _ ih =>
    intro Γ₁ s t A h
    have h' : DefEq chip ((Γ₁ ++ [a]) ++ l₁) s t A := by simpa [List.append_assoc] using h
    simpa [List.append_assoc] using ih h'
  | swap x y l =>
    intro Γ₁ s t A h
    exact DefEq.exchange h
  | trans _ _ ih₁ ih₂ =>
    intro Γ₁ s t A h
    exact ih₂ (ih₁ h)

/-- Context permutation admissibility for judgemental equality. -/
lemma perm {Γ Δ : Ctx chip} {s t : Term chip} {A : Ty chip}
    (hp : Γ.Perm Δ) (h : DefEq chip Γ s t A) : DefEq chip Δ s t A :=
  permAppendLeft (Γ₁ := []) hp h

private lemma concatCtx_update_perm {n : ℕ} (Γs : Fin n → Ctx chip) (i₀ : Fin n) (Θ : Ctx chip) :
    (Θ ++ concatCtx Γs).Perm (concatCtx (Function.update Γs i₀ (Θ ++ Γs i₀))) := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ m ih =>
    refine Fin.cases ?_ ?_ i₀
    · simp only [concatCtx_eq_flatten, List.ofFn_succ, List.flatten_cons, Function.update_self]
      have hcomp : (fun i : Fin m ↦ Function.update Γs 0 (Θ ++ Γs 0) i.succ) =
          fun i : Fin m ↦ Γs i.succ := by
        funext i; exact Function.update_of_ne (Fin.succ_ne_zero i) _ _
      rw [hcomp, List.append_assoc]
    · intro j
      simp only [concatCtx_eq_flatten, List.ofFn_succ, List.flatten_cons,
        Function.update_of_ne (Fin.succ_ne_zero j).symm]
      have hcomp : (fun i : Fin m ↦ Function.update Γs j.succ (Θ ++ Γs j.succ) i.succ) =
          Function.update (fun i : Fin m ↦ Γs i.succ) j (Θ ++ Γs j.succ) := by
        funext i
        by_cases hi : i = j
        · subst hi; simp
        · have hne : i.succ ≠ j.succ := fun heq ↦ hi (Fin.succ_injective _ heq)
          simp [Function.update_of_ne hi, Function.update_of_ne hne]
      rw [hcomp]
      have hswap : (Θ ++ (Γs 0 ++ concatCtx fun i : Fin m ↦ Γs i.succ)).Perm
          (Γs 0 ++ (Θ ++ concatCtx fun i : Fin m ↦ Γs i.succ)) := by
        simpa [List.append_assoc] using
          (List.perm_append_comm (l₁ := Θ) (l₂ := Γs 0)).append_right _
      exact hswap.trans ((ih (fun i ↦ Γs i.succ) j).append_left (Γs 0))

private lemma ctxValid_of_concat_elem {n : ℕ} {Γs : Fin n → Ctx chip}
    (hv : CtxValid (concatCtx Γs)) (i : Fin n) : CtxValid (Γs i) := by
  have hnodup : (ctxVars (concatCtx Γs)).Nodup := hv
  rw [ctxVars_concatCtx, List.nodup_flatten] at hnodup
  exact hnodup.1 (ctxVars (Γs i)) (List.mem_ofFn.mpr ⟨i, rfl⟩)

private lemma ctxValid_shift_sub {Γ Δ Θ : Ctx chip} {c d : ℤ}
    (hv : CtxValid (shiftCtx c Γ ++ shiftCtx d Δ ++ Θ)) :
    CtxValid (shiftCtx (c - d) Γ ++ Δ) := by
  have h1 : CtxValid (shiftCtx c Γ ++ shiftCtx d Δ) := ctxValid_append_left hv
  have heq : shiftCtx d (shiftCtx (c - d) Γ ++ Δ) = shiftCtx c Γ ++ shiftCtx d Δ := by
    simp only [shiftCtx_append, shiftCtx_add]; congr 2; omega
  exact (ctxValid_shiftCtx_iff d _).mp (heq ▸ h1)

private lemma ctxValid_swap_prefix {Γ Δ Θ : Ctx chip}
    (hv : CtxValid (Γ ++ Δ ++ Θ)) : CtxValid (Δ ++ Γ ++ Θ) :=
  ctxValid_of_perm ((List.perm_append_comm (l₁ := Γ) (l₂ := Δ)).append_right Θ) hv

private lemma ctxValid_drop_mid {Γ Δ Θ : Ctx chip}
    (hv : CtxValid (Γ ++ Δ ++ Θ)) : CtxValid (Γ ++ Θ) := by
  have hv' := ctxValid_swap_prefix hv
  exact ctxValid_append_right (Γ := Δ) (by simpa [List.append_assoc] using hv')

private lemma ctxValid_drop_left {Γ Δ Θ : Ctx chip}
    (hv : CtxValid (Γ ++ Δ ++ Θ)) : CtxValid (Δ ++ Θ) :=
  ctxValid_append_right (Γ := Γ) (by simpa [List.append_assoc] using hv)

private lemma ctxValid_cons_append {x : Var} {d : ℤ} {A : Ty chip} {Γ Δ : Ctx chip}
    (hxΓ : x ∉ ctxVars Γ) (hxΔ : x ∉ ctxVars Δ) (hv : CtxValid (Γ ++ Δ)) :
    CtxValid ((x, d, A) :: (Γ ++ Δ)) :=
  ctxValid_cons_iff.mpr ⟨by simp [hxΓ, hxΔ], hv⟩

private lemma ctxValid_cons2_append {x y : Var} {d : ℤ} {A B : Ty chip} {Γ Δ : Ctx chip}
    (hxy : x ≠ y) (hxΓ : x ∉ ctxVars Γ) (hyΓ : y ∉ ctxVars Γ)
    (hxΔ : x ∉ ctxVars Δ) (hyΔ : y ∉ ctxVars Δ) (hv : CtxValid (Γ ++ Δ)) :
    CtxValid ((x, d, A) :: (y, d, B) :: (Γ ++ Δ)) := by
  rw [ctxValid_cons_iff, ctxValid_cons_iff]
  exact ⟨by simp [hxy, hxΓ, hxΔ], by simp [hyΓ, hyΔ], hv⟩

private lemma mem_not_ctxVars_of_cons {x : Var} {d : ℤ} {A : Ty chip} {Δ : Ctx chip}
    (hv : CtxValid ((x, d, A) :: Δ)) : x ∉ ctxVars Δ :=
  (ctxValid_cons_iff.mp hv).1

private lemma mem_not_ctxVars_of_cons2 {x y : Var} {dx dy : ℤ} {A B : Ty chip} {Δ : Ctx chip}
    (hv : CtxValid ((x, dx, A) :: (y, dy, B) :: Δ)) :
    x ∉ ctxVars Δ ∧ y ∉ ctxVars Δ := by
  rw [ctxValid_cons_iff, ctxValid_cons_iff] at hv
  exact ⟨fun h ↦ hv.1 (by simp [h]), hv.2.1⟩

private lemma hasType_both_aux {Γ : Ctx chip} {s t : Term chip} {A : Ty chip}
    (h : DefEq chip Γ s t A) : HasType chip Γ s A ∧ HasType chip Γ t A := by
  induction h with
  | refl ht => exact ⟨ht, ht⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | exchange _ ih => exact ⟨ih.1.exchange, ih.2.exchange⟩
  | letUnit_cong d _ _ hv ihs iht =>
    exact ⟨HasType.letUnit d ihs.1 iht.1 hv, HasType.letUnit d ihs.2 iht.2 hv⟩
  | gate_cong g Γs ts₁ ts₂ _ hv ih =>
    exact ⟨HasType.gate g Γs ts₁ (fun i ↦ (ih i).1) hv,
      HasType.gate g Γs ts₂ (fun i ↦ (ih i).2) hv⟩
  | pair_cong _ _ hv ihs iht =>
    exact ⟨HasType.pair ihs.1 iht.1 hv, HasType.pair ihs.2 iht.2 hv⟩
  | letPair_cong d x y hxy hx₁ hy₁ hx₂ hy₂ hxΔ hyΔ _ _ hv ihs iht =>
    exact ⟨HasType.letPair d x y hxy hx₁ hy₁ hxΔ hyΔ ihs.1 iht.1 hv,
      HasType.letPair d x y hxy hx₂ hy₂ hxΔ hyΔ ihs.2 iht.2 hv⟩
  | box_cong d _ ih => exact ⟨HasType.box d ih.1, HasType.box d ih.2⟩
  | letBox_cong d e x hx₁ hx₂ hxΔ _ _ hv ihs iht =>
    exact ⟨HasType.letBox d e x hx₁ hxΔ ihs.1 iht.1 hv,
      HasType.letBox d e x hx₂ hxΔ ihs.2 iht.2 hv⟩
  | @beta_unit Γ t A ht =>
    have hv : CtxValid (shiftCtx 0 ([] : Ctx chip) ++ Γ) := by simpa using ht.ctxValid
    exact ⟨by simpa using HasType.letUnit 0 HasType.unit ht hv, ht⟩
  | @beta_pair Γ Δ Θ s t u A B C d x y hxy hyΓ hs ht hu hv =>
    constructor
    · have hv_p : CtxValid (Γ ++ Δ) := by
        have h1 : CtxValid (shiftCtx d Γ ++ shiftCtx d Δ) := ctxValid_append_left hv
        rw [← shiftCtx_append, ctxValid_shiftCtx_iff] at h1
        exact h1
      simpa [shiftCtx_append] using HasType.mkLetPair d hxy (HasType.pair hs ht hv_p) hu
        (by simpa [shiftCtx_append] using hv)
    · have hyΘ : y ∉ ctxVars Θ := (mem_not_ctxVars_of_cons2 hu.ctxValid).2
      have hv_s1 : CtxValid (shiftCtx d Γ ++ (y, d, B) :: Θ) := by
        have hv1 : CtxValid (shiftCtx d Γ ++ Θ) := ctxValid_drop_mid hv
        exact ctxValid_of_perm List.perm_middle.symm
          (ctxValid_cons_append (by simpa using hyΓ) hyΘ hv1)
      have hsub1 := HasType.subst hs hu hv_s1
      exact HasType.subst_mid ht hsub1 hv
  | @beta_box Γ Δ s t A B d e x hs ht hv =>
    constructor
    · have hbox : HasType chip (shiftCtx d Γ) (.box d s) (.box d A) := HasType.box d hs
      have hsh : shiftCtx (e - d) (shiftCtx d Γ) = shiftCtx e Γ := by
        rw [shiftCtx_add]; congr 1; omega
      simpa [hsh] using HasType.mkLetBox d e hbox ht (by simpa [hsh] using hv)
    · exact HasType.subst hs ht hv
  | @eta_unit Γ t ht =>
    have hv : CtxValid (shiftCtx 0 Γ ++ ([] : Ctx chip)) := by simpa using ht.ctxValid
    exact ⟨by simpa using HasType.letUnit 0 ht HasType.unit hv, ht⟩
  | @eta_pair Γ t A B ht =>
    refine ⟨?_, ht⟩
    let x : Var := 0
    let y : Var := 1
    have hxy : x ≠ y := by decide
    have hpair : HasType chip [(x, 0, A), (y, 0, B)]
        (Term.open2 (.pair (.bvar 0) (.bvar 1)) (.fvar x) (.fvar y)) (.tensor A B) := by
      have hp := HasType.pair (HasType.var x A) (HasType.var y B)
        (by simp [ctxValid_cons_iff, x, y])
      simpa [Term.open2_eq] using hp
    have hv : CtxValid (shiftCtx 0 Γ ++ []) := by simpa using ht.ctxValid
    simpa [shiftCtx_zero] using
      HasType.letPair 0 x y hxy (by simp) (by simp)
        (by simp) (by simp) ht hpair hv
  | @eta_box Γ t A d ht =>
    refine ⟨?_, ht⟩
    let x : Var := 0
    have hbox : HasType chip [(x, d, A)]
        (Term.open1 (.box d (.bvar 0)) (.fvar x)) (.box d A) := by
      simpa [Term.open1_eq] using HasType.box d (HasType.var x A)
    have hv : CtxValid (shiftCtx (d - d) Γ ++ []) := by simpa using ht.ctxValid
    simpa using HasType.letBox d d x (by simp) (by simp) ht hbox hv
  -- Group 1: `let *` outer
  | @comm_unit_letUnit_l Γ Δ Θ s t u A c d hs ht hu hv =>
    constructor
    · have hv_tu : CtxValid (shiftCtx d Δ ++ Θ) := ctxValid_drop_left hv
      simpa [List.append_assoc] using
        HasType.letUnit c hs (HasType.letUnit d ht hu hv_tu) (by simpa [List.append_assoc] using hv)
    · have hv_st : CtxValid (shiftCtx (c - d) Γ ++ Δ) := ctxValid_shift_sub hv
      have hsh : shiftCtx d (shiftCtx (c - d) Γ ++ Δ) = shiftCtx c Γ ++ shiftCtx d Δ := by
        simp only [shiftCtx_append, shiftCtx_add]; congr 2; omega
      simpa [hsh] using HasType.letUnit d (HasType.letUnit (c - d) hs ht hv_st) hu
        (by simpa [hsh] using hv)
  | @comm_unit_letUnit_r Γ Δ Θ s t u A c d hs ht hu hv =>
    constructor
    · have hv_tu : CtxValid (shiftCtx d Δ ++ Θ) := ctxValid_drop_left hv
      simpa [List.append_assoc] using
        HasType.letUnit c hs (HasType.letUnit d ht hu hv_tu) (by simpa [List.append_assoc] using hv)
    · have hv_su : CtxValid (shiftCtx c Γ ++ Θ) := ctxValid_drop_mid hv
      have hv' : CtxValid (shiftCtx d Δ ++ (shiftCtx c Γ ++ Θ)) := by
        simpa [List.append_assoc] using ctxValid_swap_prefix hv
      have hres := HasType.letUnit d ht (HasType.letUnit c hs hu hv_su) hv'
      exact hres.perm (by
        simpa [List.append_assoc] using
          (List.perm_append_comm (l₁ := shiftCtx d Δ) (l₂ := shiftCtx c Γ)).append_right Θ)
  | @comm_unit_gate g i₀ Γ Δs s ts c hs hts hv =>
    let dg : ℤ := -(chip.duration g : ℤ)
    constructor
    · have hv_g : CtxValid (concatCtx fun i ↦ shiftCtx dg (Δs i)) := ctxValid_append_right hv
      exact HasType.letUnit c hs (HasType.gate g Δs ts hts hv_g) hv
    · let Δs' : Fin (chip.arity g) → Ctx chip :=
        Function.update Δs i₀ (shiftCtx (c - dg) Γ ++ Δs i₀)
      have hperm := concatCtx_update_perm (fun i ↦ shiftCtx dg (Δs i)) i₀ (shiftCtx c Γ)
      have hfun : (fun i ↦ shiftCtx dg (Δs' i)) =
          Function.update (fun i ↦ shiftCtx dg (Δs i)) i₀
            (shiftCtx c Γ ++ shiftCtx dg (Δs i₀)) := by
        funext i
        by_cases hi : i = i₀
        · subst hi
          simp only [Δs', Function.update_self, shiftCtx_append, shiftCtx_add]
          congr 2; omega
        · simp [Δs', Function.update_of_ne hi]
      have hperm' : (shiftCtx c Γ ++ concatCtx fun i ↦ shiftCtx dg (Δs i)).Perm
          (concatCtx fun i ↦ shiftCtx dg (Δs' i)) := hfun ▸ hperm
      have hv' : CtxValid (concatCtx fun i ↦ shiftCtx dg (Δs' i)) := ctxValid_of_perm hperm' hv
      have hv_i₀ : CtxValid (shiftCtx (c - dg) Γ ++ Δs i₀) := by
        have h1 := ctxValid_of_concat_elem hv' i₀
        rw [ctxValid_shiftCtx_iff] at h1
        simpa [Δs'] using h1
      have hg : HasType chip (concatCtx fun i ↦ shiftCtx dg (Δs' i))
          (.gate g (Function.update ts i₀ (.letUnit s (ts i₀)))) (gateOutTy g) := by
        apply HasType.gate g Δs'
        · intro i
          by_cases hi : i = i₀
          · subst hi
            simpa [Δs'] using HasType.letUnit (c - dg) hs (hts i) hv_i₀
          · simp only [Δs', Function.update_of_ne hi]; exact hts i
        · exact hv'
      exact hg.perm hperm'.symm
  | @comm_unit_pair_l Γ Δ Θ s t u A B d hs ht hu hv =>
    constructor
    · simpa [List.append_assoc] using
        HasType.letUnit d hs (HasType.pair ht hu (ctxValid_drop_left hv))
          (by simpa [List.append_assoc] using hv)
    · exact HasType.pair (HasType.letUnit d hs ht (ctxValid_append_left hv)) hu hv
  | @comm_unit_pair_r Γ Δ Θ s t u A B d hs ht hu hv =>
    constructor
    · simpa [List.append_assoc] using
        HasType.letUnit d hs (HasType.pair ht hu (ctxValid_drop_left hv))
          (by simpa [List.append_assoc] using hv)
    · have hv' : CtxValid (Δ ++ (shiftCtx d Γ ++ Θ)) := by
        simpa [List.append_assoc] using ctxValid_swap_prefix hv
      have hres := HasType.pair ht (HasType.letUnit d hs hu (ctxValid_drop_mid hv)) hv'
      exact hres.perm (by
        simpa [List.append_assoc] using
          (List.perm_append_comm (l₁ := Δ) (l₂ := shiftCtx d Γ)).append_right Θ)
  | @comm_unit_letPair_l Γ Δ Θ s t u A B C c d x y hxy hs ht hu hv =>
    constructor
    · simpa [List.append_assoc] using
        HasType.letUnit c hs (HasType.mkLetPair d hxy ht hu (ctxValid_drop_left hv))
          (by simpa [List.append_assoc] using hv)
    · have hv_st : CtxValid (shiftCtx (c - d) Γ ++ Δ) := ctxValid_shift_sub hv
      have hsh : shiftCtx d (shiftCtx (c - d) Γ ++ Δ) = shiftCtx c Γ ++ shiftCtx d Δ := by
        simp only [shiftCtx_append, shiftCtx_add]; congr 2; omega
      simpa [hsh] using HasType.mkLetPair d hxy (HasType.letUnit (c - d) hs ht hv_st) hu
        (by simpa [hsh] using hv)
  | @comm_unit_letPair_r Γ Δ Θ s t u A B C c d x y hxy hs ht hu hxΓ hyΓ hv =>
    constructor
    · simpa [List.append_assoc] using
        HasType.letUnit c hs (HasType.mkLetPair d hxy ht hu (ctxValid_drop_left hv))
          (by simpa [List.append_assoc] using hv)
    · have ⟨hxΘ, hyΘ⟩ := mem_not_ctxVars_of_cons2 hu.ctxValid
      have hv_su : CtxValid (shiftCtx c Γ ++ (x, d, A) :: (y, d, B) :: Θ) := by
        have h1 : CtxValid ((x, d, A) :: (y, d, B) :: (shiftCtx c Γ ++ Θ)) :=
          ctxValid_cons2_append hxy (by simpa using hxΓ) (by simpa using hyΓ) hxΘ hyΘ
            (ctxValid_drop_mid hv)
        have hp : ((x, d, A) :: (y, d, B) :: (shiftCtx c Γ ++ Θ)).Perm
            (shiftCtx c Γ ++ (x, d, A) :: (y, d, B) :: Θ) := by
          have hp1 := List.perm_middle (a := (y, d, B)) (l₁ := shiftCtx c Γ) (l₂ := Θ)
          have hp2 := List.perm_middle (a := (x, d, A)) (l₁ := shiftCtx c Γ)
            (l₂ := (y, d, B) :: Θ)
          exact (hp1.symm.cons _).trans hp2.symm
        exact ctxValid_of_perm hp h1
      have hsu : HasType chip ((x, d, A) :: (y, d, B) :: (shiftCtx c Γ ++ Θ)) (.letUnit s u) C := by
        have h0 := HasType.letUnit c hs hu hv_su
        have hp : (shiftCtx c Γ ++ (x, d, A) :: (y, d, B) :: Θ).Perm
            ((x, d, A) :: (y, d, B) :: (shiftCtx c Γ ++ Θ)) := by
          have hp1 := List.perm_middle (a := (y, d, B)) (l₁ := shiftCtx c Γ) (l₂ := Θ)
          have hp2 := List.perm_middle (a := (x, d, A)) (l₁ := shiftCtx c Γ)
            (l₂ := (y, d, B) :: Θ)
          exact hp2.trans (hp1.cons _)
        exact h0.perm hp
      have hv' : CtxValid (shiftCtx d Δ ++ (shiftCtx c Γ ++ Θ)) := by
        simpa [List.append_assoc] using ctxValid_swap_prefix hv
      have hres := HasType.mkLetPair d hxy ht hsu hv'
      exact hres.perm (by
        simpa [List.append_assoc] using
          (List.perm_append_comm (l₁ := shiftCtx d Δ) (l₂ := shiftCtx c Γ)).append_right Θ)
  | @comm_unit_box Γ Δ s t A c d hs ht hv =>
    constructor
    · exact HasType.letUnit (d + c) hs (HasType.box d ht) hv
    · have hv' : CtxValid (shiftCtx c Γ ++ Δ) := by
        have heq : shiftCtx d (shiftCtx c Γ ++ Δ) = shiftCtx (d + c) Γ ++ shiftCtx d Δ := by
          simp [shiftCtx_append, shiftCtx_add]
        exact (ctxValid_shiftCtx_iff d _).mp (heq ▸ hv)
      simpa [shiftCtx_append, shiftCtx_add] using HasType.box d (HasType.letUnit c hs ht hv')
  | @comm_unit_letBox_l Γ Δ Θ s t u A B c d e x hs ht hu hv =>
    constructor
    · simpa [List.append_assoc] using
        HasType.letUnit c hs (HasType.mkLetBox d e ht hu (ctxValid_drop_left hv))
          (by simpa [List.append_assoc] using hv)
    · have hv_st : CtxValid (shiftCtx (c - (e - d)) Γ ++ Δ) := ctxValid_shift_sub hv
      have hsh : shiftCtx (e - d) (shiftCtx (c - (e - d)) Γ ++ Δ) =
          shiftCtx c Γ ++ shiftCtx (e - d) Δ := by
        simp only [shiftCtx_append, shiftCtx_add]; congr 2; omega
      simpa [hsh] using HasType.mkLetBox d e (HasType.letUnit (c - (e - d)) hs ht hv_st) hu
        (by simpa [hsh] using hv)
  | @comm_unit_letBox_r Γ Δ Θ s t u A B c d e x hs ht hu hxΓ hv =>
    constructor
    · simpa [List.append_assoc] using
        HasType.letUnit c hs (HasType.mkLetBox d e ht hu (ctxValid_drop_left hv))
          (by simpa [List.append_assoc] using hv)
    · have hxΘ := mem_not_ctxVars_of_cons hu.ctxValid
      have hv_su : CtxValid (shiftCtx c Γ ++ (x, e, A) :: Θ) :=
        ctxValid_of_perm List.perm_middle.symm
          (ctxValid_cons_append (by simpa using hxΓ) hxΘ (ctxValid_drop_mid hv))
      have hsu : HasType chip ((x, e, A) :: (shiftCtx c Γ ++ Θ)) (.letUnit s u) B :=
        (HasType.letUnit c hs hu hv_su).perm List.perm_middle
      have hv' : CtxValid (shiftCtx (e - d) Δ ++ (shiftCtx c Γ ++ Θ)) := by
        simpa [List.append_assoc] using ctxValid_swap_prefix hv
      exact (HasType.mkLetBox d e ht hsu hv').perm (by
        simpa [List.append_assoc] using
          (List.perm_append_comm (l₁ := shiftCtx (e - d) Δ) (l₂ := shiftCtx c Γ)).append_right Θ)
  -- Group 2: `let (x, y)` outer
  | @comm_pair_letUnit_l Γ Δ Θ s t u A B C c d x y hxy hs ht hu hxΘ hyΘ hv =>
    constructor
    · have ⟨hxΔ, hyΔ⟩ := mem_not_ctxVars_of_cons2 ht.ctxValid
      have hv_tu : CtxValid (shiftCtx d ((x, c, A) :: (y, c, B) :: Δ) ++ Θ) := by
        simp only [shiftCtx_cons, List.cons_append]
        exact ctxValid_cons2_append hxy (by simpa using hxΔ) (by simpa using hyΔ) hxΘ hyΘ
          (ctxValid_drop_left hv)
      have htu : HasType chip ((x, d + c, A) :: (y, d + c, B) :: (shiftCtx d Δ ++ Θ))
          (.letUnit t u) C := by
        simpa [shiftCtx_cons] using HasType.letUnit d ht hu hv_tu
      simpa [List.append_assoc] using HasType.mkLetPair (d + c) hxy hs htu
        (by simpa [List.append_assoc] using hv)
    · have hv_st : CtxValid (shiftCtx c Γ ++ Δ) := by
        have h1 : CtxValid (shiftCtx (d + c) Γ ++ shiftCtx d Δ) := ctxValid_append_left hv
        have heq : shiftCtx d (shiftCtx c Γ ++ Δ) = shiftCtx (d + c) Γ ++ shiftCtx d Δ := by
          simp [shiftCtx_append, shiftCtx_add]
        exact (ctxValid_shiftCtx_iff d _).mp (heq ▸ h1)
      have hsh : shiftCtx d (shiftCtx c Γ ++ Δ) = shiftCtx (d + c) Γ ++ shiftCtx d Δ := by
        simp [shiftCtx_append, shiftCtx_add]
      simpa [hsh] using HasType.letUnit d (HasType.mkLetPair c hxy hs ht hv_st) hu
        (by simpa [hsh] using hv)
  | @comm_pair_letUnit_r Γ Δ Θ s t u A B C c d x y hxy hs ht hu hxΔ hyΔ hv =>
    constructor
    · have ⟨hxΘ, hyΘ⟩ := mem_not_ctxVars_of_cons2 hu.ctxValid
      have hv_tu : CtxValid (shiftCtx d Δ ++ (x, c, A) :: (y, c, B) :: Θ) := by
        have h1 : CtxValid ((x, c, A) :: (y, c, B) :: (shiftCtx d Δ ++ Θ)) :=
          ctxValid_cons2_append hxy (by simpa using hxΔ) (by simpa using hyΔ) hxΘ hyΘ
            (ctxValid_drop_left hv)
        have hp : ((x, c, A) :: (y, c, B) :: (shiftCtx d Δ ++ Θ)).Perm
            (shiftCtx d Δ ++ (x, c, A) :: (y, c, B) :: Θ) :=
          ((List.perm_middle (a := (y, c, B))).symm.cons _).trans
            (List.perm_middle (a := (x, c, A))).symm
        exact ctxValid_of_perm hp h1
      have htu : HasType chip ((x, c, A) :: (y, c, B) :: (shiftCtx d Δ ++ Θ)) (.letUnit t u) C := by
        have h0 := HasType.letUnit d ht hu hv_tu
        have hp : (shiftCtx d Δ ++ (x, c, A) :: (y, c, B) :: Θ).Perm
            ((x, c, A) :: (y, c, B) :: (shiftCtx d Δ ++ Θ)) :=
          (List.perm_middle (a := (x, c, A))).trans ((List.perm_middle (a := (y, c, B))).cons _)
        exact h0.perm hp
      simpa [List.append_assoc] using HasType.mkLetPair c hxy hs htu
        (by simpa [List.append_assoc] using hv)
    · have hv' : CtxValid (shiftCtx d Δ ++ (shiftCtx c Γ ++ Θ)) := by
        simpa [List.append_assoc] using ctxValid_swap_prefix hv
      exact (HasType.letUnit d ht (HasType.mkLetPair c hxy hs hu (ctxValid_drop_mid hv)) hv').perm
        (by simpa [List.append_assoc] using
          (List.perm_append_comm (l₁ := shiftCtx d Δ) (l₂ := shiftCtx c Γ)).append_right Θ)
  | @comm_pair_gate g i₀ Γ Δs s ts A B c x y hxy hs hti₀ hts hdisj hv =>
    let dg : ℤ := -(chip.duration g : ℤ)
    constructor
    · let Δs_l : Fin (chip.arity g) → Ctx chip :=
        Function.update Δs i₀ ((x, c, A) :: (y, c, B) :: Δs i₀)
      have hperm := concatCtx_update_perm (fun i ↦ shiftCtx dg (Δs i)) i₀
        [(x, dg + c, A), (y, dg + c, B)]
      have hfun : (fun i ↦ shiftCtx dg (Δs_l i)) =
          Function.update (fun i ↦ shiftCtx dg (Δs i)) i₀
            ([(x, dg + c, A), (y, dg + c, B)] ++ shiftCtx dg (Δs i₀)) := by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp [Δs_l]
        · simp [Δs_l, Function.update_of_ne hi]
      have hperm' : ((x, dg + c, A) :: (y, dg + c, B) ::
          concatCtx fun i ↦ shiftCtx dg (Δs i)).Perm
          (concatCtx fun i ↦ shiftCtx dg (Δs_l i)) := hfun ▸ hperm
      have ⟨hxΔ₀, hyΔ₀⟩ := mem_not_ctxVars_of_cons2 hti₀.ctxValid
      have hx_all : x ∉ ctxVars (concatCtx fun i ↦ shiftCtx dg (Δs i)) := by
        rw [ctxVars_concatCtx, List.mem_flatten]
        rintro ⟨l, hl, hxl⟩
        rw [List.mem_ofFn] at hl
        rcases hl with ⟨i, rfl⟩
        rw [ctxVars_shiftCtx] at hxl
        by_cases hi : i = i₀
        · subst hi; exact hxΔ₀ hxl
        · exact (hdisj i hi).1 hxl
      have hy_all : y ∉ ctxVars (concatCtx fun i ↦ shiftCtx dg (Δs i)) := by
        rw [ctxVars_concatCtx, List.mem_flatten]
        rintro ⟨l, hl, hyl⟩
        rw [List.mem_ofFn] at hl
        rcases hl with ⟨i, rfl⟩
        rw [ctxVars_shiftCtx] at hyl
        by_cases hi : i = i₀
        · subst hi; exact hyΔ₀ hyl
        · exact (hdisj i hi).2 hyl
      have hv_l : CtxValid ((x, dg + c, A) :: (y, dg + c, B) ::
          concatCtx fun i ↦ shiftCtx dg (Δs i)) := by
        rw [ctxValid_cons_iff, ctxValid_cons_iff]
        exact ⟨by simp [hxy, hx_all], hy_all, ctxValid_append_right hv⟩
      have hgate : HasType chip ((x, dg + c, A) :: (y, dg + c, B) ::
          concatCtx fun i ↦ shiftCtx dg (Δs i)) (.gate g ts) (gateOutTy g) := by
        refine (HasType.gate g Δs_l ts ?_ (ctxValid_of_perm hperm' hv_l)).perm hperm'.symm
        intro i
        by_cases hi : i = i₀
        · subst hi; simpa [Δs_l] using hti₀
        · simp only [Δs_l, Function.update_of_ne hi]; exact hts i hi
      exact HasType.mkLetPair (dg + c) hxy hs hgate hv
    · let Δs' : Fin (chip.arity g) → Ctx chip :=
        Function.update Δs i₀ (shiftCtx c Γ ++ Δs i₀)
      have hperm := concatCtx_update_perm (fun i ↦ shiftCtx dg (Δs i)) i₀ (shiftCtx (dg + c) Γ)
      have hfun : (fun i ↦ shiftCtx dg (Δs' i)) =
          Function.update (fun i ↦ shiftCtx dg (Δs i)) i₀
            (shiftCtx (dg + c) Γ ++ shiftCtx dg (Δs i₀)) := by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp [Δs', shiftCtx_append, shiftCtx_add]
        · simp [Δs', Function.update_of_ne hi]
      have hperm' : (shiftCtx (dg + c) Γ ++ concatCtx fun i ↦ shiftCtx dg (Δs i)).Perm
          (concatCtx fun i ↦ shiftCtx dg (Δs' i)) := hfun ▸ hperm
      have hv' : CtxValid (concatCtx fun i ↦ shiftCtx dg (Δs' i)) := ctxValid_of_perm hperm' hv
      have hv_i₀ : CtxValid (shiftCtx c Γ ++ Δs i₀) := by
        have h1 := ctxValid_of_concat_elem hv' i₀
        rw [ctxValid_shiftCtx_iff] at h1
        simpa [Δs'] using h1
      have hg : HasType chip (concatCtx fun i ↦ shiftCtx dg (Δs' i))
          (.gate g (Function.update ts i₀ (Term.mkLetPair x y s (ts i₀)))) (gateOutTy g) := by
        apply HasType.gate g Δs'
        · intro i
          by_cases hi : i = i₀
          · subst hi; simpa [Δs'] using HasType.mkLetPair c hxy hs hti₀ hv_i₀
          · simp only [Δs', Function.update_of_ne hi]; exact hts i hi
        · exact hv'
      exact hg.perm hperm'.symm
  | @comm_pair_pair_l Γ Δ Θ s t u A B C D c x y hxy hs ht hu hxΘ hyΘ hv =>
    constructor
    · have ⟨hxΔ, hyΔ⟩ := mem_not_ctxVars_of_cons2 ht.ctxValid
      have hv_p : CtxValid (((x, c, A) :: (y, c, B) :: Δ) ++ Θ) :=
        ctxValid_cons2_append hxy hxΔ hyΔ hxΘ hyΘ (ctxValid_drop_left hv)
      simpa [List.append_assoc] using
        HasType.mkLetPair c hxy hs (HasType.pair ht hu hv_p)
          (by simpa [List.append_assoc] using hv)
    · exact HasType.pair (HasType.mkLetPair c hxy hs ht (ctxValid_append_left hv)) hu hv
  | @comm_pair_pair_r Γ Δ Θ s t u A B C D c x y hxy hs ht hu hxΔ hyΔ hv =>
    constructor
    · have ⟨hxΘ, hyΘ⟩ := mem_not_ctxVars_of_cons2 hu.ctxValid
      have h1 : CtxValid ((x, c, A) :: (y, c, B) :: (Δ ++ Θ)) :=
        ctxValid_cons2_append hxy hxΔ hyΔ hxΘ hyΘ (ctxValid_drop_left hv)
      have hp : ((x, c, A) :: (y, c, B) :: (Δ ++ Θ)).Perm
          (Δ ++ (x, c, A) :: (y, c, B) :: Θ) :=
        ((List.perm_middle (a := (y, c, B))).symm.cons _).trans
          (List.perm_middle (a := (x, c, A))).symm
      have htu := (HasType.pair ht hu (ctxValid_of_perm hp h1)).perm hp.symm
      simpa [List.append_assoc] using HasType.mkLetPair c hxy hs htu
        (by simpa [List.append_assoc] using hv)
    · have hv' : CtxValid (Δ ++ (shiftCtx c Γ ++ Θ)) := by
        simpa [List.append_assoc] using ctxValid_swap_prefix hv
      exact (HasType.pair ht (HasType.mkLetPair c hxy hs hu (ctxValid_drop_mid hv)) hv').perm
        (by simpa [List.append_assoc] using
          (List.perm_append_comm (l₁ := Δ) (l₂ := shiftCtx c Γ)).append_right Θ)
  | @comm_pair_letPair_l Γ Δ Θ s t u A B C D E c d x y z w hxy hzw hs ht hu hxΘ hyΘ _ _ _ _ hv =>
    constructor
    · have ⟨hxΔ, hyΔ⟩ := mem_not_ctxVars_of_cons2 ht.ctxValid
      have hv_tu : CtxValid (shiftCtx d ((x, c, A) :: (y, c, B) :: Δ) ++ Θ) := by
        simp only [shiftCtx_cons, List.cons_append]
        exact ctxValid_cons2_append hxy (by simpa using hxΔ) (by simpa using hyΔ) hxΘ hyΘ
          (ctxValid_drop_left hv)
      have htu : HasType chip ((x, d + c, A) :: (y, d + c, B) :: (shiftCtx d Δ ++ Θ))
          (Term.mkLetPair z w t u) E := by
        simpa [shiftCtx_cons] using HasType.mkLetPair d hzw ht hu hv_tu
      simpa [List.append_assoc] using HasType.mkLetPair (d + c) hxy hs htu
        (by simpa [List.append_assoc] using hv)
    · have hv_st : CtxValid (shiftCtx c Γ ++ Δ) := by
        have h1 : CtxValid (shiftCtx (d + c) Γ ++ shiftCtx d Δ) := ctxValid_append_left hv
        have heq : shiftCtx d (shiftCtx c Γ ++ Δ) = shiftCtx (d + c) Γ ++ shiftCtx d Δ := by
          simp [shiftCtx_append, shiftCtx_add]
        exact (ctxValid_shiftCtx_iff d _).mp (heq ▸ h1)
      have hsh : shiftCtx d (shiftCtx c Γ ++ Δ) = shiftCtx (d + c) Γ ++ shiftCtx d Δ := by
        simp [shiftCtx_append, shiftCtx_add]
      simpa [hsh] using HasType.mkLetPair d hzw (HasType.mkLetPair c hxy hs ht hv_st) hu
        (by simpa [hsh] using hv)
  | @comm_pair_letPair_r Γ Δ Θ s t u A B C D E c d x y z w hxy hzw hs ht hu hxΔ hyΔ hzΓ hwΓ hv =>
    have hv_u := hu.ctxValid
    have hx_rest : x ∉ ctxVars ((z, d, C) :: (w, d, D) :: Θ) := by
      have := (ctxValid_cons_iff.mp hv_u).1; exact fun h ↦ this (List.mem_cons_of_mem _ h)
    have hy_rest : y ∉ ctxVars ((z, d, C) :: (w, d, D) :: Θ) :=
      (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp hv_u).2).1
    have hxΘ : x ∉ ctxVars Θ := fun h ↦ hx_rest (by simp [h])
    have hyΘ : y ∉ ctxVars Θ := fun h ↦ hy_rest (by simp [h])
    have ⟨hzΘ, hwΘ⟩ :=
      mem_not_ctxVars_of_cons2 (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp hv_u).2).2
    constructor
    · have hu_sw : HasType chip ((z, d, C) :: (w, d, D) :: (x, c, A) :: (y, c, B) :: Θ) u E := by
        have hp : ((x, c, A) :: (y, c, B) :: (z, d, C) :: (w, d, D) :: Θ).Perm
            ((z, d, C) :: (w, d, D) :: (x, c, A) :: (y, c, B) :: Θ) := by
          have hp1 : ((x, c, A) :: (y, c, B) :: (z, d, C) :: (w, d, D) :: Θ).Perm
              ([(x, c, A), (y, c, B)] ++ [(z, d, C), (w, d, D)] ++ Θ) := List.Perm.refl _
          have hp2 : ([(x, c, A), (y, c, B)] ++ [(z, d, C), (w, d, D)] ++ Θ).Perm
              ([(z, d, C), (w, d, D)] ++ [(x, c, A), (y, c, B)] ++ Θ) :=
            (List.perm_append_comm (l₁ := [(x, c, A), (y, c, B)])).append_right Θ
          exact hp1.trans hp2
        exact hu.perm hp
      have hv_tu : CtxValid (shiftCtx d Δ ++ (x, c, A) :: (y, c, B) :: Θ) := by
        have h1 : CtxValid ((x, c, A) :: (y, c, B) :: (shiftCtx d Δ ++ Θ)) :=
          ctxValid_cons2_append hxy (by simpa using hxΔ) (by simpa using hyΔ) hxΘ hyΘ
            (ctxValid_drop_left hv)
        have hp : ((x, c, A) :: (y, c, B) :: (shiftCtx d Δ ++ Θ)).Perm
            (shiftCtx d Δ ++ (x, c, A) :: (y, c, B) :: Θ) :=
          ((List.perm_middle (a := (y, c, B))).symm.cons _).trans
            (List.perm_middle (a := (x, c, A))).symm
        exact ctxValid_of_perm hp h1
      have htu : HasType chip ((x, c, A) :: (y, c, B) :: (shiftCtx d Δ ++ Θ))
          (Term.mkLetPair z w t u) E := by
        have h0 := HasType.mkLetPair d hzw ht hu_sw hv_tu
        have hp : (shiftCtx d Δ ++ (x, c, A) :: (y, c, B) :: Θ).Perm
            ((x, c, A) :: (y, c, B) :: (shiftCtx d Δ ++ Θ)) :=
          (List.perm_middle (a := (x, c, A))).trans ((List.perm_middle (a := (y, c, B))).cons _)
        exact h0.perm hp
      simpa [List.append_assoc] using HasType.mkLetPair c hxy hs htu
        (by simpa [List.append_assoc] using hv)
    · have hv_su : CtxValid (shiftCtx c Γ ++ (z, d, C) :: (w, d, D) :: Θ) := by
        have h1 : CtxValid ((z, d, C) :: (w, d, D) :: (shiftCtx c Γ ++ Θ)) :=
          ctxValid_cons2_append hzw (by simpa using hzΓ) (by simpa using hwΓ) hzΘ hwΘ
            (ctxValid_drop_mid hv)
        have hp : ((z, d, C) :: (w, d, D) :: (shiftCtx c Γ ++ Θ)).Perm
            (shiftCtx c Γ ++ (z, d, C) :: (w, d, D) :: Θ) :=
          ((List.perm_middle (a := (w, d, D))).symm.cons _).trans
            (List.perm_middle (a := (z, d, C))).symm
        exact ctxValid_of_perm hp h1
      have hsu : HasType chip ((z, d, C) :: (w, d, D) :: (shiftCtx c Γ ++ Θ))
          (Term.mkLetPair x y s u) E := by
        have h0 := HasType.mkLetPair c hxy hs hu hv_su
        have hp : (shiftCtx c Γ ++ (z, d, C) :: (w, d, D) :: Θ).Perm
            ((z, d, C) :: (w, d, D) :: (shiftCtx c Γ ++ Θ)) :=
          (List.perm_middle (a := (z, d, C))).trans ((List.perm_middle (a := (w, d, D))).cons _)
        exact h0.perm hp
      have hv' : CtxValid (shiftCtx d Δ ++ (shiftCtx c Γ ++ Θ)) := by
        simpa [List.append_assoc] using ctxValid_swap_prefix hv
      exact (HasType.mkLetPair d hzw ht hsu hv').perm (by
        simpa [List.append_assoc] using
          (List.perm_append_comm (l₁ := shiftCtx d Δ) (l₂ := shiftCtx c Γ)).append_right Θ)
  | @comm_pair_box Γ Δ s t A B C c d x y hxy hs ht hv =>
    constructor
    · exact HasType.mkLetPair (d + c) hxy hs (by simpa [shiftCtx_cons] using HasType.box d ht) hv
    · have hv' : CtxValid (shiftCtx c Γ ++ Δ) := by
        have heq : shiftCtx d (shiftCtx c Γ ++ Δ) = shiftCtx (d + c) Γ ++ shiftCtx d Δ := by
          simp [shiftCtx_append, shiftCtx_add]
        exact (ctxValid_shiftCtx_iff d _).mp (heq ▸ hv)
      simpa [shiftCtx_append, shiftCtx_add] using HasType.box d (HasType.mkLetPair c hxy hs ht hv')
  | @comm_pair_letBox_l Γ Δ Θ s t u A B C D c d e x y z hxy hs ht hu hxΘ hyΘ _ _ hv =>
    constructor
    · have ⟨hxΔ, hyΔ⟩ := mem_not_ctxVars_of_cons2 ht.ctxValid
      have hv_tu : CtxValid (shiftCtx (e - d) ((x, c, A) :: (y, c, B) :: Δ) ++ Θ) := by
        simp only [shiftCtx_cons, List.cons_append]
        exact ctxValid_cons2_append hxy (by simpa using hxΔ) (by simpa using hyΔ) hxΘ hyΘ
          (ctxValid_drop_left hv)
      have htu : HasType chip ((x, e - d + c, A) :: (y, e - d + c, B) :: (shiftCtx (e - d) Δ ++ Θ))
          (Term.mkLetBox d z t u) D := by
        simpa [shiftCtx_cons] using HasType.mkLetBox d e ht hu hv_tu
      simpa [List.append_assoc] using HasType.mkLetPair (e - d + c) hxy hs htu
        (by simpa [List.append_assoc] using hv)
    · have hv_st : CtxValid (shiftCtx c Γ ++ Δ) := by
        have h1 : CtxValid (shiftCtx (e - d + c) Γ ++ shiftCtx (e - d) Δ) :=
          ctxValid_append_left hv
        have heq : shiftCtx (e - d) (shiftCtx c Γ ++ Δ) =
            shiftCtx (e - d + c) Γ ++ shiftCtx (e - d) Δ := by
          simp [shiftCtx_append, shiftCtx_add]
        exact (ctxValid_shiftCtx_iff (e - d) _).mp (heq ▸ h1)
      have hsh : shiftCtx (e - d) (shiftCtx c Γ ++ Δ) =
          shiftCtx (e - d + c) Γ ++ shiftCtx (e - d) Δ := by
        simp [shiftCtx_append, shiftCtx_add]
      simpa [hsh] using HasType.mkLetBox d e (HasType.mkLetPair c hxy hs ht hv_st) hu
        (by simpa [hsh] using hv)
  | @comm_pair_letBox_r Γ Δ Θ s t u A B C D c d e x y z hxy hs ht hu hxΔ hyΔ hzΓ hv =>
    have hv_u := hu.ctxValid
    have hx_rest : x ∉ ctxVars ((z, e, C) :: Θ) := by
      have := (ctxValid_cons_iff.mp hv_u).1; exact fun h ↦ this (List.mem_cons_of_mem _ h)
    have hy_rest : y ∉ ctxVars ((z, e, C) :: Θ) :=
      (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp hv_u).2).1
    have hxΘ : x ∉ ctxVars Θ := fun h ↦ hx_rest (by simp [h])
    have hyΘ : y ∉ ctxVars Θ := fun h ↦ hy_rest (by simp [h])
    have hzΘ := mem_not_ctxVars_of_cons (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp hv_u).2).2
    constructor
    · have hu_sw : HasType chip ((z, e, C) :: (x, c, A) :: (y, c, B) :: Θ) u D :=
        hu.perm (List.perm_middle (a := (z, e, C)) (l₁ := [(x, c, A), (y, c, B)]) (l₂ := Θ))
      have hv_tu : CtxValid (shiftCtx (e - d) Δ ++ (x, c, A) :: (y, c, B) :: Θ) := by
        have h1 : CtxValid ((x, c, A) :: (y, c, B) :: (shiftCtx (e - d) Δ ++ Θ)) :=
          ctxValid_cons2_append hxy (by simpa using hxΔ) (by simpa using hyΔ) hxΘ hyΘ
            (ctxValid_drop_left hv)
        have hp : ((x, c, A) :: (y, c, B) :: (shiftCtx (e - d) Δ ++ Θ)).Perm
            (shiftCtx (e - d) Δ ++ (x, c, A) :: (y, c, B) :: Θ) :=
          ((List.perm_middle (a := (y, c, B))).symm.cons _).trans
            (List.perm_middle (a := (x, c, A))).symm
        exact ctxValid_of_perm hp h1
      have htu : HasType chip ((x, c, A) :: (y, c, B) :: (shiftCtx (e - d) Δ ++ Θ))
          (Term.mkLetBox d z t u) D := by
        have h0 := HasType.mkLetBox d e ht hu_sw hv_tu
        have hp : (shiftCtx (e - d) Δ ++ (x, c, A) :: (y, c, B) :: Θ).Perm
            ((x, c, A) :: (y, c, B) :: (shiftCtx (e - d) Δ ++ Θ)) :=
          (List.perm_middle (a := (x, c, A))).trans ((List.perm_middle (a := (y, c, B))).cons _)
        exact h0.perm hp
      simpa [List.append_assoc] using HasType.mkLetPair c hxy hs htu
        (by simpa [List.append_assoc] using hv)
    · have hv_su : CtxValid (shiftCtx c Γ ++ (z, e, C) :: Θ) :=
        ctxValid_of_perm List.perm_middle.symm
          (ctxValid_cons_append (by simpa using hzΓ) hzΘ (ctxValid_drop_mid hv))
      have hsu : HasType chip ((z, e, C) :: (shiftCtx c Γ ++ Θ)) (Term.mkLetPair x y s u) D :=
        (HasType.mkLetPair c hxy hs hu hv_su).perm List.perm_middle
      have hv' : CtxValid (shiftCtx (e - d) Δ ++ (shiftCtx c Γ ++ Θ)) := by
        simpa [List.append_assoc] using ctxValid_swap_prefix hv
      exact (HasType.mkLetBox d e ht hsu hv').perm (by
        simpa [List.append_assoc] using
          (List.perm_append_comm (l₁ := shiftCtx (e - d) Δ) (l₂ := shiftCtx c Γ)).append_right Θ)
  -- Group 3: `let box d z` outer
  | @comm_box_letUnit_l Γ Δ Θ s t u A B d c f z hs ht hu hzΘ hv =>
    constructor
    · have hzΔ := mem_not_ctxVars_of_cons ht.ctxValid
      have hv_tu : CtxValid (shiftCtx f ((z, c, A) :: Δ) ++ Θ) := by
        simp only [shiftCtx_cons, List.cons_append]
        exact ctxValid_cons_append (by simpa using hzΔ) hzΘ (ctxValid_drop_left hv)
      have htu : HasType chip ((z, f + c, A) :: (shiftCtx f Δ ++ Θ)) (.letUnit t u) B := by
        simpa [shiftCtx_cons] using HasType.letUnit f ht hu hv_tu
      simpa [List.append_assoc] using HasType.mkLetBox d (f + c) hs htu
        (by simpa [List.append_assoc] using hv)
    · have hv_st : CtxValid (shiftCtx (c - d) Γ ++ Δ) := by
        have h1 : CtxValid (shiftCtx (f + c - d) Γ ++ shiftCtx f Δ) := ctxValid_append_left hv
        have heq : shiftCtx f (shiftCtx (c - d) Γ ++ Δ) =
            shiftCtx (f + c - d) Γ ++ shiftCtx f Δ := by
          simp only [shiftCtx_append, shiftCtx_add]; congr 2; omega
        exact (ctxValid_shiftCtx_iff f _).mp (heq ▸ h1)
      have hsh : shiftCtx f (shiftCtx (c - d) Γ ++ Δ) =
          shiftCtx (f + c - d) Γ ++ shiftCtx f Δ := by
        simp only [shiftCtx_append, shiftCtx_add]; congr 2; omega
      simpa [hsh] using HasType.letUnit f (HasType.mkLetBox d c hs ht hv_st) hu
        (by simpa [hsh] using hv)
  | @comm_box_letUnit_r Γ Δ Θ s t u A B d c f z hs ht hu hzΔ hv =>
    constructor
    · have hzΘ := mem_not_ctxVars_of_cons hu.ctxValid
      have hv_tu : CtxValid (shiftCtx f Δ ++ (z, c, A) :: Θ) :=
        ctxValid_of_perm List.perm_middle.symm
          (ctxValid_cons_append (by simpa using hzΔ) hzΘ (ctxValid_drop_left hv))
      have htu : HasType chip ((z, c, A) :: (shiftCtx f Δ ++ Θ)) (.letUnit t u) B :=
        (HasType.letUnit f ht hu hv_tu).perm List.perm_middle
      simpa [List.append_assoc] using HasType.mkLetBox d c hs htu
        (by simpa [List.append_assoc] using hv)
    · have hv' : CtxValid (shiftCtx f Δ ++ (shiftCtx (c - d) Γ ++ Θ)) := by
        simpa [List.append_assoc] using ctxValid_swap_prefix hv
      exact (HasType.letUnit f ht (HasType.mkLetBox d c hs hu (ctxValid_drop_mid hv)) hv').perm
        (by simpa [List.append_assoc] using
          (List.perm_append_comm (l₁ := shiftCtx f Δ) (l₂ := shiftCtx (c - d) Γ)).append_right Θ)
  | @comm_box_gate g i₀ Γ Δs s ts A d c z hs hti₀ hts hdisj hv =>
    let dg : ℤ := -(chip.duration g : ℤ)
    constructor
    · let Δs_l : Fin (chip.arity g) → Ctx chip := Function.update Δs i₀ ((z, c, A) :: Δs i₀)
      have hperm := concatCtx_update_perm (fun i ↦ shiftCtx dg (Δs i)) i₀ [(z, dg + c, A)]
      have hfun : (fun i ↦ shiftCtx dg (Δs_l i)) =
          Function.update (fun i ↦ shiftCtx dg (Δs i)) i₀
            ([(z, dg + c, A)] ++ shiftCtx dg (Δs i₀)) := by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp [Δs_l]
        · simp [Δs_l, Function.update_of_ne hi]
      have hperm' : ((z, dg + c, A) :: concatCtx fun i ↦ shiftCtx dg (Δs i)).Perm
          (concatCtx fun i ↦ shiftCtx dg (Δs_l i)) := hfun ▸ hperm
      have hzΔ₀ := mem_not_ctxVars_of_cons hti₀.ctxValid
      have hz_all : z ∉ ctxVars (concatCtx fun i ↦ shiftCtx dg (Δs i)) := by
        rw [ctxVars_concatCtx, List.mem_flatten]
        rintro ⟨l, hl, hzl⟩
        rw [List.mem_ofFn] at hl
        rcases hl with ⟨i, rfl⟩
        rw [ctxVars_shiftCtx] at hzl
        by_cases hi : i = i₀
        · subst hi; exact hzΔ₀ hzl
        · exact hdisj i hi hzl
      have hv_l : CtxValid ((z, dg + c, A) :: concatCtx fun i ↦ shiftCtx dg (Δs i)) :=
        ctxValid_cons_iff.mpr ⟨hz_all, ctxValid_append_right hv⟩
      have hgate : HasType chip ((z, dg + c, A) :: concatCtx fun i ↦ shiftCtx dg (Δs i))
          (.gate g ts) (gateOutTy g) := by
        refine (HasType.gate g Δs_l ts ?_ (ctxValid_of_perm hperm' hv_l)).perm hperm'.symm
        intro i
        by_cases hi : i = i₀
        · subst hi; simpa [Δs_l] using hti₀
        · simp only [Δs_l, Function.update_of_ne hi]; exact hts i hi
      exact HasType.mkLetBox d (dg + c) hs hgate hv
    · let Δs' : Fin (chip.arity g) → Ctx chip :=
        Function.update Δs i₀ (shiftCtx (c - d) Γ ++ Δs i₀)
      have hperm := concatCtx_update_perm (fun i ↦ shiftCtx dg (Δs i)) i₀
        (shiftCtx (dg + c - d) Γ)
      have hfun : (fun i ↦ shiftCtx dg (Δs' i)) =
          Function.update (fun i ↦ shiftCtx dg (Δs i)) i₀
            (shiftCtx (dg + c - d) Γ ++ shiftCtx dg (Δs i₀)) := by
        funext i
        by_cases hi : i = i₀
        · subst hi
          simp only [Δs', Function.update_self, shiftCtx_append, shiftCtx_add]
          congr 2; omega
        · simp [Δs', Function.update_of_ne hi]
      have hperm' : (shiftCtx (dg + c - d) Γ ++ concatCtx fun i ↦ shiftCtx dg (Δs i)).Perm
          (concatCtx fun i ↦ shiftCtx dg (Δs' i)) := hfun ▸ hperm
      have hv' : CtxValid (concatCtx fun i ↦ shiftCtx dg (Δs' i)) := ctxValid_of_perm hperm' hv
      have hv_i₀ : CtxValid (shiftCtx (c - d) Γ ++ Δs i₀) := by
        have h1 := ctxValid_of_concat_elem hv' i₀
        rw [ctxValid_shiftCtx_iff] at h1
        simpa [Δs'] using h1
      have hg : HasType chip (concatCtx fun i ↦ shiftCtx dg (Δs' i))
          (.gate g (Function.update ts i₀ (Term.mkLetBox d z s (ts i₀)))) (gateOutTy g) := by
        apply HasType.gate g Δs'
        · intro i
          by_cases hi : i = i₀
          · subst hi; simpa [Δs'] using HasType.mkLetBox d c hs hti₀ hv_i₀
          · simp only [Δs', Function.update_of_ne hi]; exact hts i hi
        · exact hv'
      exact hg.perm hperm'.symm
  | @comm_box_pair_l Γ Δ Θ s t u A B C d c z hs ht hu hzΘ hv =>
    constructor
    · have hzΔ := mem_not_ctxVars_of_cons ht.ctxValid
      have hv_p : CtxValid (((z, c, A) :: Δ) ++ Θ) :=
        ctxValid_cons_append hzΔ hzΘ (ctxValid_drop_left hv)
      simpa [List.append_assoc] using
        HasType.mkLetBox d c hs (HasType.pair ht hu hv_p)
          (by simpa [List.append_assoc] using hv)
    · exact HasType.pair (HasType.mkLetBox d c hs ht (ctxValid_append_left hv)) hu hv
  | @comm_box_pair_r Γ Δ Θ s t u A B C d c z hs ht hu hzΔ hv =>
    constructor
    · have hzΘ := mem_not_ctxVars_of_cons hu.ctxValid
      have hv_p : CtxValid (Δ ++ (z, c, A) :: Θ) :=
        ctxValid_of_perm List.perm_middle.symm
          (ctxValid_cons_append hzΔ hzΘ (ctxValid_drop_left hv))
      have htu := (HasType.pair ht hu hv_p).perm List.perm_middle
      simpa [List.append_assoc] using HasType.mkLetBox d c hs htu
        (by simpa [List.append_assoc] using hv)
    · have hv' : CtxValid (Δ ++ (shiftCtx (c - d) Γ ++ Θ)) := by
        simpa [List.append_assoc] using ctxValid_swap_prefix hv
      exact (HasType.pair ht (HasType.mkLetBox d c hs hu (ctxValid_drop_mid hv)) hv').perm
        (by simpa [List.append_assoc] using
          (List.perm_append_comm (l₁ := Δ) (l₂ := shiftCtx (c - d) Γ)).append_right Θ)
  | @comm_box_letPair_l Γ Δ Θ s t u A B C D d c f z x y hxy hs ht hu hzΘ _ _ hv =>
    constructor
    · have hzΔ := mem_not_ctxVars_of_cons ht.ctxValid
      have hv_tu : CtxValid (shiftCtx f ((z, c, A) :: Δ) ++ Θ) := by
        simp only [shiftCtx_cons, List.cons_append]
        exact ctxValid_cons_append (by simpa using hzΔ) hzΘ (ctxValid_drop_left hv)
      have htu : HasType chip ((z, f + c, A) :: (shiftCtx f Δ ++ Θ))
          (Term.mkLetPair x y t u) D := by
        simpa [shiftCtx_cons] using HasType.mkLetPair f hxy ht hu hv_tu
      simpa [List.append_assoc] using HasType.mkLetBox d (f + c) hs htu
        (by simpa [List.append_assoc] using hv)
    · have hv_st : CtxValid (shiftCtx (c - d) Γ ++ Δ) := by
        have h1 : CtxValid (shiftCtx (f + c - d) Γ ++ shiftCtx f Δ) := ctxValid_append_left hv
        have heq : shiftCtx f (shiftCtx (c - d) Γ ++ Δ) =
            shiftCtx (f + c - d) Γ ++ shiftCtx f Δ := by
          simp only [shiftCtx_append, shiftCtx_add]; congr 2; omega
        exact (ctxValid_shiftCtx_iff f _).mp (heq ▸ h1)
      have hsh : shiftCtx f (shiftCtx (c - d) Γ ++ Δ) =
          shiftCtx (f + c - d) Γ ++ shiftCtx f Δ := by
        simp only [shiftCtx_append, shiftCtx_add]; congr 2; omega
      simpa [hsh] using HasType.mkLetPair f hxy (HasType.mkLetBox d c hs ht hv_st) hu
        (by simpa [hsh] using hv)
  | @comm_box_letPair_r Γ Δ Θ s t u A B C D d c f z x y hxy hs ht hu hzΔ hxΓ hyΓ hv =>
    have hv_u := hu.ctxValid
    have hzΘ : z ∉ ctxVars Θ := fun h ↦
      (ctxValid_cons_iff.mp hv_u).1 (by simp [h])
    have ⟨hxΘ, hyΘ⟩ := mem_not_ctxVars_of_cons2 (ctxValid_cons_iff.mp hv_u).2
    constructor
    · have hu_sw : HasType chip ((x, f, B) :: (y, f, C) :: (z, c, A) :: Θ) u D :=
        hu.perm (List.perm_middle (a := (z, c, A)) (l₁ := [(x, f, B), (y, f, C)]) (l₂ := Θ)).symm
      have hv_tu : CtxValid (shiftCtx f Δ ++ (z, c, A) :: Θ) :=
        ctxValid_of_perm List.perm_middle.symm
          (ctxValid_cons_append (by simpa using hzΔ) hzΘ (ctxValid_drop_left hv))
      have htu : HasType chip ((z, c, A) :: (shiftCtx f Δ ++ Θ)) (Term.mkLetPair x y t u) D :=
        (HasType.mkLetPair f hxy ht hu_sw hv_tu).perm List.perm_middle
      simpa [List.append_assoc] using HasType.mkLetBox d c hs htu
        (by simpa [List.append_assoc] using hv)
    · have hv_su : CtxValid (shiftCtx (c - d) Γ ++ (x, f, B) :: (y, f, C) :: Θ) := by
        have h1 : CtxValid ((x, f, B) :: (y, f, C) :: (shiftCtx (c - d) Γ ++ Θ)) :=
          ctxValid_cons2_append hxy (by simpa using hxΓ) (by simpa using hyΓ) hxΘ hyΘ
            (ctxValid_drop_mid hv)
        have hp : ((x, f, B) :: (y, f, C) :: (shiftCtx (c - d) Γ ++ Θ)).Perm
            (shiftCtx (c - d) Γ ++ (x, f, B) :: (y, f, C) :: Θ) :=
          ((List.perm_middle (a := (y, f, C))).symm.cons _).trans
            (List.perm_middle (a := (x, f, B))).symm
        exact ctxValid_of_perm hp h1
      have hsu : HasType chip ((x, f, B) :: (y, f, C) :: (shiftCtx (c - d) Γ ++ Θ))
          (Term.mkLetBox d z s u) D := by
        have h0 := HasType.mkLetBox d c hs hu hv_su
        have hp : (shiftCtx (c - d) Γ ++ (x, f, B) :: (y, f, C) :: Θ).Perm
            ((x, f, B) :: (y, f, C) :: (shiftCtx (c - d) Γ ++ Θ)) :=
          (List.perm_middle (a := (x, f, B))).trans ((List.perm_middle (a := (y, f, C))).cons _)
        exact h0.perm hp
      have hv' : CtxValid (shiftCtx f Δ ++ (shiftCtx (c - d) Γ ++ Θ)) := by
        simpa [List.append_assoc] using ctxValid_swap_prefix hv
      exact (HasType.mkLetPair f hxy ht hsu hv').perm (by
        simpa [List.append_assoc] using
          (List.perm_append_comm (l₁ := shiftCtx f Δ) (l₂ := shiftCtx (c - d) Γ)).append_right Θ)
  | @comm_box_box Γ Δ s t A B d e c z hs ht hv =>
    constructor
    · exact HasType.mkLetBox d (e + c) hs (by simpa [shiftCtx_cons] using HasType.box e ht) hv
    · have hv' : CtxValid (shiftCtx (c - d) Γ ++ Δ) := by
        have heq : shiftCtx e (shiftCtx (c - d) Γ ++ Δ) =
            shiftCtx (e + c - d) Γ ++ shiftCtx e Δ := by
          simp only [shiftCtx_append, shiftCtx_add]; congr 2; omega
        exact (ctxValid_shiftCtx_iff e _).mp (heq ▸ hv)
      have hsh : shiftCtx e (shiftCtx (c - d) Γ ++ Δ) =
          shiftCtx (e + c - d) Γ ++ shiftCtx e Δ := by
        simp only [shiftCtx_append, shiftCtx_add]; congr 2; omega
      simpa [hsh] using HasType.box e (HasType.mkLetBox d c hs ht hv')
  | @comm_box_letBox_l Γ Δ Θ s t u A B C d e c f z x hs ht hu hzΘ _ hv =>
    constructor
    · have hzΔ := mem_not_ctxVars_of_cons ht.ctxValid
      have hv_tu : CtxValid (shiftCtx (f - e) ((z, c, A) :: Δ) ++ Θ) := by
        simp only [shiftCtx_cons, List.cons_append]
        exact ctxValid_cons_append (by simpa using hzΔ) hzΘ (ctxValid_drop_left hv)
      have htu : HasType chip ((z, f - e + c, A) :: (shiftCtx (f - e) Δ ++ Θ))
          (Term.mkLetBox e x t u) C := by
        simpa [shiftCtx_cons] using HasType.mkLetBox e f ht hu hv_tu
      simpa [List.append_assoc] using HasType.mkLetBox d (f - e + c) hs htu
        (by simpa [List.append_assoc] using hv)
    · have hv_st : CtxValid (shiftCtx (c - d) Γ ++ Δ) := by
        have h1 : CtxValid (shiftCtx (f - e + c - d) Γ ++ shiftCtx (f - e) Δ) :=
          ctxValid_append_left hv
        have heq : shiftCtx (f - e) (shiftCtx (c - d) Γ ++ Δ) =
            shiftCtx (f - e + c - d) Γ ++ shiftCtx (f - e) Δ := by
          simp only [shiftCtx_append, shiftCtx_add]; congr 2; omega
        exact (ctxValid_shiftCtx_iff (f - e) _).mp (heq ▸ h1)
      have hsh : shiftCtx (f - e) (shiftCtx (c - d) Γ ++ Δ) =
          shiftCtx (f - e + c - d) Γ ++ shiftCtx (f - e) Δ := by
        simp only [shiftCtx_append, shiftCtx_add]; congr 2; omega
      simpa [hsh] using HasType.mkLetBox e f (HasType.mkLetBox d c hs ht hv_st) hu
        (by simpa [hsh] using hv)
  | @comm_box_letBox_r Γ Δ Θ s t u A B C d e c f z x hs ht hu hzΔ hxΓ hv =>
    have hv_u := hu.ctxValid
    have hzΘ : z ∉ ctxVars Θ := fun h ↦ (ctxValid_cons_iff.mp hv_u).1 (by simp [h])
    have hxΘ := mem_not_ctxVars_of_cons (ctxValid_cons_iff.mp hv_u).2
    constructor
    · have hu_sw : HasType chip ((x, f, B) :: (z, c, A) :: Θ) u C :=
        hu.perm (List.Perm.swap _ _ _)
      have hv_tu : CtxValid (shiftCtx (f - e) Δ ++ (z, c, A) :: Θ) :=
        ctxValid_of_perm List.perm_middle.symm
          (ctxValid_cons_append (by simpa using hzΔ) hzΘ (ctxValid_drop_left hv))
      have htu : HasType chip ((z, c, A) :: (shiftCtx (f - e) Δ ++ Θ))
          (Term.mkLetBox e x t u) C :=
        (HasType.mkLetBox e f ht hu_sw hv_tu).perm List.perm_middle
      simpa [List.append_assoc] using HasType.mkLetBox d c hs htu
        (by simpa [List.append_assoc] using hv)
    · have hv_su : CtxValid (shiftCtx (c - d) Γ ++ (x, f, B) :: Θ) :=
        ctxValid_of_perm List.perm_middle.symm
          (ctxValid_cons_append (by simpa using hxΓ) hxΘ (ctxValid_drop_mid hv))
      have hsu : HasType chip ((x, f, B) :: (shiftCtx (c - d) Γ ++ Θ))
          (Term.mkLetBox d z s u) C :=
        (HasType.mkLetBox d c hs hu hv_su).perm List.perm_middle
      have hv' : CtxValid (shiftCtx (f - e) Δ ++ (shiftCtx (c - d) Γ ++ Θ)) := by
        simpa [List.append_assoc] using ctxValid_swap_prefix hv
      exact (HasType.mkLetBox e f ht hsu hv').perm (by
        simpa [List.append_assoc] using
          (List.perm_append_comm (l₁ := shiftCtx (f - e) Δ)
            (l₂ := shiftCtx (c - d) Γ)).append_right Θ)

/-- Proposition 3 (`main.tex:274-276`): if `Γ ⊢ s = t : A` then `Γ ⊢ s : A` and `Γ ⊢ t : A`. -/
theorem hasType_both {Γ : Ctx chip} {s t : Term chip} {A : Ty chip}
    (h : DefEq chip Γ s t A) : HasType chip Γ s A ∧ HasType chip Γ t A :=
  hasType_both_aux h

/-- Left projection of Proposition 3 (`main.tex:274-276`). -/
theorem hasType_left {Γ : Ctx chip} {s t : Term chip} {A : Ty chip}
    (h : DefEq chip Γ s t A) : HasType chip Γ s A :=
  (hasType_both h).1

/-- Right projection of Proposition 3 (`main.tex:274-276`). -/
theorem hasType_right {Γ : Ctx chip} {s t : Term chip} {A : Ty chip}
    (h : DefEq chip Γ s t A) : HasType chip Γ t A :=
  (hasType_both h).2

lemma mkLetPair_cong {Γ Δ : Ctx chip} {s₁ s₂ t₁ t₂ : Term chip} {A B C : Ty chip} (d : ℤ)
    {x y : Var} (hxy : x ≠ y)
    (hs : DefEq chip Γ s₁ s₂ (.tensor A B))
    (ht : DefEq chip ((x, d, A) :: (y, d, B) :: Δ) t₁ t₂ C)
    (hv : CtxValid (shiftCtx d Γ ++ Δ)) :
    DefEq chip (shiftCtx d Γ ++ Δ) (Term.mkLetPair x y s₁ t₁) (Term.mkLetPair x y s₂ t₂) C := by
  have h1 := ht.hasType_left
  have h2 := ht.hasType_right
  have ⟨hxΔ, hyΔ⟩ := mem_not_ctxVars_of_cons2 h1.ctxValid
  have hx₁ : x ∉ Term.fvSet (Term.closeRec 1 y (Term.closeRec 0 x t₁)) :=
    fun h ↦ Term.notMem_fvSet_closeRec 0 x t₁ (Term.fvSet_closeRec_subset 1 y _ h)
  have hy₁ : y ∉ Term.fvSet (Term.closeRec 1 y (Term.closeRec 0 x t₁)) :=
    Term.notMem_fvSet_closeRec 1 y _
  have hx₂ : x ∉ Term.fvSet (Term.closeRec 1 y (Term.closeRec 0 x t₂)) :=
    fun h ↦ Term.notMem_fvSet_closeRec 0 x t₂ (Term.fvSet_closeRec_subset 1 y _ h)
  have hy₂ : y ∉ Term.fvSet (Term.closeRec 1 y (Term.closeRec 0 x t₂)) :=
    Term.notMem_fvSet_closeRec 1 y _
  refine DefEq.letPair_cong d x y hxy hx₁ hy₁ hx₂ hy₂ hxΔ hyΔ hs ?_ hv
  rwa [Term.open2_close2_self h1.lc, Term.open2_close2_self h2.lc]

lemma mkLetBox_cong {Γ Δ : Ctx chip} {s₁ s₂ t₁ t₂ : Term chip} {A B : Ty chip} (d e : ℤ)
    {x : Var} (hs : DefEq chip Γ s₁ s₂ (.box d A))
    (ht : DefEq chip ((x, e, A) :: Δ) t₁ t₂ B)
    (hv : CtxValid (shiftCtx (e - d) Γ ++ Δ)) :
    DefEq chip (shiftCtx (e - d) Γ ++ Δ) (Term.mkLetBox d x s₁ t₁) (Term.mkLetBox d x s₂ t₂) B := by
  have h1 := ht.hasType_left
  have h2 := ht.hasType_right
  have hxΔ := mem_not_ctxVars_of_cons h1.ctxValid
  have hx₁ : x ∉ Term.fvSet (Term.closeRec 0 x t₁) := Term.notMem_fvSet_closeRec 0 x t₁
  have hx₂ : x ∉ Term.fvSet (Term.closeRec 0 x t₂) := Term.notMem_fvSet_closeRec 0 x t₂
  refine DefEq.letBox_cong d e x hx₁ hx₂ hxΔ hs ?_ hv
  rw [Term.open1_eq, Term.openRec_closeRec_self h1.lc,
    Term.open1_eq, Term.openRec_closeRec_self h2.lc]
  exact ht

private lemma notMem_ctxVars_renameCtx (σ : Equiv.Perm Var) {x : Var} {Γ : Ctx chip}
    (hx : x ∉ ctxVars Γ) : σ x ∉ ctxVars (renameCtx σ Γ) := by
  rw [ctxVars_renameCtx, List.mem_map]
  rintro ⟨z, hz, heq⟩
  exact hx (σ.injective heq ▸ hz)

private lemma rename_update {α : Type*} [DecidableEq α] (σ : Equiv.Perm Var)
    (ts : α → Term chip) (i₀ : α) (u : Term chip) :
    (fun i ↦ Term.rename σ (Function.update ts i₀ u i)) =
      Function.update (fun i ↦ Term.rename σ (ts i)) i₀ (Term.rename σ u) := by
  funext i
  by_cases hi : i = i₀
  · subst hi; simp
  · simp [Function.update_of_ne hi]

end DefEq

end Papers.arxiv_2510_03130
