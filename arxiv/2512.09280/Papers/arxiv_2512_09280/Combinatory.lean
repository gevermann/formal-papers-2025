module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Ramos, Anjolina Oliveira, Ruy de
   Queiroz, Tiago de Veras, "A Modular Lean 4 Framework for Confluence and Strong Normalization
   of Lambda Calculi with Products and Sums", arXiv:2512.09280,
   https://arxiv.org/abs/2512.09280. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09280.Rewriting

/-!
# Combinatory Logic (S, K) Confluence via Parallel Reduction

This module formalizes Section 4.2 (`main.tex:329-335`) of `arXiv:2512.09280`: combinatory logic
with combinators `S` and `K` (`M ::= S | K | M N`, rules `K x y → x` and
`S x y z → x z (y z)`), parallel reduction, complete development, the one-step diamond property,
and Church-Rosser confluence via `Rewriting.confluent_of_sandwich_diamond`.

## Main definitions

* `Term`: combinatory logic terms (`S`, `K`, `app`).
* `Step`, `ParRed`, `complete`: single-step reduction, parallel reduction, and complete
  development.

## Main results

* `parRed_complete`: Takahashi's complete development theorem for SK combinatory logic.
* `parRed_diamond`, `parRed_confluent`: diamond property and confluence of parallel reduction.
* `step_confluent`: confluence of SK combinatory reduction (`main.tex:329-335`).
-/

public section

namespace Papers.arxiv_2512_09280.Combinatory

open Papers.arxiv_2512_09280.Rewriting

/-- Combinatory logic terms over the `S` and `K` basis (`main.tex:332`). -/
public inductive Term : Type where
  /-- The `S` combinator (`S x y z → x z (y z)`). -/
  | S : Term
  /-- The `K` combinator (`K x y → x`). -/
  | K : Term
  /-- Application `M N`. -/
  | app (M N : Term) : Term
  deriving DecidableEq, Repr

/-- Single-step weak reduction in SK combinatory logic (`main.tex:333-334`). -/
public inductive Step : Term → Term → Prop where
  /-- `K x y → x`. -/
  | redK (x y : Term) : Step (.app (.app .K x) y) x
  /-- `S x y z → x z (y z)`. -/
  | redS (x y z : Term) : Step (.app (.app (.app .S x) y) z) (.app (.app x z) (.app y z))
  /-- Left congruence for application. -/
  | appL {M M' : Term} (N : Term) : Step M M' → Step (.app M N) (.app M' N)
  /-- Right congruence for application. -/
  | appR (M : Term) {N N' : Term} : Step N N' → Step (.app M N) (.app M N')

/-- Parallel reduction for SK combinatory logic. -/
public inductive ParRed : Term → Term → Prop where
  /-- Reflexivity on `S`. -/
  | S : ParRed .S .S
  /-- Reflexivity on `K`. -/
  | K : ParRed .K .K
  /-- Parallel congruence on applications. -/
  | app {M M' N N' : Term} : ParRed M M' → ParRed N N' → ParRed (.app M N) (.app M' N')
  /-- Parallel `K`-contraction. -/
  | redK {x x' y : Term} : ParRed x x' → ParRed (.app (.app .K x) y) x'
  /-- Parallel `S`-contraction. -/
  | redS {x x' y y' z z' : Term} : ParRed x x' → ParRed y y' → ParRed z z' →
      ParRed (.app (.app (.app .S x) y) z) (.app (.app x' z') (.app y' z'))

/-- Complete development contracting all simultaneous SK redexes. -/
@[expose] public def complete : Term → Term
  | .S => .S
  | .K => .K
  | .app (.app .K x) _ => complete x
  | .app (.app (.app .S x) y) z =>
    .app (.app (complete x) (complete z)) (.app (complete y) (complete z))
  | .app M N => .app (complete M) (complete N)

/-- Reflexivity of parallel reduction. -/
public theorem parRed_refl (M : Term) : ParRed M M := by
  induction M with
  | S => exact .S
  | K => exact .K
  | app M N ihM ihN => exact .app ihM ihN

private lemma parRed_K_inv {M : Term} (h : ParRed .K M) : M = .K := by
  cases h; rfl

private lemma parRed_S_inv {M : Term} (h : ParRed .S M) : M = .S := by
  cases h; rfl

private lemma parRed_Ka_inv {x M : Term} (h : ParRed (.app .K x) M) :
    ∃ x', M = .app .K x' ∧ ParRed x x' := by
  cases h with
  | app hK hx =>
    obtain rfl := parRed_K_inv hK
    exact ⟨_, rfl, hx⟩

private lemma parRed_Sa_inv {x M : Term} (h : ParRed (.app .S x) M) :
    ∃ x', M = .app .S x' ∧ ParRed x x' := by
  cases h with
  | app hS hx =>
    obtain rfl := parRed_S_inv hS
    exact ⟨_, rfl, hx⟩

private lemma parRed_Sab_inv {x y M : Term} (h : ParRed (.app (.app .S x) y) M) :
    ∃ x' y', M = .app (.app .S x') y' ∧ ParRed x x' ∧ ParRed y y' := by
  cases h with
  | app hSx hy =>
    obtain ⟨x', rfl, hx⟩ := parRed_Sa_inv hSx
    exact ⟨x', _, rfl, hx, hy⟩

/-- Takahashi's complete development theorem for SK combinatory logic. -/
public theorem parRed_complete {M N : Term} (h : ParRed M N) : ParRed N (complete M) := by
  induction h with
  | S => exact .S
  | K => exact .K
  | redK _ ihx => exact ihx
  | redS _ _ _ ihx ihy ihz => exact .app (.app ihx ihz) (.app ihy ihz)
  | @app M₁ M₁' N₁ N₁' hM hN ihM ihN =>
    cases M₁ with
    | S =>
      obtain rfl := parRed_S_inv hM
      exact .app .S ihN
    | K =>
      obtain rfl := parRed_K_inv hM
      exact .app .K ihN
    | app A B =>
      cases A with
      | K =>
        obtain ⟨x', rfl, hx⟩ := parRed_Ka_inv hM
        have ihx : ParRed x' (complete B) := by
          cases ihM with
          | app _ hx' => exact hx'
        exact .redK ihx
      | S =>
        obtain ⟨x', rfl, hx⟩ := parRed_Sa_inv hM
        exact .app ihM ihN
      | app C D =>
        cases C with
        | S =>
          obtain ⟨x', y', rfl, hx, hy⟩ := parRed_Sab_inv hM
          have ihxy : ParRed x' (complete D) ∧ ParRed y' (complete B) := by
            cases ihM with
            | app hSx' hy' =>
              cases hSx' with
              | app _ hx' => exact ⟨hx', hy'⟩
          exact .redS ihxy.1 ihxy.2 ihN
        | K => exact .app ihM ihN
        | app E F => exact .app ihM ihN

/-- Parallel reduction on SK terms satisfies the one-step diamond property. -/
public theorem parRed_diamond : OneStepDiamond ParRed := by
  intro M N₁ N₂ h1 h2
  exact ⟨complete M, parRed_complete h1, parRed_complete h2⟩

/-- Parallel reduction on SK terms is confluent. -/
public theorem parRed_confluent : Confluent ParRed :=
  confluent_of_diamond parRed_diamond

/-- Single-step SK reduction implies parallel reduction. -/
public theorem step_le_parRed {M N : Term} (h : Step M N) : ParRed M N := by
  induction h with
  | redK x y => exact .redK (parRed_refl x)
  | redS x y z => exact .redS (parRed_refl x) (parRed_refl y) (parRed_refl z)
  | appL N _ ih => exact .app ih (parRed_refl N)
  | appR M _ ih => exact .app (parRed_refl M) ih

private lemma stepStar_appL {M M' : Term} (N : Term) (h : Star Step M M') :
    Star Step (.app M N) (.app M' N) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.appL N hstep)

private lemma stepStar_appR (M : Term) {N N' : Term} (h : Star Step N N') :
    Star Step (.app M N) (.app M N') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.appR M hstep)

/-- Parallel reduction on SK terms is contained in multi-step SK reduction. -/
public theorem parRed_le_stepStar {M N : Term} (h : ParRed M N) : Star Step M N := by
  induction h with
  | S => exact .refl
  | K => exact .refl
  | app _ _ ih₁ ih₂ => exact (stepStar_appL _ ih₁).trans (stepStar_appR _ ih₂)
  | @redK x x' y _ ihx => exact (stepStar_appL y (stepStar_appR .K ihx)).tail (.redK x' y)
  | @redS x x' y y' z z' _ _ _ ihx ihy ihz =>
    have h1 : Star Step (.app (.app (.app .S x) y) z) (.app (.app (.app .S x') y) z) :=
      stepStar_appL z (stepStar_appL y (stepStar_appR .S ihx))
    have h2 : Star Step (.app (.app (.app .S x') y) z) (.app (.app (.app .S x') y') z) :=
      stepStar_appL z (stepStar_appR (.app .S x') ihy)
    have h3 : Star Step (.app (.app (.app .S x') y') z) (.app (.app (.app .S x') y') z') :=
      stepStar_appR (.app (.app .S x') y') ihz
    exact ((h1.trans h2).trans h3).tail (.redS x' y' z')

/-- SK combinatory logic is confluent (`main.tex:329-335`). -/
public theorem step_confluent : Confluent Step :=
  confluent_of_sandwich_diamond (fun _ _ ↦ step_le_parRed) (fun _ _ ↦ parRed_le_stepStar)
    parRed_diamond

/-- Non-vacuity witness for SK combinatory confluence: `S K K (K S K)` reduces in two distinct
ways that join in `Star Step`. -/
public theorem combinatory_nonvacuity :
    ∃ M N₁ N₂ : Term, Step M N₁ ∧ Step M N₂ ∧ N₁ ≠ N₂ ∧ Joinable Step N₁ N₂ := by
  let arg : Term := .app (.app .K .S) .K
  let M : Term := .app (.app (.app .S .K) .K) arg
  let N₁ : Term := .app (.app .K arg) (.app .K arg)
  let N₂ : Term := .app (.app (.app .S .K) .K) .S
  have h1 : Step M N₁ := .redS .K .K arg
  have h2 : Step M N₂ := .appR (.app (.app .S .K) .K) (.redK .S .K)
  refine ⟨M, N₁, N₂, h1, h2, by decide, step_confluent (.single h1) (.single h2)⟩

end Papers.arxiv_2512_09280.Combinatory
