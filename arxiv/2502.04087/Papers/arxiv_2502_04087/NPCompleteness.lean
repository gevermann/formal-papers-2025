module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharadwaj, A. Senthil Thilak, "Efficient
   $k$-limited Dominating Broadcasts in Product Graphs", arXiv:2502.04087,
   https://arxiv.org/abs/2502.04087. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2502.04087/README.md.
-/

public import Papers.arxiv_2502_04087.ELDBLanguage
public import Papers.arxiv_2502_04087.TreeTk

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# NP-Completeness of Efficient $k$-Limited Broadcast Domination

Formalization of `m.tex` Section 3.2 (under standard Lean axioms),
building on `Papers.«arxiv-2502.04087».ELDBLanguage` (`ELDBInstance`, `eldbLanguage`,
`eldbLanguage_inNP`, `exactThreeSATLanguage`, `HasDistinctClauseVars`, `threeSATToExactThreeSAT`)
and `Papers.«arxiv-2502.04087».TreeTk`:
- The reduction graph $G_1(\Phi, k)$ (`G1Vertex`, `g1Graph`, `g1FinGraph`) of order
  $(3k - 2)m + (4k - 2)n$, `isKEfficientlyDominatable_g1Graph_iff` ($k \ge 2$), and a $k = 1$
  non-equivalence witness (`unsatExactWitness`).
- Specialization at $k = 2$ (`threeSATToELDB`), `eldbLanguage_isNPHard`,
  `eldbLanguage_isNPComplete`, and `inP_eldbLanguage_iff_eq`.

## Source correspondence

- `m.tex` Section 3.2 (`m.tex:597-674`, `Theorem 3.1` / `npc`),
  `k-eds3.png`: `G1Vertex`, `g1Graph`, `card_g1Vertex`, `g1FinGraph`,
  `isKEfficientlyDominatable_g1Graph_iff`, `threeSATToELDB`, `eldbLanguage_isNPHard`,
  `eldbLanguage_isNPComplete`.

## Formalization notes

- `Theorem 3.1` (`m.tex:608-673`): the reduction $G_1(\Phi, k)$ requires $k \ge 2$ and
  clause-distinct variables (`HasDistinctClauseVars Φ`); at $k = 1$, an unsatisfiable Exact 3-SAT
  instance with distinct clause variables can still admit a $1$-ELDB via clause centers
  (`isKEfficientlyDominatable_g1Graph_one_unsatExactWitness`).
-/

public section

namespace Papers.arxiv_2502_04087

open Computability SimpleGraph

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
end LocalCombinators

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.1) : (List.finRange n).flatMap f = (List.range n).flatMap g := by
  rw [← show (List.finRange n).map Fin.val = List.range n from
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp, List.flatMap_map]
  exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) : (List.finRange n).map f = (List.range n).map g := by
  rw [← show (List.finRange n).map Fin.val = List.range n from
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp, List.map_map]
  exact List.map_congr_left fun i _ ↦ h i

/-! ### 3. Construction $G_1(\Phi, k)$ and Parametric Equivalence ($k \ge 2$) -/

private def slotVar (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) : Fin 3 → Fin Φ.numVars
  | 0 => (Φ.clauses[j.1]'j.2).1.1 | 1 => (Φ.clauses[j.1]'j.2).2.1.1
  | 2 => (Φ.clauses[j.1]'j.2).2.2.1

private def slotPol (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) : Fin 3 → Bool
  | 0 => (Φ.clauses[j.1]'j.2).1.2 | 1 => (Φ.clauses[j.1]'j.2).2.1.2
  | 2 => (Φ.clauses[j.1]'j.2).2.2.2

private lemma hasDistinctClauseVars_slot {Φ : ThreeSATInstance}
    (hdist : HasDistinctClauseVars Φ) (j : Fin Φ.clauses.length) {r₁ r₂ : Fin 3}
    (hne : r₁ ≠ r₂) : slotVar Φ j r₁ ≠ slotVar Φ j r₂ := by
  obtain ⟨h12, h13, h23⟩ := (hasDistinctClauseVars_iff.mp hdist) _ (List.getElem_mem j.2)
  fin_cases r₁ <;> fin_cases r₂ <;> dsimp only [slotVar] at hne ⊢ <;> first
    | exact absurd rfl hne | exact h12 | exact h13 | exact h23
    | exact Ne.symm h12 | exact Ne.symm h13 | exact Ne.symm h23

private lemma isExactSatisfyingAssignment_iff_slot (Φ : ThreeSATInstance)
    (τ : Fin Φ.numVars → Bool) : IsExactSatisfyingAssignment Φ τ ↔
      ∀ j : Fin Φ.clauses.length, ∃! r : Fin 3, τ (slotVar Φ j r) = slotPol Φ j r := by
  rw [isExactSatisfyingAssignment_iff]; constructor
  · intro h j; rcases h _ (List.getElem_mem j.2) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨0, h1, fun r hr ↦ by fin_cases r <;> [rfl; exact absurd hr h2; exact absurd hr h3]⟩
    · exact ⟨1, h2, fun r hr ↦ by fin_cases r <;> [exact absurd hr h1; rfl; exact absurd hr h3]⟩
    · exact ⟨2, h3, fun r hr ↦ by fin_cases r <;> [exact absurd hr h1; exact absurd hr h2; rfl]⟩
  · intro h c hc; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc; obtain ⟨r, hr, hu⟩ := h ⟨j, hj⟩
    fin_cases r
    · exact Or.inl ⟨hr, fun h2 ↦ by simpa using hu 1 h2, fun h3 ↦ by simpa using hu 2 h3⟩
    · exact Or.inr (Or.inl ⟨fun h1 ↦ by simpa using hu 0 h1, hr, fun h3 ↦ by simpa using hu 2 h3⟩)
    · exact Or.inr (Or.inr ⟨fun h1 ↦ by simpa using hu 0 h1, fun h2 ↦ by simpa using hu 1 h2, hr⟩)

/-- Vertices of the reduction graph $G_1(\Phi, k)$ (`m.tex:612-621`, `k-eds3.png`). -/
inductive G1Vertex (Φ : ThreeSATInstance) (k : ℕ) : Type
  | var (i : Fin Φ.numVars) (v : TkVertex k)
  | clause (j : Fin Φ.clauses.length)
  | path (j : Fin Φ.clauses.length) (r : Fin 3) (s : Fin (k - 1))
  deriving DecidableEq

/-- Canonical equivalence decomposing `G1Vertex Φ k`. -/
def g1VertexEquiv (Φ : ThreeSATInstance) (k : ℕ) :
    G1Vertex Φ k ≃
      (Fin Φ.numVars × TkVertex k) ⊕ Fin Φ.clauses.length ⊕
        (Fin Φ.clauses.length × Fin 3 × Fin (k - 1)) where
  toFun | .var i v => Sum.inl (i, v) | .clause j => Sum.inr (Sum.inl j)
        | .path j r s => Sum.inr (Sum.inr (j, r, s))
  invFun | Sum.inl (i, v) => .var i v | Sum.inr (Sum.inl j) => .clause j
         | Sum.inr (Sum.inr (j, r, s)) => .path j r s
  left_inv u := by cases u <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | _ | ⟨_, _, _⟩ <;> rfl

instance (Φ : ThreeSATInstance) (k : ℕ) : Fintype (G1Vertex Φ k) :=
  Fintype.ofEquiv _ (g1VertexEquiv Φ k).symm

/-- Vertex count of $G_1(\Phi, k)$ for $k \ge 1$:
$|V(G_1(\Phi, k))| = (3k - 2)m + (4k - 2)n$ (`m.tex:613`). -/
theorem card_g1Vertex {Φ : ThreeSATInstance} {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (G1Vertex Φ k) =
      (3 * k - 2) * Φ.clauses.length + (4 * k - 2) * Φ.numVars := by
  rw [Fintype.card_congr (g1VertexEquiv Φ k)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_tkVertex hk]
  rw [show 3 * k - 2 = 1 + 3 * (k - 1) by omega]; ring

private def isTkCenterLit (b : Bool) {k : ℕ} : TkVertex k → Prop
  | .spine b' j => b' = b ∧ j.1 = 0 | .leaf _ _ => False

private instance (b : Bool) {k : ℕ} (v : TkVertex k) : Decidable (isTkCenterLit b v) := by
  cases v <;> dsimp [isTkCenterLit] <;> infer_instance

private lemma isTkCenterLit_iff {b : Bool} {k : ℕ} (hk : 1 ≤ k) {v : TkVertex k} :
    isTkCenterLit b v ↔ v = .spine b ⟨0, hk⟩ := by
  cases v with
  | spine b' j => simp [isTkCenterLit, TkVertex.spine.injEq, Fin.ext_iff]
  | leaf _ _ => simp [isTkCenterLit]

private def g1Adj (Φ : ThreeSATInstance) (k : ℕ) (u w : G1Vertex Φ k) : Prop :=
  match u, w with
  | .var i₁ v₁, .var i₂ v₂ => i₁ = i₂ ∧ (treeTk k).Adj v₁ v₂
  | .clause j, .var i v =>
      k = 1 ∧ ∃ r : Fin 3, slotVar Φ j r = i ∧ isTkCenterLit (slotPol Φ j r) v
  | .var i v, .clause j =>
      k = 1 ∧ ∃ r : Fin 3, slotVar Φ j r = i ∧ isTkCenterLit (slotPol Φ j r) v
  | .clause j₁, .path j₂ _ s => j₁ = j₂ ∧ s.1 = 0
  | .path j₂ _ s, .clause j₁ => j₁ = j₂ ∧ s.1 = 0
  | .path j₁ r₁ s₁, .path j₂ r₂ s₂ =>
      j₁ = j₂ ∧ r₁ = r₂ ∧ (s₁.1 + 1 = s₂.1 ∨ s₂.1 + 1 = s₁.1)
  | .path j r s, .var i v =>
      s.1 + 2 = k ∧ slotVar Φ j r = i ∧ isTkCenterLit (slotPol Φ j r) v
  | .var i v, .path j r s =>
      s.1 + 2 = k ∧ slotVar Φ j r = i ∧ isTkCenterLit (slotPol Φ j r) v
  | .clause _, .clause _ => False

/-- The reduction graph $G_1(\Phi, k)$ of `m.tex:612-621` and `k-eds3.png`. -/
def g1Graph (Φ : ThreeSATInstance) (k : ℕ) : SimpleGraph (G1Vertex Φ k) where
  Adj := g1Adj Φ k
  symm := ⟨fun {u w} h ↦ by
    cases u <;> cases w <;> simp only [g1Adj] at h ⊢ <;>
      first | exact h | exact ⟨h.1.symm, h.2.symm⟩ | exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | var i v => exact (treeTk k).loopless.irrefl v h.2
    | clause _ => exact h
    | path _ _ _ => rcases h with ⟨_, _, h1 | h2⟩ <;> omega⟩

@[simp] private lemma g1Graph_adj_var_var {Φ : ThreeSATInstance} {k : ℕ} {i₁ i₂ : Fin Φ.numVars}
    {v₁ v₂ : TkVertex k} : (g1Graph Φ k).Adj (.var i₁ v₁) (.var i₂ v₂) ↔
      i₁ = i₂ ∧ (treeTk k).Adj v₁ v₂ := by rfl
@[simp] private lemma g1Graph_adj_clause_var {Φ : ThreeSATInstance} {k : ℕ}
    {j : Fin Φ.clauses.length} {i : Fin Φ.numVars} {v : TkVertex k} :
    (g1Graph Φ k).Adj (.clause j) (.var i v) ↔
      k = 1 ∧ ∃ r : Fin 3, slotVar Φ j r = i ∧ isTkCenterLit (slotPol Φ j r) v := by rfl
@[simp] private lemma g1Graph_adj_var_clause {Φ : ThreeSATInstance} {k : ℕ} {i : Fin Φ.numVars}
    {v : TkVertex k} {j : Fin Φ.clauses.length} : (g1Graph Φ k).Adj (.var i v) (.clause j) ↔
      k = 1 ∧ ∃ r : Fin 3, slotVar Φ j r = i ∧ isTkCenterLit (slotPol Φ j r) v := by rfl
@[simp] private lemma g1Graph_adj_clause_path {Φ : ThreeSATInstance} {k : ℕ}
    {j₁ j₂ : Fin Φ.clauses.length} {r : Fin 3} {s : Fin (k - 1)} :
    (g1Graph Φ k).Adj (.clause j₁) (.path j₂ r s) ↔ j₁ = j₂ ∧ s.1 = 0 := by rfl
@[simp] private lemma g1Graph_adj_path_clause {Φ : ThreeSATInstance} {k : ℕ}
    {j₁ j₂ : Fin Φ.clauses.length} {r : Fin 3} {s : Fin (k - 1)} :
    (g1Graph Φ k).Adj (.path j₂ r s) (.clause j₁) ↔ j₁ = j₂ ∧ s.1 = 0 := by rfl
@[simp] private lemma g1Graph_adj_path_path {Φ : ThreeSATInstance} {k : ℕ}
    {j₁ j₂ : Fin Φ.clauses.length} {r₁ r₂ : Fin 3} {s₁ s₂ : Fin (k - 1)} :
    (g1Graph Φ k).Adj (.path j₁ r₁ s₁) (.path j₂ r₂ s₂) ↔
      j₁ = j₂ ∧ r₁ = r₂ ∧ (s₁.1 + 1 = s₂.1 ∨ s₂.1 + 1 = s₁.1) := by rfl
@[simp] private lemma g1Graph_adj_path_var {Φ : ThreeSATInstance} {k : ℕ}
    {j : Fin Φ.clauses.length} {r : Fin 3} {s : Fin (k - 1)} {i : Fin Φ.numVars}
    {v : TkVertex k} :
    (g1Graph Φ k).Adj (.path j r s) (.var i v) ↔
      s.1 + 2 = k ∧ slotVar Φ j r = i ∧ isTkCenterLit (slotPol Φ j r) v := by rfl
@[simp] private lemma g1Graph_adj_var_path {Φ : ThreeSATInstance} {k : ℕ} {i : Fin Φ.numVars}
    {v : TkVertex k} {j : Fin Φ.clauses.length} {r : Fin 3} {s : Fin (k - 1)} :
    (g1Graph Φ k).Adj (.var i v) (.path j r s) ↔
      s.1 + 2 = k ∧ slotVar Φ j r = i ∧ isTkCenterLit (slotPol Φ j r) v := by rfl
@[simp] private lemma g1Graph_adj_clause_clause {Φ : ThreeSATInstance} {k : ℕ}
    {j₁ j₂ : Fin Φ.clauses.length} : ¬ (g1Graph Φ k).Adj (.clause j₁) (.clause j₂) := fun h ↦ h

private def tkToNat2 : TkVertex 2 → ℕ
  | .spine false j => j.1 | .spine true j => 2 + j.1 | .leaf false _ => 4 | .leaf true _ => 5
private def natToTk2 : ℕ → TkVertex 2
  | 0 => .spine false 0 | 1 => .spine false 1 | 2 => .spine true 0
  | 3 => .spine true 1 | 4 => .leaf false 0 | _ => .leaf true 0
private lemma tkToNat2_lt (v : TkVertex 2) : tkToNat2 v < 6 := by
  cases v with
  | spine b j => cases b <;> fin_cases j <;> decide
  | leaf b j => cases b <;> fin_cases j <;> decide
private lemma natToTk2_tkToNat2 (v : TkVertex 2) : natToTk2 (tkToNat2 v) = v := by
  cases v with
  | spine b j => cases b <;> fin_cases j <;> rfl
  | leaf b j => cases b <;> fin_cases j <;> rfl
private lemma tkToNat2_natToTk2 (t : ℕ) (ht : t < 6) : tkToNat2 (natToTk2 t) = t := by
  interval_cases t <;> rfl

/-- Explicit equivalence from `G1Vertex Φ 2` to `Fin (4 * Φ.clauses.length + 6 * Φ.numVars)`. -/
def g1FinEquiv2 (Φ : ThreeSATInstance) :
    G1Vertex Φ 2 ≃ Fin (4 * Φ.clauses.length + 6 * Φ.numVars) where
  toFun
    | .var i v => ⟨i.1 * 6 + tkToNat2 v, by have := tkToNat2_lt v; omega⟩
    | .clause j => ⟨6 * Φ.numVars + j.1, by omega⟩
    | .path j r _ => ⟨6 * Φ.numVars + Φ.clauses.length + (j.1 * 3 + r.1), by omega⟩
  invFun u :=
    if hu : u.1 < 6 * Φ.numVars then .var ⟨u.1 / 6, by omega⟩ (natToTk2 (u.1 % 6))
    else if hc : u.1 < 6 * Φ.numVars + Φ.clauses.length then
      .clause ⟨u.1 - 6 * Φ.numVars, by omega⟩
    else let d := u.1 - (6 * Φ.numVars + Φ.clauses.length)
      .path ⟨d / 3, by omega⟩ ⟨d % 3, Nat.mod_lt _ (by decide)⟩ 0
  left_inv u := by
    cases u with
    | var i v =>
      have hv := tkToNat2_lt v
      simp [show i.1 * 6 + tkToNat2 v < 6 * Φ.numVars by omega,
        show (i.1 * 6 + tkToNat2 v) / 6 = i.1 by omega,
        show (i.1 * 6 + tkToNat2 v) % 6 = tkToNat2 v by omega, natToTk2_tkToNat2]
    | clause j => simp [show ¬ (6 * Φ.numVars + j.1 < 6 * Φ.numVars) by omega]
    | path j r s =>
      fin_cases s
      simp [show ¬ (6 * Φ.numVars + Φ.clauses.length + (j.1 * 3 + r.1) < 6 * Φ.numVars) by omega,
        show ¬ (6 * Φ.numVars + Φ.clauses.length + (j.1 * 3 + r.1) <
          6 * Φ.numVars + Φ.clauses.length) by omega,
        show (j.1 * 3 + r.1) / 3 = j.1 by omega, show (j.1 * 3 + r.1) % 3 = r.1 by omega]
  right_inv u := by
    dsimp only; split_ifs with hu hc
    · simp only [Fin.ext_iff, tkToNat2_natToTk2 _ (Nat.mod_lt u.1 (by decide))]; omega
    · simp only [Fin.ext_iff]; omega
    · simp only [Fin.ext_iff]; omega

/-- Canonical `SimpleGraph.FinGraph` representation of $G_1(\Phi, k)$. -/
noncomputable def g1FinGraph (Φ : ThreeSATInstance) : ℕ → SimpleGraph.FinGraph
  | 2 => ⟨4 * Φ.clauses.length + 6 * Φ.numVars, (g1Graph Φ 2).map (g1FinEquiv2 Φ).toEmbedding⟩
  | k => ⟨Fintype.card (G1Vertex Φ k),
      (g1Graph Φ k).map (Fintype.equivFin (G1Vertex Φ k)).toEmbedding⟩

lemma g1FinGraph_def (Φ : ThreeSATInstance) (k : ℕ) : g1FinGraph Φ k = (match k with
    | 2 => ⟨4 * Φ.clauses.length + 6 * Φ.numVars, (g1Graph Φ 2).map (g1FinEquiv2 Φ).toEmbedding⟩
    | k => ⟨Fintype.card (G1Vertex Φ k),
        (g1Graph Φ k).map (Fintype.equivFin (G1Vertex Φ k)).toEmbedding⟩) := by rfl

@[simp, grind =] lemma g1FinGraph_numVertices (Φ : ThreeSATInstance) {k : ℕ} (hk : 1 ≤ k) :
    (g1FinGraph Φ k).1 = (3 * k - 2) * Φ.clauses.length + (4 * k - 2) * Φ.numVars := by
  rcases k with _ | _ | _ | k' <;> simp [g1FinGraph, card_g1Vertex (by omega : 1 ≤ _)]

/-- Canonical graph isomorphism `g1Graph Φ k ≃g (g1FinGraph Φ k).2`. -/
noncomputable def g1FinGraph_iso (Φ : ThreeSATInstance) (k : ℕ) :
    g1Graph Φ k ≃g (g1FinGraph Φ k).2 := by
  rcases k with _ | _ | _ | k' <;> exact SimpleGraph.Iso.map _ _

private lemma walk_clause_to_path {Φ : ThreeSATInstance} {k : ℕ} (hk : 2 ≤ k)
    (j : Fin Φ.clauses.length) (r : Fin 3) : ∀ t (ht : t < k - 1),
    ∃ p : (g1Graph Φ k).Walk (.clause j) (.path j r ⟨t, ht⟩), p.length = t + 1
  | 0, ht => ⟨Walk.cons (by simp) .nil, rfl⟩
  | t + 1, ht => by
    obtain ⟨p, hp⟩ := walk_clause_to_path hk j r t (by omega)
    exact ⟨p.concat (by simp), by simp [hp]⟩

private lemma walk_path_to_litCenter {Φ : ThreeSATInstance} {k : ℕ} (hk : 2 ≤ k)
    (j : Fin Φ.clauses.length) (r : Fin 3) : ∀ d (t : ℕ) (ht : t < k - 1), d = k - 2 - t →
    ∃ p : (g1Graph Φ k).Walk (.path j r ⟨t, ht⟩)
      (.var (slotVar Φ j r) (.spine (slotPol Φ j r) ⟨0, by omega⟩)), p.length = d + 1
  | 0, t, ht, hd => ⟨Walk.cons (by simp [show t + 2 = k by omega, isTkCenterLit]) .nil, rfl⟩
  | d + 1, t, ht, hd => by
    obtain ⟨p, hp⟩ := walk_path_to_litCenter hk j r d (t + 1) (by omega) (by omega)
    exact ⟨Walk.cons (by simp) p, by simp [hp]⟩

private lemma edist_clause_litCenter_le {Φ : ThreeSATInstance} {k : ℕ} (hk : 1 ≤ k)
    (j : Fin Φ.clauses.length) (r : Fin 3) : (g1Graph Φ k).edist (.clause j)
      (.var (slotVar Φ j r) (.spine (slotPol Φ j r) ⟨0, hk⟩)) ≤ k := by
  by_cases hk2 : 2 ≤ k
  · obtain ⟨p₁, hp₁⟩ := walk_clause_to_path hk2 j r 0 (by omega)
    obtain ⟨p₂, hp₂⟩ := walk_path_to_litCenter hk2 j r (k - 2) 0 (by omega) rfl
    exact (edist_le (p₁.append p₂)).trans (by
      rw [Walk.length_append, hp₁, hp₂]; exact_mod_cast (by omega : 0 + 1 + (k - 2 + 1) ≤ k))
  · obtain rfl : k = 1 := by omega
    have hadj : (g1Graph Φ 1).Adj (.clause j)
        (.var (slotVar Φ j r) (.spine (slotPol Φ j r) ⟨0, hk⟩)) := by
      rw [g1Graph_adj_clause_var]; exact ⟨rfl, r, rfl, rfl, rfl⟩
    exact (edist_le (Walk.cons hadj .nil)).trans (by simp)

private lemma edist_varCenter_path_le {Φ : ThreeSATInstance} {k : ℕ} (hk : 2 ≤ k)
    (j : Fin Φ.clauses.length) (r : Fin 3) (s : Fin (k - 1)) (b : Bool) :
    (g1Graph Φ k).edist (.var (slotVar Φ j r) (.spine b ⟨0, by omega⟩)) (.path j r s) ≤ k := by
  obtain ⟨p, hp⟩ := walk_path_to_litCenter hk j r (k - 2 - s.1) s.1 s.2 rfl
  have h1 : (g1Graph Φ k).edist (.var (slotVar Φ j r) (.spine (slotPol Φ j r) ⟨0, by omega⟩))
      (.path j r s) ≤ ((k - 1 : ℕ) : ℕ∞) := by
    rw [edist_comm]; exact (edist_le p).trans (by rw [hp]; exact Nat.cast_le.mpr (by omega))
  rcases eq_or_ne b (slotPol Φ j r) with rfl | hne
  · exact h1.trans (Nat.cast_le.mpr (by omega))
  · calc (g1Graph Φ k).edist (.var (slotVar Φ j r) (.spine b ⟨0, by omega⟩)) (.path j r s)
        ≤ (g1Graph Φ k).edist (.var (slotVar Φ j r) (.spine b ⟨0, by omega⟩))
            (.var (slotVar Φ j r) (.spine (slotPol Φ j r) ⟨0, by omega⟩)) +
          (g1Graph Φ k).edist (.var (slotVar Φ j r) (.spine (slotPol Φ j r) ⟨0, by omega⟩))
            (.path j r s) := SimpleGraph.edist_triangle
      _ ≤ 1 + ((k - 1 : ℕ) : ℕ∞) := by
          rw [edist_eq_one_iff_adj.mpr (by simp [hne])]; exact add_le_add_right h1 1
      _ = k := by norm_cast; omega

private def g1Level {Φ : ThreeSATInstance} {k : ℕ} : G1Vertex Φ k → ℕ
  | .clause _ => 0 | .path _ _ s => s.1 + 1
  | .var _ (.spine _ l) => k + l.1 | .var _ (.leaf _ l) => k + l.1 + 1

private lemma g1Level_var_ge {Φ : ThreeSATInstance} {k : ℕ} (i : Fin Φ.numVars) (v : TkVertex k) :
    k ≤ g1Level (.var (Φ := Φ) i v) := by cases v <;> dsimp [g1Level] <;> omega

private lemma g1Level_adj_le {Φ : ThreeSATInstance} {k : ℕ} {u w : G1Vertex Φ k}
    (h : (g1Graph Φ k).Adj u w) : g1Level u ≤ g1Level w + 1 := by
  cases u with
  | clause _ => simp [g1Level]
  | path j r s => cases w with
    | clause _ => simp only [g1Graph_adj_path_clause] at h; simp [g1Level, h.2]
    | path _ _ _ => simp only [g1Graph_adj_path_path] at h; simp [g1Level]; omega
    | var i v =>
      have := s.2; have := g1Level_var_ge (Φ := Φ) i v; cases v <;> simp [g1Level] <;> omega
  | var i v => cases w with
    | clause j =>
      rcases h with ⟨rfl, _, _, hc⟩; cases v with
      | spine _ l => have := l.2; dsimp [g1Level]; omega
      | leaf _ _ => simp [isTkCenterLit] at hc
    | path j r s =>
      rcases h with ⟨hs, _, hc⟩; cases v with
      | spine _ l => simp [isTkCenterLit] at hc; simp [g1Level, hc.2]; omega
      | leaf _ _ => simp [isTkCenterLit] at hc
    | var i₂ v₂ =>
      simp only [g1Graph_adj_var_var] at h
      cases v <;> cases v₂ <;> simp only [g1Level] <;>
        rcases h.2 with h' <;> simp only [treeTk_adj_spine_spine, treeTk_adj_spine_leaf,
          treeTk_adj_leaf_spine, treeTk_adj_leaf_leaf] at h' <;> omega

private lemma g1Level_walk_le {Φ : ThreeSATInstance} {k : ℕ} {u w : G1Vertex Φ k}
    (p : (g1Graph Φ k).Walk u w) :
    g1Level w ≤ g1Level u + p.length ∧ g1Level u ≤ g1Level w + p.length := by
  induction p with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | @cons _ _ _ hadj _ ih =>
    have h1 := g1Level_adj_le hadj; have h2 := g1Level_adj_le hadj.symm
    simp only [Walk.length_cons]; omega

private lemma edist_var_clause_ge {Φ : ThreeSATInstance} {k : ℕ} (i : Fin Φ.numVars)
    (v : TkVertex k) (j : Fin Φ.clauses.length) :
    (k : ℕ∞) ≤ (g1Graph Φ k).edist (.var i v) (.clause j) := by
  refine le_iInf fun p ↦ Nat.cast_le.mpr ?_
  have h1 := (g1Level_walk_le p).2; have h2 := g1Level_var_ge i v
  simp only [g1Level] at h1 h2; omega

private lemma walk_path_to_var_le {Φ : ThreeSATInstance} {k : ℕ} {j : Fin Φ.clauses.length}
    {r : Fin 3} {i : Fin Φ.numVars} {v : TkVertex k} {u w : G1Vertex Φ k}
    (p : (g1Graph Φ k).Walk u w) (hw : w = .var i v) :
    ∀ (s : Fin (k - 1)), u = .path j r s → s.1 + 1 + p.length ≤ k →
      slotVar Φ j r = i ∧ isTkCenterLit (slotPol Φ j r) v := by
  induction p with
  | nil => intro s heq _; subst hw; cases heq
  | @cons u w' w'' hadj q ih =>
    intro s heq hlen; subst heq
    have hk_le : k ≤ g1Level w' + q.length := by
      calc k ≤ g1Level (.var (Φ := Φ) i v) := g1Level_var_ge i v
        _ = g1Level w'' := congrArg g1Level hw.symm
        _ ≤ g1Level w' + q.length := (g1Level_walk_le q).1
    simp only [Walk.length_cons] at hlen
    cases w' with
    | clause _ => simp [g1Level] at hk_le; omega
    | path j' r' s' =>
      rcases hadj with ⟨rfl, rfl, hs1 | hs2⟩
      · exact ih hw s' rfl (by simp only [g1Level] at hk_le; omega)
      · simp only [g1Level] at hk_le; omega
    | var i' v' =>
      rcases hadj with ⟨_, rfl, hlit⟩
      cases q with | nil => cases hw; exact ⟨rfl, hlit⟩ | cons _ _ => simp at hlen; omega

private lemma walk_clause_to_var_le {Φ : ThreeSATInstance} {k : ℕ} (hk : 2 ≤ k)
    {j : Fin Φ.clauses.length} {i : Fin Φ.numVars} {v : TkVertex k}
    (p : (g1Graph Φ k).Walk (.clause j) (.var i v)) (hlen : p.length ≤ k) :
    ∃ r : Fin 3, slotVar Φ j r = i ∧ isTkCenterLit (slotPol Φ j r) v := by
  cases p with
  | @cons _ w _ hadj q => cases w with
    | var _ _ => simp only [g1Graph_adj_clause_var] at hadj; omega
    | clause _ => exact absurd hadj g1Graph_adj_clause_clause
    | path j' r s =>
      rcases hadj with ⟨rfl, _⟩
      exact ⟨r, walk_path_to_var_le q rfl s rfl (by change q.length + 1 ≤ k at hlen; omega)⟩

private lemma edist_var_other_var_ge {Φ : ThreeSATInstance} {k : ℕ}
    {i₁ i₂ : Fin Φ.numVars} (hne : i₁ ≠ i₂) (v₁ v₂ : TkVertex k) :
    ((2 * k : ℕ) : ℕ∞) ≤ (g1Graph Φ k).edist (.var i₁ v₁) (.var i₂ v₂) := by
  let S : Set (G1Vertex Φ k) :=
    {w | (∃ u, w = .var i₁ u) ∨ (∃ j r s, slotVar Φ j r = i₁ ∧ w = .path j r s)}
  refine le_iInf fun p ↦ Nat.cast_le.mpr ?_
  have hnot : (G1Vertex.var i₂ v₂ : G1Vertex Φ k) ∉ S := by
    rintro (⟨_, h⟩ | ⟨_, _, _, _, h⟩)
    · exact hne (G1Vertex.var.inj h).1.symm
    · cases h
  obtain ⟨d, hdmem, hd1, hd2⟩ := p.exists_boundary_dart S (Or.inl ⟨v₁, rfl⟩) hnot
  obtain ⟨u₀, hfst⟩ : ∃ u₀, d.fst = u₀ := ⟨d.fst, rfl⟩
  obtain ⟨w₀, hsnd⟩ : ∃ w₀, d.snd = w₀ := ⟨d.snd, rfl⟩
  have hadj : (g1Graph Φ k).Adj u₀ w₀ := hfst ▸ hsnd ▸ d.adj; rw [hfst] at hd1; rw [hsnd] at hd2
  have hcl : ∃ j, d.snd = .clause j := by
    cases u₀ with
    | clause _ => rcases hd1 with ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
    | var i' v' =>
      have hi' : i' = i₁ := by
        rcases hd1 with ⟨_, h⟩ | ⟨_, _, _, _, h⟩
        · exact (G1Vertex.var.inj h).1
        · cases h
      subst hi'; cases w₀ with
      | clause j => exact ⟨j, hsnd⟩
      | var i'' v'' => exact absurd (Or.inl ⟨v'', by rw [hadj.1]⟩) hd2
      | path j r s => exact absurd (Or.inr ⟨j, r, s, hadj.2.1, rfl⟩) hd2
    | path j r s =>
      have hjv : slotVar Φ j r = i₁ := by
        rcases hd1 with ⟨_, h⟩ | ⟨_, _, _, hs, h⟩
        · cases h
        · obtain ⟨rfl, rfl, _⟩ := G1Vertex.path.inj h; exact hs
      cases w₀ with
      | clause j' => exact ⟨j', hsnd⟩
      | var i'' v'' => exact absurd (Or.inl ⟨v'', by rw [← hjv, hadj.2.1]⟩) hd2
      | path j' r' s' =>
        rcases hadj with ⟨rfl, rfl, _⟩; exact absurd (Or.inr ⟨j, r, s', hjv, rfl⟩) hd2
  obtain ⟨j, hj⟩ := hcl
  have hmem : (G1Vertex.clause j : G1Vertex Φ k) ∈ p.support :=
    hj ▸ p.dart_snd_mem_support_of_mem_darts hdmem
  have h1 : k ≤ (p.takeUntil (.clause j) hmem).length := by
    have hlv := (g1Level_walk_le (p.takeUntil (.clause j) hmem)).2
    have hv := g1Level_var_ge i₁ v₁; simp only [g1Level] at hlv hv; omega
  have h2 : k ≤ (p.dropUntil (.clause j) hmem).length := by
    have hlv := (g1Level_walk_le (p.dropUntil (.clause j) hmem)).1
    have hv := g1Level_var_ge i₂ v₂; simp only [g1Level] at hlv hv; omega
  have hlen := congrArg Walk.length (p.take_spec hmem); rw [Walk.length_append] at hlen; omega

private lemma edist_var_other_path_ge {Φ : ThreeSATInstance} {k : ℕ}
    {i : Fin Φ.numVars} {j : Fin Φ.clauses.length} {r : Fin 3} (hne : i ≠ slotVar Φ j r)
    (v : TkVertex k) (s : Fin (k - 1)) :
    ((k + 1 : ℕ) : ℕ∞) ≤ (g1Graph Φ k).edist (.var i v) (.path j r s) := by
  let S : Set (G1Vertex Φ k) := {w | ∃ s', w = .path j r s'}
  rw [edist_comm]; refine le_iInf fun p ↦ Nat.cast_le.mpr ?_
  have hnot : (G1Vertex.var i v : G1Vertex Φ k) ∉ S := fun ⟨_, h⟩ ↦ by cases h
  obtain ⟨d, hdmem, ⟨s', hs'⟩, hd2⟩ := p.exists_boundary_dart S ⟨s, rfl⟩ hnot
  obtain ⟨w₀, hsnd⟩ : ∃ w₀, d.snd = w₀ := ⟨d.snd, rfl⟩
  have hadj : (g1Graph Φ k).Adj (.path j r s') w₀ := hs' ▸ hsnd ▸ d.adj; rw [hsnd] at hd2
  have hmem : d.snd ∈ p.support := p.dart_snd_mem_support_of_mem_darts hdmem
  have hpre : 1 ≤ (p.takeUntil d.snd hmem).length :=
    Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne fun h ↦
      hd2 (by rw [← hsnd, ← h]; exact ⟨s, rfl⟩))
  have hlen := congrArg Walk.length (p.take_spec hmem); rw [Walk.length_append] at hlen
  cases w₀ with
  | clause j' =>
    have hge := edist_var_clause_ge (Φ := Φ) i v j'; rw [← hsnd] at hge
    have h2 : k ≤ (p.dropUntil d.snd hmem).length :=
      Nat.cast_le.mp (hge.trans (by rw [edist_comm]; exact edist_le _))
    omega
  | path j' r' s'' => rcases hadj with ⟨rfl, rfl, _⟩; exact absurd ⟨s'', rfl⟩ hd2
  | var i' v' =>
    have hge := edist_var_other_var_ge (Φ := Φ) (hadj.2.1 ▸ hne.symm) v' v
    rw [← hsnd] at hge
    have h2 : 2 * k ≤ (p.dropUntil d.snd hmem).length := Nat.cast_le.mp (hge.trans (edist_le _))
    omega

private lemma edist_varCenter_clause_gt {Φ : ThreeSATInstance} {k : ℕ} (hk : 2 ≤ k)
    {j : Fin Φ.clauses.length} {i : Fin Φ.numVars} {b : Bool}
    (hnone : ∀ r : Fin 3, ¬ (slotVar Φ j r = i ∧ slotPol Φ j r = b)) :
    ((k + 1 : ℕ) : ℕ∞) ≤ (g1Graph Φ k).edist (.var i (.spine b ⟨0, by omega⟩)) (.clause j) := by
  by_contra hlt; push Not at hlt
  have hle : (g1Graph Φ k).edist (.clause j) (.var i (.spine b ⟨0, by omega⟩)) ≤ k := by
    rw [edist_comm]; exact Order.le_of_lt_add_one (by exact_mod_cast hlt)
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle)
  obtain ⟨r, hr1, hr2⟩ := walk_clause_to_var_le hk p (by exact_mod_cast hp.le.trans hle)
  exact hnone r ⟨hr1, hr2.1.symm⟩

/-- **Main Reduction Equivalence (`m.tex:624-673`, $k \ge 2$)**: when every clause of `Φ` has
pairwise distinct variables, $G_1(\Phi, k)$ admits a $k$-ELDB iff `Φ ∈ exactThreeSATLanguage`. -/
theorem isKEfficientlyDominatable_g1Graph_iff {Φ : ThreeSATInstance} {k : ℕ} (hk : 2 ≤ k)
    (hdist : HasDistinctClauseVars Φ) :
    IsKEfficientlyDominatable (g1Graph Φ k) k ↔ Φ ∈ exactThreeSATLanguage := by
  have hk1 : 1 ≤ k := by omega
  rw [isKEfficientlyDominatable_iff, mem_exactThreeSATLanguage_iff]
  constructor
  · rintro ⟨f, hf⟩
    have hf_u := (isEfficientKLimitedBroadcast_iff.mp hf).2
    have htk : ∀ i : Fin Φ.numVars,
        ((f (.var i (.spine false ⟨0, hk1⟩)) = k ∧ f (.var i (.spine true ⟨0, hk1⟩)) = 0) ∨
         (f (.var i (.spine false ⟨0, hk1⟩)) = 0 ∧ f (.var i (.spine true ⟨0, hk1⟩)) = k)) ∧
        (∀ u : TkVertex k, u ≠ .spine false ⟨0, hk1⟩ → u ≠ .spine true ⟨0, hk1⟩ →
          f (.var i u) = 0) := fun i ↦ by
      have hres := treeTk_embed_centers_forced hk hf (ι := G1Vertex.var i)
        (fun _ _ h ↦ (G1Vertex.var.inj h).2) (fun _ _ h ↦ ⟨rfl, h⟩)
        (fun u hu0 hu1 ↦ by
          ext w; cases w with
          | var i' v' =>
            simp only [mem_neighborSet, g1Graph_adj_var_var, Set.mem_image,
              G1Vertex.var.injEq, exists_eq_right_right]; exact and_comm
          | clause _ => simp [show k ≠ 1 by omega]
          | path j r s =>
            simp only [mem_neighborSet, g1Graph_adj_var_path, Set.mem_image,
              reduceCtorEq, and_false, exists_false, iff_false]
            rintro ⟨_, _, hc⟩; have h0 := (isTkCenterLit_iff hk1).mp hc
            cases hsp : slotPol Φ j r <;> simp only [hsp] at h0 <;> [exact hu0 h0; exact hu1 h0])
        (fun w hw ↦ by
          cases w with
          | var _ _ => rintro ⟨h1, _⟩; exact hw ⟨_, by rw [h1.1]⟩
          | clause _ => simp [show k ≠ 1 by omega]
          | path j r _ =>
            rintro ⟨h1, h2⟩; cases hsp : slotPol Φ j r <;> simp [hsp, isTkCenterLit] at h1 h2)
      exact ⟨hres.1, hres.2.1⟩
    let τ : Fin Φ.numVars → Bool := fun i ↦ decide (f (.var i (.spine true ⟨0, hk1⟩)) = k)
    let c : Fin Φ.numVars → G1Vertex Φ k := fun i ↦ .var i (.spine (τ i) ⟨0, hk1⟩)
    have hck : ∀ i, f (c i) = k := fun i ↦ by
      dsimp only [c, τ]
      rcases (htk i).1 with ⟨hF, hT⟩ | ⟨hF, hT⟩ <;> simp [hT, show 0 ≠ k by omega, hF]
    have hcz : ∀ i, f (.var i (.spine (!(τ i)) ⟨0, hk1⟩)) = 0 := fun i ↦ by
      dsimp only [c, τ]
      rcases (htk i).1 with ⟨hF, hT⟩ | ⟨hF, hT⟩ <;> simp [hT, show 0 ≠ k by omega, hF]
    have hdom_path : ∀ j r s, DominatesVertex (g1Graph Φ k) f (c (slotVar Φ j r)) (.path j r s) :=
      fun j r s ↦ dominatesVertex_iff.mpr ⟨by rw [hck]; omega, by
        rw [hck, SimpleGraph.edist_comm]; exact edist_varCenter_path_le hk j r s _⟩
    have hf_path : ∀ j r s, f (.path j r s) = 0 := fun j r s ↦ by
      by_contra hp
      cases (hf_u (.path j r s)).unique (dominatesVertex_self (Nat.pos_of_ne_zero hp))
        (hdom_path j r s)
    have hf_clause : ∀ j, f (.clause j) = 0 := fun j ↦ by
      by_contra hp
      have hdp : DominatesVertex (g1Graph Φ k) f (.clause j) (.path j 0 ⟨0, by omega⟩) :=
        dominatesVertex_iff.mpr ⟨Nat.pos_of_ne_zero hp, by
          rw [edist_eq_one_iff_adj.mpr (by simp)]; exact_mod_cast Nat.pos_of_ne_zero hp⟩
      cases (hf_u (.path j 0 ⟨0, by omega⟩)).unique hdp (hdom_path j 0 ⟨0, by omega⟩)
    have hpos_center : ∀ v, 1 ≤ f v → ∃ i, v = c i := fun v hv ↦ by
      cases v with
      | clause _ => rw [hf_clause] at hv; omega
      | path _ _ _ => rw [hf_path] at hv; omega
      | var i u =>
        by_cases h0 : u = .spine false ⟨0, hk1⟩
        · subst h0; cases hτ : τ i
          · exact ⟨i, by simp [c, hτ]⟩
          · have := hcz i; simp [hτ] at this; omega
        · by_cases h1 : u = .spine true ⟨0, hk1⟩
          · subst h1; cases hτ : τ i
            · have := hcz i; simp [hτ] at this; omega
            · exact ⟨i, by simp [c, hτ]⟩
          · rw [(htk i).2 u h0 h1] at hv; omega
    refine ⟨τ, (isExactSatisfyingAssignment_iff_slot Φ τ).mpr fun j ↦ ?_⟩
    obtain ⟨v₀, hv₀, huniq⟩ := hf_u (.clause j)
    obtain ⟨i₀, rfl⟩ := hpos_center v₀ (dominatesVertex_iff.mp hv₀).1
    have hdist₀ : (g1Graph Φ k).edist (c i₀) (.clause j) ≤ k := by
      rw [SimpleGraph.edist_comm]; exact (dominatesVertex_iff.mp hv₀).2.trans (by rw [hck])
    have hex_r : ∃ r₀ : Fin 3, slotVar Φ j r₀ = i₀ ∧ slotPol Φ j r₀ = τ i₀ := by
      by_contra hnone; push Not at hnone
      have : k + 1 ≤ k := Nat.cast_le.mp ((edist_varCenter_clause_gt hk
        fun r ⟨h1, h2⟩ ↦ hnone r h1 h2).trans hdist₀)
      omega
    obtain ⟨r₀, hr₀_v, hr₀_p⟩ := hex_r
    refine ⟨r₀, by dsimp only; rw [hr₀_v, hr₀_p], fun r hr ↦ ?_⟩; dsimp only at hr
    have hdom_r : DominatesVertex (g1Graph Φ k) f (c (slotVar Φ j r)) (.clause j) :=
      dominatesVertex_iff.mpr ⟨by rw [hck]; omega, by
        rw [hck]; simpa [c, hr] using edist_clause_litCenter_le hk1 j r⟩
    have hiv : slotVar Φ j r = i₀ := (G1Vertex.var.inj (huniq _ hdom_r)).1
    by_contra hne; exact hasDistinctClauseVars_slot hdist j hne (hiv.trans hr₀_v.symm)
  · rintro ⟨τ, hτ⟩
    have hslot := (isExactSatisfyingAssignment_iff_slot Φ τ).mp hτ
    let f : G1Vertex Φ k → ℕ := fun
      | .var i (.spine b l) => if l.1 = 0 ∧ b = τ i then k else 0
      | _ => 0
    refine ⟨f, isEfficientKLimitedBroadcast_iff.mpr ⟨fun v ↦ ?_, fun u ↦ ?_⟩⟩
    · cases v with | var i u => cases u <;> simp [f]; split_ifs <;> omega | _ => simp [f]
    · have hf_pos : ∀ v, 1 ≤ f v ↔ ∃ i, v = .var i (.spine (τ i) ⟨0, hk1⟩) := fun v ↦ by
        cases v with
        | var i u => cases u with
          | spine b l =>
            simp only [f, G1Vertex.var.injEq, TkVertex.spine.injEq]
            refine ⟨fun hv ↦ ?_, fun ⟨i', hi, hb, hl⟩ ↦ ?_⟩
            · split_ifs at hv with hl
              · exact ⟨i, rfl, hl.2, Fin.ext hl.1⟩
              · omega
            · subst hi; simp [hb, hl, hk1]
          | leaf _ _ => simp [f]
        | _ => simp [f]
      have hfk : ∀ i, f (.var i (.spine (τ i) ⟨0, hk1⟩)) = k := fun i ↦ by simp [f]
      cases u with
      | var i v =>
        refine ⟨.var i (.spine (τ i) ⟨0, hk1⟩), dominatesVertex_iff.mpr ⟨by rw [hfk]; omega, ?_⟩,
          fun w hw ↦ ?_⟩
        · rw [hfk, SimpleGraph.edist_comm]
          exact ((Hom.edist_le ({ toFun := G1Vertex.var i, map_rel' := fun h ↦ ⟨rfl, h⟩ } :
            treeTk k →g g1Graph Φ k)) _ _).trans (edist_treeTk_spine_zero_le hk1 _ _)
        · obtain ⟨i', rfl⟩ := (hf_pos w).mp (dominatesVertex_iff.mp hw).1
          rcases eq_or_ne i' i with rfl | hne
          · rfl
          · have hge := edist_var_other_var_ge (Φ := Φ) hne.symm v (.spine (τ i') ⟨0, hk1⟩)
            have : 2 * k ≤ k := Nat.cast_le.mp (hge.trans ((dominatesVertex_iff.mp hw).2.trans
              (by rw [hfk])))
            omega
      | path j r s =>
        refine ⟨.var (slotVar Φ j r) (.spine (τ (slotVar Φ j r)) ⟨0, hk1⟩),
          dominatesVertex_iff.mpr ⟨by rw [hfk]; omega, ?_⟩, fun w hw ↦ ?_⟩
        · rw [hfk, SimpleGraph.edist_comm]; exact edist_varCenter_path_le hk j r s _
        · obtain ⟨i', rfl⟩ := (hf_pos w).mp (dominatesVertex_iff.mp hw).1
          rcases eq_or_ne i' (slotVar Φ j r) with rfl | hne
          · rfl
          · have hge := edist_var_other_path_ge hne (.spine (τ i') ⟨0, hk1⟩) s
            have hle := (dominatesVertex_iff.mp hw).2; rw [hfk, SimpleGraph.edist_comm] at hle
            have : k + 1 ≤ k := Nat.cast_le.mp (hge.trans hle); omega
      | clause j =>
        obtain ⟨r₀, hr₀, hu₀⟩ := hslot j
        refine ⟨.var (slotVar Φ j r₀) (.spine (τ (slotVar Φ j r₀)) ⟨0, hk1⟩),
          dominatesVertex_iff.mpr ⟨by rw [hfk]; omega, ?_⟩, fun w hw ↦ ?_⟩
        · rw [hfk, hr₀]; exact edist_clause_litCenter_le hk1 j r₀
        · obtain ⟨i', rfl⟩ := (hf_pos w).mp (dominatesVertex_iff.mp hw).1
          have hle := (dominatesVertex_iff.mp hw).2; rw [hfk, SimpleGraph.edist_comm] at hle
          by_contra hne
          have hnone : ∀ r : Fin 3, ¬ (slotVar Φ j r = i' ∧ slotPol Φ j r = τ i') :=
            fun r ⟨hv, hp⟩ ↦ hne (by rw [← hv, hu₀ r (by dsimp only; rw [hv, hp])])
          have : k + 1 ≤ k := Nat.cast_le.mp ((edist_varCenter_clause_gt hk hnone).trans hle)
          omega

/-- Witness demonstrating sharpness of `2 ≤ k`: `(x₀, x₁, x₂) ∧ (¬x₀, ¬x₁, ¬x₂)` has distinct
variables per clause and is not in `exactThreeSATLanguage`, yet `g1Graph · 1` admits
a `1`-ELDB. -/
def unsatExactWitness : ThreeSATInstance :=
  ⟨3, [((0, true), (1, true), (2, true)), ((0, false), (1, false), (2, false))]⟩

theorem unsatExactWitness_hasDistinctClauseVars : HasDistinctClauseVars unsatExactWitness := by
  rw [hasDistinctClauseVars_iff]; intro c hc; dsimp only [unsatExactWitness] at hc
  rcases List.mem_cons.mp hc with rfl | hc
  · decide
  · rcases List.mem_singleton.mp hc with rfl; decide

theorem unsatExactWitness_not_mem : unsatExactWitness ∉ exactThreeSATLanguage := by
  rw [mem_exactThreeSATLanguage_iff]; rintro ⟨τ, hτ⟩
  rw [isExactSatisfyingAssignment_iff] at hτ
  let v0 : Fin unsatExactWitness.numVars := ⟨0, by dsimp [unsatExactWitness]; decide⟩
  let v1 : Fin unsatExactWitness.numVars := ⟨1, by dsimp [unsatExactWitness]; decide⟩
  let v2 : Fin unsatExactWitness.numVars := ⟨2, by dsimp [unsatExactWitness]; decide⟩
  have hc : unsatExactWitness.clauses =
      [((v0, true), (v1, true), (v2, true)), ((v0, false), (v1, false), (v2, false))] := rfl
  rw [hc] at hτ
  have h1 := hτ _ List.mem_cons_self
  have h2 := hτ _ (List.mem_cons_of_mem _ List.mem_cons_self)
  cases h0 : τ v0 <;> cases h1' : τ v1 <;> cases h2' : τ v2 <;> simp_all

theorem isKEfficientlyDominatable_g1Graph_one_unsatExactWitness :
    IsKEfficientlyDominatable (g1Graph unsatExactWitness 1) 1 := by
  rw [isKEfficientlyDominatable_iff]
  let c0 : Fin unsatExactWitness.clauses.length := ⟨0, by dsimp [unsatExactWitness]; decide⟩
  let c1 : Fin unsatExactWitness.clauses.length := ⟨1, by dsimp [unsatExactWitness]; decide⟩
  let f : G1Vertex unsatExactWitness 1 → ℕ := fun | .clause _ => 1 | _ => 0
  refine ⟨f, isEfficientKLimitedBroadcast_iff.mpr ⟨fun v ↦ by cases v <;> simp [f], fun u ↦ ?_⟩⟩
  have hc_or : ∀ j : Fin unsatExactWitness.clauses.length, j = c0 ∨ j = c1 := fun ⟨j, hj⟩ ↦ by
    dsimp [unsatExactWitness] at hj; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      [left; right] <;> rfl
  have hf_pos : ∀ w, 1 ≤ f w ↔ w = .clause c0 ∨ w = .clause c1 := fun w ↦ by
    cases w with | clause j => rcases hc_or j with rfl | rfl <;> simp [f] | _ => simp [f]
  cases u with
  | path _ _ s => exact Fin.elim0 s
  | clause j =>
    refine ⟨.clause j, dominatesVertex_iff.mpr ⟨by simp [f], by simp⟩, fun w hw ↦ ?_⟩
    rcases (hf_pos w).mp (dominatesVertex_iff.mp hw).1 with rfl | rfl <;>
      rcases hc_or j with rfl | rfl <;> first | rfl | (
        have hle := (dominatesVertex_iff.mp hw).2
        simp only [f, Nat.cast_one, edist_le_one_iff_adj_or_eq] at hle
        exact hle.elim (fun h ↦ absurd h g1Graph_adj_clause_clause) (fun h ↦ h.symm))
  | var i v => cases v with
    | leaf _ s => exact Fin.elim0 s
    | spine b l =>
      fin_cases l
      refine ⟨.clause (if b then c0 else c1), dominatesVertex_iff.mpr ⟨by simp [f], ?_⟩,
        fun w hw ↦ ?_⟩
      · rw [show (f (.clause (if b then c0 else c1)) : ℕ∞) = 1 by simp [f],
          edist_le_one_iff_adj_or_eq]
        left; rw [g1Graph_adj_var_clause]; refine ⟨rfl, ?_⟩
        obtain ⟨i', hi⟩ := i; dsimp [unsatExactWitness] at hi
        refine ⟨⟨i', hi⟩, ?_, ?_⟩ <;> cases b <;> interval_cases i' <;>
          simp [slotVar, slotPol, isTkCenterLit, unsatExactWitness, c0, c1]
      · have hbad : ∀ c' : Fin unsatExactWitness.clauses.length,
            DominatesVertex (g1Graph unsatExactWitness 1) f (.clause c') (.var i (.spine b 0)) →
            c' ≠ (if b then c0 else c1) → False := fun c' hdom hne ↦ by
          have hle := (dominatesVertex_iff.mp hdom).2
          simp only [f, Nat.cast_one, edist_le_one_iff_adj_or_eq] at hle
          rcases hle with ⟨_, r, _, hb, _⟩ | heq
          · rcases hc_or c' with rfl | rfl <;> cases b <;> first
              | exact hne rfl | (fin_cases r <;> simp [slotPol, unsatExactWitness, c0, c1] at hb)
          · cases heq
        rcases (hf_pos w).mp (dominatesVertex_iff.mp hw).1 with rfl | rfl <;> cases b
        · exact False.elim (hbad c0 hw (by simp [c0, c1, Fin.ext_iff]))
        · rfl
        · rfl
        · exact False.elim (hbad c1 hw (by simp [c0, c1, Fin.ext_iff]))

/-! ### 4. Specialization at $k = 2$, Polynomial-Time Reduction, and $\mathrm{NP}$-Completeness -/

/-- Karp reduction from `threeSATLanguage` to `eldbLanguage` at $k = 2$. -/
noncomputable def threeSATToELDB (Φ : ThreeSATInstance) : ELDBInstance :=
  (g1FinGraph (threeSATToExactThreeSAT Φ) 2, 2)

lemma threeSATToELDB_def (Φ : ThreeSATInstance) :
    threeSATToELDB Φ = (g1FinGraph (threeSATToExactThreeSAT Φ) 2, 2) := by rfl

@[simp, grind =] lemma threeSATToELDB_target (Φ : ThreeSATInstance) :
    (threeSATToELDB Φ).2 = 2 := by rfl

/-- Exact soundness and completeness of `threeSATToELDB`. -/
theorem threeSATToELDB_mem_iff (Φ : ThreeSATInstance) :
    threeSATToELDB Φ ∈ eldbLanguage ↔ Φ ∈ threeSATLanguage := by
  rw [mem_eldbLanguage_iff, threeSATToELDB_def,
    ← isKEfficientlyDominatable_iso_iff (g1FinGraph_iso (threeSATToExactThreeSAT Φ) 2) 2,
    isKEfficientlyDominatable_g1Graph_iff (by omega)
      (threeSATToExactThreeSAT_hasDistinctClauseVars Φ)]
  exact threeSATToExactThreeSAT_mem_iff Φ

private def t2IdxAdj (a b : ℕ) : Bool :=
  (a == 0 && (b == 1 || b == 2 || b == 4)) || (a == 2 && (b == 0 || b == 3 || b == 5)) ||
  ((a == 1 || a == 4) && b == 0) || ((a == 3 || a == 5) && b == 2)
private lemma t2IdxAdj_symm : ∀ a b : Fin 6, t2IdxAdj a.1 b.1 = t2IdxAdj b.1 a.1 := by decide
private lemma treeTk2_adj_natToTk2_all :
    ∀ a b : Fin 6, (treeTk 2).Adj (natToTk2 a.1) (natToTk2 b.1) ↔ t2IdxAdj a.1 b.1 = true := by
  decide
private lemma isTkCenterLit_natToTk2_all :
    ∀ b : Bool, ∀ t : Fin 6, isTkCenterLit b (natToTk2 t.1) ↔
      ((b && decide (t.1 = 2)) || (!b && decide (t.1 = 0))) = true := by decide
private def slotNatVar (Φ : ThreeSATInstance) (j r : ℕ) : ℕ :=
  if r = 0 then clauseLit1Var Φ j else if r = 1 then clauseLit2Var Φ j else clauseLit3Var Φ j
private def slotNatPol (Φ : ThreeSATInstance) (j r : ℕ) : Bool :=
  if r = 0 then clauseLit1Pol Φ j else if r = 1 then clauseLit2Pol Φ j else clauseLit3Pol Φ j

private def g1DirAdj2 (n m : ℕ) (sVar : ℕ → ℕ → ℕ) (sPol : ℕ → ℕ → Bool) (u v : ℕ) : Bool :=
  let c0 := 6 * n; let p0 := 6 * n + m
  (decide (c0 ≤ u) && decide (u < p0) && decide (p0 ≤ v) && decide (v < p0 + 3 * m) &&
    decide (u - c0 = (v - p0) / 3)) ||
  (decide (u < c0) && decide (p0 ≤ v) && decide (v < p0 + 3 * m) &&
    (let j := (v - p0) / 3; let r := (v - p0) % 3
     decide (u / 6 = sVar j r) &&
       ((sPol j r && decide (u % 6 = 2)) || (!(sPol j r) && decide (u % 6 = 0)))))

private def g1IdxAdj2 (n m : ℕ) (sVar : ℕ → ℕ → ℕ) (sPol : ℕ → ℕ → Bool) (u v : ℕ) : Bool :=
  (decide (u < 6 * n) && decide (v < 6 * n) && decide (u / 6 = v / 6) &&
    t2IdxAdj (u % 6) (v % 6)) || g1DirAdj2 n m sVar sPol u v || g1DirAdj2 n m sVar sPol v u

private lemma g1IdxAdj2_symm (n m : ℕ) (sV : ℕ → ℕ → ℕ) (sP : ℕ → ℕ → Bool) (u v : ℕ) :
    g1IdxAdj2 n m sV sP u v = g1IdxAdj2 n m sV sP v u := by
  have ht := t2IdxAdj_symm ⟨u % 6, Nat.mod_lt _ (by decide)⟩ ⟨v % 6, Nat.mod_lt _ (by decide)⟩
  dsimp only [g1IdxAdj2]
  have huv : (decide (u < 6 * n) && decide (v < 6 * n) && decide (u / 6 = v / 6)) =
      (decide (v < 6 * n) && decide (u < 6 * n) && decide (v / 6 = u / 6)) :=
    Bool.eq_iff_iff.mpr (by simp only [Bool.and_eq_true, decide_eq_true_eq]; tauto)
  rw [huv, ht]
  cases (decide (v < 6 * n) && decide (u < 6 * n) && decide (v / 6 = u / 6) &&
    t2IdxAdj (v % 6) (u % 6)) <;> cases g1DirAdj2 n m sV sP u v <;>
    cases g1DirAdj2 n m sV sP v u <;> rfl

private lemma g1DirAdj2_eq_false_of_ge {n m : ℕ} {sV : ℕ → ℕ → ℕ} {sP : ℕ → ℕ → Bool}
    {a b : ℕ} (ha : ¬ a < 6 * n + m) : g1DirAdj2 n m sV sP a b = false := by
  simp only [g1DirAdj2, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  constructor <;> omega

private lemma g1DirAdj2_eq_false_of_lt {n m : ℕ} {sV : ℕ → ℕ → ℕ} {sP : ℕ → ℕ → Bool}
    {a b : ℕ} (hb : b < 6 * n + m) : g1DirAdj2 n m sV sP a b = false := by
  simp only [g1DirAdj2, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  constructor <;> omega

private lemma g1IdxAdj2_var_pa {n m : ℕ} {sV : ℕ → ℕ → ℕ} {sP : ℕ → ℕ → Bool}
    {u v : ℕ} (hu : u < 6 * n) (hv1 : 6 * n + m ≤ v) (hv2 : v < 6 * n + 4 * m) :
    g1IdxAdj2 n m sV sP u v = true ↔
      (sV ((v - (6 * n + m)) / 3) ((v - (6 * n + m)) % 3) = u / 6 ∧
        ((sP ((v - (6 * n + m)) / 3) ((v - (6 * n + m)) % 3) = true ∧ u % 6 = 2) ∨
         (sP ((v - (6 * n + m)) / 3) ((v - (6 * n + m)) % 3) = false ∧ u % 6 = 0))) := by
  have hv0 : ¬ v < 6 * n := by omega
  have hbot : ¬ (6 * n ≤ u ∧ u < 6 * n + m) := by omega
  rw [g1IdxAdj2, g1DirAdj2_eq_false_of_ge (by omega : ¬ v < 6 * n + m), Bool.or_false]
  simp only [g1DirAdj2, hv0, decide_false, Bool.and_false, Bool.false_and, Bool.false_or, hu,
    decide_true, Bool.true_and, hv1, show v < 6 * n + m + 3 * m by omega, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  exact ⟨fun h ↦ h.elim (fun h' ↦ absurd ⟨h'.1.1.1.1, h'.1.1.1.2⟩ hbot)
      fun h' ↦ ⟨h'.1.symm, h'.2⟩,
    fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, h2⟩⟩

private lemma g1IdxAdj2_cl_pa {n m : ℕ} {sV : ℕ → ℕ → ℕ} {sP : ℕ → ℕ → Bool}
    {u v : ℕ} (hu1 : 6 * n ≤ u) (hu2 : u < 6 * n + m)
    (hv1 : 6 * n + m ≤ v) (hv2 : v < 6 * n + 4 * m) :
    g1IdxAdj2 n m sV sP u v = true ↔ u - 6 * n = (v - (6 * n + m)) / 3 := by
  have hu0 : ¬ u < 6 * n := by omega
  rw [g1IdxAdj2, g1DirAdj2_eq_false_of_ge (by omega : ¬ v < 6 * n + m), Bool.or_false]
  simp only [g1DirAdj2, hu0, decide_false, Bool.false_and, Bool.false_or, hu1, hu2, hv1,
    show v < 6 * n + m + 3 * m by omega, decide_true, Bool.true_and, Bool.or_false,
    decide_eq_true_eq]

private lemma sigma_snd_adj_iff {n : ℕ} {G : SimpleGraph (Fin n)} {S : SimpleGraph.FinGraph}
    (h : S = ⟨n, G⟩) (u v : Fin S.1) :
    S.2.Adj u v ↔ G.Adj ⟨u.1, h ▸ u.2⟩ ⟨v.1, h ▸ v.2⟩ := by subst h; rfl

private lemma g1FinGraph2_adj_of_le (Φ : ThreeSATInstance) {u v : Fin ((g1FinGraph Φ 2).1)}
    (huv : u.1 ≤ v.1) : (g1FinGraph Φ 2).2.Adj u v ↔
      g1IdxAdj2 Φ.numVars Φ.clauses.length (slotNatVar Φ) (slotNatPol Φ) u.1 v.1 = true := by
  have hS : g1FinGraph Φ 2 =
      ⟨4 * Φ.clauses.length + 6 * Φ.numVars, (g1Graph Φ 2).map (g1FinEquiv2 Φ).toEmbedding⟩ := rfl
  set e := g1FinEquiv2 Φ
  have hmap : ∀ a b : Fin (4 * Φ.clauses.length + 6 * Φ.numVars),
      ((g1Graph Φ 2).map e.toEmbedding).Adj a b ↔ (g1Graph Φ 2).Adj (e.symm a) (e.symm b) :=
    fun a b ↦ ⟨fun ⟨_, u', v', huv', hua, hvb⟩ ↦ by
      rw [e.symm_apply_eq.mpr hua.symm, e.symm_apply_eq.mpr hvb.symm]; exact huv',
      fun h ↦ ⟨fun hab ↦ (g1Graph Φ 2).loopless.irrefl _ (hab ▸ h),
        e.symm a, e.symm b, h, e.apply_symm_apply a, e.apply_symm_apply b⟩⟩
  rw [sigma_snd_adj_iff hS u v, hmap]
  have hinv_var : ∀ w (hw1 : w < 4 * Φ.clauses.length + 6 * Φ.numVars) (hw2 : w < 6 * Φ.numVars),
      e.symm ⟨w, hw1⟩ = .var ⟨w / 6, by omega⟩ (natToTk2 (w % 6)) := fun w hw1 hw2 ↦ by
    change (g1FinEquiv2 Φ).invFun ⟨w, hw1⟩ = _; simp only [g1FinEquiv2, hw2, ↓reduceDIte]
  have hinv_cl : ∀ w (hw1 : w < 4 * Φ.clauses.length + 6 * Φ.numVars)
      (hw2 : ¬ w < 6 * Φ.numVars) (hw3 : w < 6 * Φ.numVars + Φ.clauses.length),
      e.symm ⟨w, hw1⟩ = .clause ⟨w - 6 * Φ.numVars, by omega⟩ := fun w hw1 hw2 hw3 ↦ by
    change (g1FinEquiv2 Φ).invFun ⟨w, hw1⟩ = _; simp only [g1FinEquiv2, hw2, hw3, ↓reduceDIte]
  have hinv_pa : ∀ w (hw1 : w < 4 * Φ.clauses.length + 6 * Φ.numVars)
      (hw2 : ¬ w < 6 * Φ.numVars) (hw3 : ¬ w < 6 * Φ.numVars + Φ.clauses.length),
      e.symm ⟨w, hw1⟩ = .path ⟨(w - (6 * Φ.numVars + Φ.clauses.length)) / 3, by omega⟩
        ⟨(w - (6 * Φ.numVars + Φ.clauses.length)) % 3, Nat.mod_lt _ (by decide)⟩ 0 :=
    fun w hw1 hw2 hw3 ↦ by
      change (g1FinEquiv2 Φ).invFun ⟨w, hw1⟩ = _; simp only [g1FinEquiv2, hw2, hw3, ↓reduceDIte]
  have hslotV : ∀ (j : Fin Φ.clauses.length) (r : Fin 3),
      (slotVar Φ j r).1 = slotNatVar Φ j.1 r.1 :=
    fun j r ↦ by fin_cases r <;> simp [slotVar, slotNatVar, j.2]
  have hslotP : ∀ (j : Fin Φ.clauses.length) (r : Fin 3),
      slotPol Φ j r = slotNatPol Φ j.1 r.1 :=
    fun j r ↦ by fin_cases r <;> simp [slotPol, slotNatPol, j.2]
  have hu := u.2; have hv := v.2
  simp only [g1FinGraph_numVertices Φ (by decide : 1 ≤ 2)] at hu hv
  by_cases hu0 : u.1 < 6 * Φ.numVars
  · by_cases hv0 : v.1 < 6 * Φ.numVars
    · rw [hinv_var u.1 _ hu0, hinv_var v.1 _ hv0]
      have ht := treeTk2_adj_natToTk2_all ⟨u.1 % 6, Nat.mod_lt _ (by decide)⟩
        ⟨v.1 % 6, Nat.mod_lt _ (by decide)⟩
      simp [g1IdxAdj2,
        g1DirAdj2_eq_false_of_lt (by omega : v.1 < 6 * Φ.numVars + Φ.clauses.length),
        g1DirAdj2_eq_false_of_lt (by omega : u.1 < 6 * Φ.numVars + Φ.clauses.length),
        hu0, hv0, Fin.ext_iff, ht]
    · by_cases hv1 : v.1 < 6 * Φ.numVars + Φ.clauses.length
      · rw [hinv_var u.1 _ hu0, hinv_cl v.1 _ hv0 hv1]
        simp [g1IdxAdj2, g1DirAdj2_eq_false_of_lt hv1,
          g1DirAdj2_eq_false_of_lt (by omega : u.1 < 6 * Φ.numVars + Φ.clauses.length), hv0]
      · rw [hinv_var u.1 _ hu0, hinv_pa v.1 _ hv0 hv1,
          g1IdxAdj2_var_pa hu0 (Nat.le_of_not_lt hv1) (by omega)]
        have hcl := isTkCenterLit_natToTk2_all
          (slotNatPol Φ ((v.1 - (6 * Φ.numVars + Φ.clauses.length)) / 3)
            ((v.1 - (6 * Φ.numVars + Φ.clauses.length)) % 3)) ⟨u.1 % 6, Nat.mod_lt _ (by decide)⟩
        simp only [g1Graph_adj_var_path, Fin.val_zero, zero_add, true_and, Fin.ext_iff,
          hslotV, hslotP] at hcl ⊢
        rw [hcl]; simp [Bool.or_eq_true, Bool.and_eq_true]
  · by_cases hu1 : u.1 < 6 * Φ.numVars + Φ.clauses.length
    · by_cases hv0 : v.1 < 6 * Φ.numVars
      · omega
      · by_cases hv1 : v.1 < 6 * Φ.numVars + Φ.clauses.length
        · rw [hinv_cl u.1 _ hu0 hu1, hinv_cl v.1 _ hv0 hv1]
          simp [g1IdxAdj2, g1DirAdj2_eq_false_of_lt hv1, g1DirAdj2_eq_false_of_lt hu1, hu0]
        · rw [hinv_cl u.1 _ hu0 hu1, hinv_pa v.1 _ hv0 hv1,
            g1IdxAdj2_cl_pa (Nat.le_of_not_lt hu0) hu1 (Nat.le_of_not_lt hv1) (by omega)]
          simp [Fin.ext_iff]
    · have hv0 : ¬ v.1 < 6 * Φ.numVars := by omega
      have hv1 : ¬ v.1 < 6 * Φ.numVars + Φ.clauses.length := by omega
      rw [hinv_pa u.1 _ hu0 hu1, hinv_pa v.1 _ hv0 hv1]
      simp [g1IdxAdj2, g1DirAdj2_eq_false_of_ge hu1, g1DirAdj2_eq_false_of_ge hv1, hu0]

private lemma g1FinGraph2_adj_iff (Φ : ThreeSATInstance) (u v : Fin ((g1FinGraph Φ 2).1)) :
    (g1FinGraph Φ 2).2.Adj u v ↔
      g1IdxAdj2 Φ.numVars Φ.clauses.length (slotNatVar Φ) (slotNatPol Φ) u.1 v.1 = true := by
  rcases le_total u.1 v.1 with h | h
  · exact g1FinGraph2_adj_of_le Φ h
  · rw [SimpleGraph.adj_comm, g1IdxAdj2_symm]; exact g1FinGraph2_adj_of_le Φ h

private lemma poly_slotNatVar {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fΦ : α → ThreeSATInstance} {fj fr : α → ℕ} (hΦ : ComputableInPolyTime ea encodeThreeSAT fΦ)
    (hj : ComputableInPolyTime ea unaryUnit fj) (hr : ComputableInPolyTime ea unaryUnit fr) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ slotNatVar (fΦ x) (fj x) (fr x)) :=
  (ComputableInPolyTime.ite (peq hr (pconst 0))
    ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit1Var)
    (ComputableInPolyTime.ite (peq hr (pconst 1))
      ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit2Var)
      ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit3Var))).of_eq fun _ ↦ by
    simp [slotNatVar]

private lemma poly_slotNatPol {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fΦ : α → ThreeSATInstance} {fj fr : α → ℕ} (hΦ : ComputableInPolyTime ea encodeThreeSAT fΦ)
    (hj : ComputableInPolyTime ea unaryUnit fj) (hr : ComputableInPolyTime ea unaryUnit fr) :
    ComputableInPolyTime ea encodeBool (fun x ↦ slotNatPol (fΦ x) (fj x) (fr x)) :=
  (ComputableInPolyTime.ite (peq hr (pconst 0))
    ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit1Pol)
    (ComputableInPolyTime.ite (peq hr (pconst 1))
      ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit2Pol)
      ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit3Pol))).of_eq fun _ ↦ by
    simp [slotNatPol]

private lemma poly_t2IdxAdj {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea encodeBool (fun x ↦ t2IdxAdj (fa x) (fb x)) := by
  let eqA (k : ℕ) := peq ha (pconst k); let eqB (k : ℕ) := peq hb (pconst k)
  exact ((((eqA 0).and ((eqB 1).or ((eqB 2).or (eqB 4)))).or
    ((eqA 2).and ((eqB 0).or ((eqB 3).or (eqB 5))))).or
    (((eqA 1).or (eqA 4)).and (eqB 0)) |>.or (((eqA 3).or (eqA 5)).and (eqB 2))).of_eq
    fun _ ↦ Bool.eq_iff_iff.mpr (by simp [t2IdxAdj, beq_iff_eq, or_assoc])

private lemma poly_g1DirAdj2 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fΦ : α → ThreeSATInstance} {fu fv : α → ℕ} (hΦ : ComputableInPolyTime ea encodeThreeSAT fΦ)
    (hu : ComputableInPolyTime ea unaryUnit fu) (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool (fun x ↦ g1DirAdj2 (fΦ x).numVars
      (fΦ x).clauses.length (slotNatVar (fΦ x)) (slotNatPol (fΦ x)) (fu x) (fv x)) := by
  have hn := hΦ.comp computableInPolyTime_numVars_threeSAT
  have hm := hΦ.comp computableInPolyTime_numClauses_threeSAT
  have hc0 := pmul (pconst 6) hn; have hp0 := padd hc0 hm
  have hp3 := padd hp0 (pmul (pconst 3) hm)
  have hj := pdiv (psub hv hp0) (pconst 3); have hr := pmod (psub hv hp0) (pconst 3)
  have hpol := poly_slotNatPol hΦ hj hr
  have hcl := ((((ple hc0 hu).and (plt hu hp0)).and (ple hp0 hv)).and (plt hv hp3)).and
    (peq (psub hu hc0) hj)
  have hvp := ((((plt hu hc0).and (ple hp0 hv)).and (plt hv hp3)).and
    (peq (pdiv hu (pconst 6)) (poly_slotNatVar hΦ hj hr))).and
    ((hpol.and (peq (pmod hu (pconst 6)) (pconst 2))).or
      (hpol.not.and (peq (pmod hu (pconst 6)) (pconst 0))))
  exact (hcl.or hvp).of_eq fun _ ↦ by simp [g1DirAdj2, Bool.and_assoc]

private lemma computableInPolyTime_g1FinGraph2 :
    ComputableInPolyTime encodeThreeSAT encodeELDB (fun Φ ↦ (g1FinGraph Φ 2, 2)) := by
  let enc2 := encodeProdList (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
  have hΦ : ComputableInPolyTime enc2 encodeThreeSAT
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hu : ComputableInPolyTime enc2 unaryUnit (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp psnd
  have hv : ComputableInPolyTime enc2 unaryUnit (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.2) := psnd
  have hc0 := pmul (pconst 6) (hΦ.comp computableInPolyTime_numVars_threeSAT)
  have hr00 := (((plt hu hc0).and (plt hv hc0)).and
    (peq (pdiv hu (pconst 6)) (pdiv hv (pconst 6)))).and
    (poly_t2IdxAdj (pmod hu (pconst 6)) (pmod hv (pconst 6)))
  have hedge : ComputableInPolyTime enc2 encodeBool
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ g1IdxAdj2 q.1.1.numVars q.1.1.clauses.length
        (slotNatVar q.1.1) (slotNatPol q.1.1) q.1.2 q.2) :=
    ((hr00.or (poly_g1DirAdj2 hΦ hu hv)).or (poly_g1DirAdj2 hΦ hv hu)).of_eq fun _ ↦ by
      simp [g1IdxAdj2, Bool.and_assoc]
  have hN : ComputableInPolyTime encodeThreeSAT unaryUnit (fun Φ ↦ (g1FinGraph Φ 2).1) :=
    (padd (pmul (pconst 4) computableInPolyTime_numClauses_threeSAT)
      (pmul (pconst 6) computableInPolyTime_numVars_threeSAT)).of_eq fun Φ ↦ by
      rw [g1FinGraph_numVertices Φ (by decide : 1 ≤ 2)]
  have hbits := hN.build_flatMap_bool ((pfst.comp hN).build_bool_list hedge)
  have hg : ComputableInPolyTime encodeThreeSAT (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))
      (fun Φ ↦ ((List.range (g1FinGraph Φ 2).1).flatMap fun u ↦
        (List.range (g1FinGraph Φ 2).1).map fun v ↦
          g1IdxAdj2 Φ.numVars Φ.clauses.length (slotNatVar Φ) (slotNatPol Φ) u v).map Sum.inl ++
        (unaryUnit 2).map Sum.inr) := by
    rcases computableInPolyTime_iff.mp (hbits.prodMk (pconst (eb := unaryUnit) (2 : ℕ))) with ⟨M⟩
    exact computableInPolyTime_iff.mpr
      ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
         time := M.time,
         outputsFun := fun Φ ↦ by simpa [encodeProdList_apply] using M.outputsFun Φ }⟩
  refine hg.of_encode_eq fun Φ ↦ ?_
  rw [encodeELDB_apply]; congr 2; rw [SimpleGraph.encodeFinGraph_def]
  refine flatMap_finRange_eq_range (g1FinGraph Φ 2).1 _ _ fun u ↦
    map_finRange_eq_range (g1FinGraph Φ 2).1 _ _ fun v ↦ ?_
  classical
  exact Bool.eq_iff_iff.mpr (by simpa [decide_eq_true_eq] using g1FinGraph2_adj_iff Φ u v)

/-- `threeSATToELDB` is computable in polynomial time from `encodeThreeSAT` to `encodeELDB`. -/
theorem computableInPolyTime_threeSATToELDB :
    ComputableInPolyTime encodeThreeSAT encodeELDB threeSATToELDB :=
  (computableInPolyTime_threeSATToExactThreeSAT.comp computableInPolyTime_g1FinGraph2).of_eq
    fun _ ↦ rfl

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `eldbLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_eldb :
    PolyTimeManyOneReducible encodeThreeSAT encodeELDB threeSATLanguage eldbLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToELDB, computableInPolyTime_threeSATToELDB,
      fun Φ ↦ (threeSATToELDB_mem_iff Φ).symm⟩

/-- **Theorem 3.1 (`npc`, `m.tex:608-673`)**: `eldbLanguage` is unconditionally
$\mathrm{NP}$-hard. -/
theorem eldbLanguage_isNPHard : IsNPHard encodeELDB eldbLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_eldb

/-- **Theorem 3.1 (`npc`, `m.tex:608-673`)**: `eldbLanguage` is $\mathrm{NP}$-complete. -/
theorem eldbLanguage_isNPComplete : IsNPComplete encodeELDB eldbLanguage :=
  IsNPComplete.of_threeSAT_reducible eldbLanguage_inNP polyTimeManyOneReducible_threeSAT_eldb

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion**: `eldbLanguage ∈ InP` iff `InP = InNP`. -/
theorem inP_eldbLanguage_iff_eq : InP encodeELDB eldbLanguage ↔
      {S : Set ELDBInstance | InP encodeELDB S} = {S : Set ELDBInstance | InNP encodeELDB S} :=
  eldbLanguage_isNPComplete.inP_iff_eq

/-- Concrete yes-instance witness under `threeSATToELDB`. -/
theorem threeSATToELDB_satWitness_mem : threeSATToELDB satWitnessThreeSAT ∈ eldbLanguage :=
  (threeSATToELDB_mem_iff satWitnessThreeSAT).mpr satWitnessThreeSAT_mem

/-- Concrete no-instance witness under `threeSATToELDB`. -/
theorem threeSATToELDB_unsatWitness_not_mem :
    threeSATToELDB unsatWitnessThreeSAT ∉ eldbLanguage :=
  fun h ↦ unsatWitnessThreeSAT_not_mem ((threeSATToELDB_mem_iff unsatWitnessThreeSAT).mp h)

end Papers.arxiv_2502_04087
