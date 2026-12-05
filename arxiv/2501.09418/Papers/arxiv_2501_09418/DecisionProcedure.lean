module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Guilloud, Clément Pit-Claudel,
   "Verified and Optimized Implementation of Orthologic Proof Search", arXiv:2501.09418,
   https://arxiv.org/abs/2501.09418. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09418.CutElimination

/-!
# Orthologic Decision Procedures, Invertibility, and Reflection

This module formalizes Section 4 (`sect:tactic`, `lst:decisionAlgo`, Reflection) and the
invertible-rule optimization (`decideOL_opti`) of Section 5 (`sect:memoization`) of Guilloud
and Pit-Claudel (`arXiv:2501.09418`).

## Main definitions

- `Papers.arxiv_2501_09418.decideOL_base`: Fuel-bounded recursive backward proof search
  matching Figure 2 (`lst:decisionAlgo`).
- `Papers.arxiv_2501_09418.proveOL_base`: Proof-producing variant returning an explicit
  cut-free `OLProof (g, d)`.
- `Papers.arxiv_2501_09418.decideOL_opti`: Optimized proof search applying invertible rules
  (`Hyp`, `LeftNot`, `RightNot`, `LeftOr`, `RightAnd`) without backtracking.
- `Papers.arxiv_2501_09418.decideLeq` and `decideEq`: Complete word-problem decision
  procedures for ortholattice inequalities and equalities at fuel `4 * n ^ 2`.

## Main results

- `Papers.arxiv_2501_09418.decideOL_base_correct`: Soundness of `decideOL_base`
  (`sect:tactic`).
- `Papers.arxiv_2501_09418.decideOL_base_complete`: Completeness of `decideOL_base` at fuel
  `4 * (Sequent.subterms (g, d)).card ^ 2` (`sect:tactic`).
- `Papers.arxiv_2501_09418.decideOL_opti_sound` and `decideOL_opti_complete`: Soundness and
  completeness of `decideOL_opti` (`sect:memoization`).
- `Papers.arxiv_2501_09418.eval_le_of_decideOL_base`, `eval_eq_of_decideOL_base`,
  `eval_le_of_decideOL_opti`, `eval_eq_of_decideOL_opti`: Reflection theorems (`sect:tactic`).
-/

public section

namespace Papers.arxiv_2501_09418

/-- Base recursive backward proof search for orthologic (`sect:tactic`, `lst:decisionAlgo`),
trying all 12 cut-free rules of `OLProof`. -/
@[expose]
def decideOL_base (fuel : ℕ) (g d : AnTerm) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    (match g, d with
      | .L (.var a), .R (.var b) => a == b
      | _, _ => false) ||
    decideOL_base n g .N ||
    (match d with
      | .N => decideOL_base n g g
      | _ => false) ||
    (match g with
      | .L (.meet a _) => decideOL_base n (.L a) d
      | _ => false) ||
    (match g with
      | .L (.meet _ b) => decideOL_base n (.L b) d
      | _ => false) ||
    (match g with
      | .L (.join a b) => decideOL_base n (.L a) d && decideOL_base n (.L b) d
      | _ => false) ||
    (match g with
      | .L (.not a) => decideOL_base n (.R a) d
      | _ => false) ||
    (match d with
      | .R (.join a _) => decideOL_base n g (.R a)
      | _ => false) ||
    (match d with
      | .R (.join _ b) => decideOL_base n g (.R b)
      | _ => false) ||
    (match d with
      | .R (.meet a b) => decideOL_base n g (.R a) && decideOL_base n g (.R b)
      | _ => false) ||
    (match d with
      | .R (.not a) => decideOL_base n g (.L a)
      | _ => false) ||
    decideOL_base n d g

/-- Monotonicity of `decideOL_base` in the fuel parameter. -/
theorem decideOL_base_mono {n m : ℕ} (hnm : n ≤ m) {g d : AnTerm}
    (h : decideOL_base n g d = true) : decideOL_base m g d = true := by
  induction n generalizing m g d with
  | zero => simp [decideOL_base] at h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hle : n ≤ m := by omega
      simp only [decideOL_base, Bool.or_eq_true] at h ⊢
      rcases h with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (Or.inl (Or.inl h))))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (Or.inl (Or.inr (ih hle h)))))))))))
      · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (Or.inr ?_)))))))))
        cases d with
        | N => exact ih hle h
        | _ => simp at h
      · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (Or.inr ?_))))))))
        cases g with
        | L t =>
          cases t with
          | meet _ _ => exact ih hle h
          | _ => simp at h
        | _ => simp at h
      · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_)))))))
        cases g with
        | L t =>
          cases t with
          | meet _ _ => exact ih hle h
          | _ => simp at h
        | _ => simp at h
      · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_))))))
        cases g with
        | L t =>
          cases t with
          | join _ _ =>
            simp only [Bool.and_eq_true] at h ⊢
            exact ⟨ih hle h.1, ih hle h.2⟩
          | _ => simp at h
        | _ => simp at h
      · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_)))))
        cases g with
        | L t =>
          cases t with
          | not _ => exact ih hle h
          | _ => simp at h
        | _ => simp at h
      · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_))))
        cases d with
        | R t =>
          cases t with
          | join _ _ => exact ih hle h
          | _ => simp at h
        | _ => simp at h
      · refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
        cases d with
        | R t =>
          cases t with
          | join _ _ => exact ih hle h
          | _ => simp at h
        | _ => simp at h
      · refine Or.inl (Or.inl (Or.inr ?_))
        cases d with
        | R t =>
          cases t with
          | meet _ _ =>
            simp only [Bool.and_eq_true] at h ⊢
            exact ⟨ih hle h.1, ih hle h.2⟩
          | _ => simp at h
        | _ => simp at h
      · refine Or.inl (Or.inr ?_)
        cases d with
        | R t =>
          cases t with
          | not _ => exact ih hle h
          | _ => simp at h
        | _ => simp at h
      · exact Or.inr (ih hle h)

/-- Proof-producing counterpart of `decideOL_base` (`sect:ocaml`, certified search):
returns an explicit cut-free `OLProof (g, d)` whenever backward search succeeds within `fuel`. -/
def proveOL_base (fuel : ℕ) (g d : AnTerm) : Option (OLProof (g, d)) :=
  match fuel with
  | 0 => none
  | n + 1 =>
    (match g, d with
      | .L (.var a), .R (.var b) =>
        if h : a = b then some (h ▸ OLProof.hyp a) else none
      | _, _ => none) <|>
    ((proveOL_base n g .N).map OLProof.weaken) <|>
    (match d with
      | .N => (proveOL_base n g g).map OLProof.contract
      | _ => none) <|>
    (match g with
      | .L (.meet a _) => (proveOL_base n (.L a) d).map OLProof.leftAnd1
      | _ => none) <|>
    (match g with
      | .L (.meet _ b) => (proveOL_base n (.L b) d).map OLProof.leftAnd2
      | _ => none) <|>
    (match g with
      | .L (.join a b) =>
        match proveOL_base n (.L a) d, proveOL_base n (.L b) d with
        | some pa, some pb => some (.leftOr pa pb)
        | _, _ => none
      | _ => none) <|>
    (match g with
      | .L (.not a) => (proveOL_base n (.R a) d).map OLProof.leftNot
      | _ => none) <|>
    (match d with
      | .R (.join a _) => (proveOL_base n g (.R a)).map OLProof.rightOr1
      | _ => none) <|>
    (match d with
      | .R (.join _ b) => (proveOL_base n g (.R b)).map OLProof.rightOr2
      | _ => none) <|>
    (match d with
      | .R (.meet a b) =>
        match proveOL_base n g (.R a), proveOL_base n g (.R b) with
        | some pa, some pb => some (.rightAnd pa pb)
        | _, _ => none
      | _ => none) <|>
    (match d with
      | .R (.not a) => (proveOL_base n g (.L a)).map OLProof.rightNot
      | _ => none) <|>
    ((proveOL_base n d g).map OLProof.swap)

private theorem option_orElse_isSome {α : Type*} (x y : Option α) :
    (x <|> y).isSome = (x.isSome || y.isSome) := by
  cases x <;> cases y <;> rfl

/-- `proveOL_base` succeeds iff `decideOL_base` returns `true` at the same fuel. -/
theorem proveOL_base_isSome_eq (fuel : ℕ) (g d : AnTerm) :
    (proveOL_base fuel g d).isSome = decideOL_base fuel g d := by
  induction fuel generalizing g d with
  | zero => rfl
  | succ n ih =>
    simp only [proveOL_base, decideOL_base, option_orElse_isSome, Option.isSome_map, Bool.or_assoc]
    refine congrArg₂ (· || ·) (by
      cases g with
      | L t =>
        cases t with
        | var a =>
          cases d with
          | R u =>
            cases u with
            | var b => by_cases h : a = b <;> simp [h]
            | _ => rfl
          | _ => rfl
        | _ => rfl
      | _ => rfl) ?_
    refine congrArg₂ (· || ·) (ih g .N) ?_
    refine congrArg₂ (· || ·) (by cases d <;> simp [ih]) ?_
    refine congrArg₂ (· || ·) (by cases g with | L t => cases t <;> simp [ih] | _ => rfl) ?_
    refine congrArg₂ (· || ·) (by cases g with | L t => cases t <;> simp [ih] | _ => rfl) ?_
    refine congrArg₂ (· || ·) (by
      cases g with
      | L t =>
        cases t with
        | join a b =>
          dsimp only
          rw [← ih (.L a) d, ← ih (.L b) d]
          cases proveOL_base n (.L a) d <;> cases proveOL_base n (.L b) d <;> rfl
        | _ => rfl
      | _ => rfl) ?_
    refine congrArg₂ (· || ·) (by cases g with | L t => cases t <;> simp [ih] | _ => rfl) ?_
    refine congrArg₂ (· || ·) (by cases d with | R t => cases t <;> simp [ih] | _ => rfl) ?_
    refine congrArg₂ (· || ·) (by cases d with | R t => cases t <;> simp [ih] | _ => rfl) ?_
    refine congrArg₂ (· || ·) (by
      cases d with
      | R t =>
        cases t with
        | meet a b =>
          dsimp only
          rw [← ih g (.R a), ← ih g (.R b)]
          cases proveOL_base n g (.R a) <;> cases proveOL_base n g (.R b) <;> rfl
        | _ => rfl
      | _ => rfl) ?_
    refine congrArg₂ (· || ·) (by cases d with | R t => cases t <;> simp [ih] | _ => rfl) (ih d g)

/-- Soundness of `decideOL_base` (`sect:tactic`, `decideOL_base_correct`):
if `decideOL_base n g d = true`, then `(g, d)` has a proof in `OLProof`. -/
theorem decideOL_base_correct (n : ℕ) (g d : AnTerm) (h : decideOL_base n g d = true) :
    Nonempty (OLProof (g, d)) := by
  have hsome : (proveOL_base n g d).isSome = true := by
    rw [proveOL_base_isSome_eq, h]
  rcases Option.isSome_iff_exists.mp hsome with ⟨p, _⟩
  exact ⟨p⟩

/-- Any cut-free `OLProof (g, d)` of depth `≤ fuel` is accepted by `decideOL_base fuel g d`. -/
theorem decideOL_base_of_cutFree {s : Sequent} (p : OLProof s) (hcf : p.isCutFree)
    {fuel : ℕ} (hfuel : p.depth ≤ fuel) : decideOL_base fuel s.1 s.2 = true := by
  induction p generalizing fuel with
  | hyp n =>
    cases fuel with
    | zero => simp at hfuel
    | succ k => simp [decideOL_base]
  | weaken p ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ k =>
      simp at hfuel
      have h1 := ih hcf (by omega : p.depth ≤ k)
      simp [decideOL_base, h1]
  | contract p ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ k =>
      simp at hfuel
      have h1 := ih hcf (by omega : p.depth ≤ k)
      simp [decideOL_base, h1]
  | leftAnd1 p ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ k =>
      simp at hfuel
      have h1 := ih hcf (by omega : p.depth ≤ k)
      simp [decideOL_base, h1]
  | leftAnd2 p ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ k =>
      simp at hfuel
      have h1 := ih hcf (by omega : p.depth ≤ k)
      simp [decideOL_base, h1]
  | leftOr p1 p2 ih1 ih2 =>
    cases fuel with
    | zero => simp at hfuel
    | succ k =>
      simp at hfuel
      have h1 := ih1 hcf.1 (by omega : p1.depth ≤ k)
      have h2 := ih2 hcf.2 (by omega : p2.depth ≤ k)
      simp [decideOL_base, h1, h2]
  | leftNot p ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ k =>
      simp at hfuel
      have h1 := ih hcf (by omega : p.depth ≤ k)
      simp [decideOL_base, h1]
  | rightOr1 p ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ k =>
      simp at hfuel
      have h1 := ih hcf (by omega : p.depth ≤ k)
      simp [decideOL_base, h1]
  | rightOr2 p ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ k =>
      simp at hfuel
      have h1 := ih hcf (by omega : p.depth ≤ k)
      simp [decideOL_base, h1]
  | rightAnd p1 p2 ih1 ih2 =>
    cases fuel with
    | zero => simp at hfuel
    | succ k =>
      simp at hfuel
      have h1 := ih1 hcf.1 (by omega : p1.depth ≤ k)
      have h2 := ih2 hcf.2 (by omega : p2.depth ≤ k)
      simp [decideOL_base, h1, h2]
  | rightNot p ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ k =>
      simp at hfuel
      have h1 := ih hcf (by omega : p.depth ≤ k)
      simp [decideOL_base, h1]
  | swap p ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ k =>
      simp at hfuel
      have h1 := ih hcf (by omega : p.depth ≤ k)
      simp [decideOL_base, h1]
  | cut _ _ => exact False.elim hcf

/-- Canonical quadratic fuel bound `4 * n²` for a sequent `(g, d)` (`sect:tactic`). -/
@[expose]
def canonicalFuel (g d : AnTerm) : ℕ :=
  4 * (Sequent.subterms (g, d)).card ^ 2

/-- Completeness of `decideOL_base` at fuel `4 * n²` (`sect:tactic`). -/
theorem decideOL_base_complete (g d : AnTerm) (h : Nonempty (OLProof (g, d))) :
    decideOL_base (canonicalFuel g d) g d = true := by
  rcases exists_cutFree_depth_le (g, d) h with ⟨p, hcf, _, hdepth⟩
  exact decideOL_base_of_cutFree p hcf hdepth

/-- Soundness and completeness of `decideOL_base` at the canonical `4 * n²` fuel bound. -/
theorem decideOL_base_iff_provable (g d : AnTerm) :
    decideOL_base (canonicalFuel g d) g d = true ↔ Nonempty (OLProof (g, d)) :=
  ⟨decideOL_base_correct _ g d, decideOL_base_complete g d⟩

/-- Existential-fuel equivalence between `decideOL_base` and `OLProof` provability. -/
theorem exists_decideOL_base_iff_provable (g d : AnTerm) :
    (∃ n, decideOL_base n g d = true) ↔ Nonempty (OLProof (g, d)) :=
  ⟨fun ⟨n, h⟩ ↦ decideOL_base_correct n g d h,
   fun h ↦ ⟨canonicalFuel g d, decideOL_base_complete g d h⟩⟩

/-- Complete decision procedure for the word problem for ortholattices (`≤`):
`decideLeq s t = true` iff `s ≤ t` holds in every ortholattice. -/
@[expose]
def decideLeq (s t : Term) : Bool :=
  decideOL_base (canonicalFuel (.L s) (.R t)) (.L s) (.R t)

/-- Complete decision procedure for the word problem for ortholattices (`=`):
`decideEq s t = true` iff `s = t` holds in every ortholattice. -/
@[expose]
def decideEq (s t : Term) : Bool :=
  decideLeq s t && decideLeq t s

/-- `decideLeq` decides universal ortholattice inequality (`sect:tactic`). -/
theorem decideLeq_iff_valid.{u} (s t : Term) :
    decideLeq s t = true ↔
      ∀ (α : Type u) [Ortholattice α] (v : ℕ → α), s.eval v ≤ t.eval v := by
  rw [decideLeq, decideOL_base_iff_provable, OLProof.le_iff_valid.{u}]

/-- `decideEq` decides universal ortholattice equality (`sect:tactic`). -/
theorem decideEq_iff_valid.{u} (s t : Term) :
    decideEq s t = true ↔
      ∀ (α : Type u) [Ortholattice α] (v : ℕ → α), s.eval v = t.eval v := by
  rw [decideEq, Bool.and_eq_true, decideLeq, decideLeq,
    decideOL_base_iff_provable, decideOL_base_iff_provable, OLProof.eq_iff_valid.{u}]

/-- Reflection lemma for ortholattice inequalities using `decideOL_base` (`sect:tactic`). -/
theorem eval_le_of_decideOL_base {fuel : ℕ} {s t : Term}
    (h : decideOL_base fuel (.L s) (.R t) = true)
    {α : Type*} [Ortholattice α] (v : ℕ → α) : s.eval v ≤ t.eval v := by
  rcases decideOL_base_correct fuel (.L s) (.R t) h with ⟨p⟩
  exact p.sound_le v

/-- Reflection lemma for ortholattice equalities using `decideOL_base` (`sect:tactic`). -/
theorem eval_eq_of_decideOL_base {fuel : ℕ} {s t : Term}
    (h1 : decideOL_base fuel (.L s) (.R t) = true)
    (h2 : decideOL_base fuel (.L t) (.R s) = true)
    {α : Type*} [Ortholattice α] (v : ℕ → α) : s.eval v = t.eval v :=
  le_antisymm (eval_le_of_decideOL_base h1 v) (eval_le_of_decideOL_base h2 v)

/-! ### Invertible Rules and `decideOL_opti` (Section 5) -/

/-- Invertibility of `RightAnd` (`sect:memoization`):
`(g, (a ∩ b)^R)` is provable iff both `(g, a^R)` and `(g, b^R)` are provable. -/
theorem OLProof.rightAnd_iff (g : AnTerm) (a b : Term) :
    Nonempty (OLProof (g, .R (.meet a b))) ↔
      Nonempty (OLProof (g, .R a)) ∧ Nonempty (OLProof (g, .R b)) := by
  constructor
  · rintro ⟨p⟩
    exact ⟨⟨.cut p (.leftAnd1 (OLProof.hypTerm a))⟩, ⟨.cut p (.leftAnd2 (OLProof.hypTerm b))⟩⟩
  · rintro ⟨⟨pa⟩, ⟨pb⟩⟩
    exact ⟨.rightAnd pa pb⟩

/-- Invertibility of `LeftOr` (`sect:memoization`):
`((a ∪ b)^L, d)` is provable iff both `(a^L, d)` and `(b^L, d)` are provable. -/
theorem OLProof.leftOr_iff (a b : Term) (d : AnTerm) :
    Nonempty (OLProof (.L (.join a b), d)) ↔
      Nonempty (OLProof (.L a, d)) ∧ Nonempty (OLProof (.L b, d)) := by
  constructor
  · rintro ⟨p⟩
    exact ⟨⟨.cut (.rightOr1 (OLProof.hypTerm a)) p⟩, ⟨.cut (.rightOr2 (OLProof.hypTerm b)) p⟩⟩
  · rintro ⟨⟨pa⟩, ⟨pb⟩⟩
    exact ⟨.leftOr pa pb⟩

/-- Invertibility of `RightNot` (`sect:memoization`):
`(g, (¬a)^R)` is provable iff `(g, a^L)` is provable. -/
theorem OLProof.rightNot_iff (g : AnTerm) (a : Term) :
    Nonempty (OLProof (g, .R (.not a))) ↔ Nonempty (OLProof (g, .L a)) := by
  constructor
  · rintro ⟨p⟩
    exact ⟨.cut p (.leftNot (.swap (OLProof.hypTerm a)))⟩
  · rintro ⟨p⟩
    exact ⟨.rightNot p⟩

/-- Invertibility of `LeftNot` (`sect:memoization`):
`((¬a)^L, d)` is provable iff `(a^R, d)` is provable. -/
theorem OLProof.leftNot_iff (a : Term) (d : AnTerm) :
    Nonempty (OLProof (.L (.not a), d)) ↔ Nonempty (OLProof (.R a, d)) := by
  constructor
  · rintro ⟨p⟩
    exact ⟨.cut (.rightNot (.swap (OLProof.hypTerm a))) p⟩
  · rintro ⟨p⟩
    exact ⟨.leftNot p⟩

/-- Indicator of whether an annotated term has an invertible outer connective
(`L (not _)`, `R (not _)`, `L (join _ _)`, or `R (meet _ _)`). -/
@[expose]
def AnTerm.isInvertible : AnTerm → Bool
  | .L (.not _) | .R (.not _) | .L (.join _ _) | .R (.meet _ _) => true
  | _ => false

/-- Non-invertible fallback step of `decideOL_opti` when neither slot has an invertible outer
connective. -/
@[expose]
def decideOL_opti_nonInv (rec : AnTerm → AnTerm → Bool) (g d : AnTerm) : Bool :=
  (match g, d with
    | .L (.var a), .R (.var b) => a == b
    | .R (.var a), .L (.var b) => a == b
    | _, _ => false) ||
  (match g with
    | .L (.meet a b) => rec (.L a) d || rec (.L b) d
    | _ => false) ||
  (match d with
    | .R (.join a b) => rec g (.R a) || rec g (.R b)
    | _ => false) ||
  (match d with
    | .L (.meet a b) => rec g (.L a) || rec g (.L b)
    | _ => false) ||
  (match g with
    | .R (.join a b) => rec (.R a) d || rec (.R b) d
    | _ => false) ||
  (match d with
    | .N => rec g g
    | _ => rec g .N) ||
  (match g with
    | .N => rec d d
    | _ => rec .N d)

/-- Optimized proof search `decideOL_opti` (`sect:memoization`): applies invertible rules
(`LeftNot`, `RightNot`, `LeftOr`, `RightAnd` in both slots) without backtracking, and falls
back to `decideOL_opti_nonInv` (`Hyp`, `LeftAnd`, `RightOr`, `Weaken`, `Contract`) only when
neither slot is invertible. -/
@[expose]
def decideOL_opti (fuel : ℕ) (g d : AnTerm) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    match g with
    | .L (.not a) => decideOL_opti n (.R a) d
    | .R (.not a) => decideOL_opti n (.L a) d
    | .L (.join a b) => decideOL_opti n (.L a) d && decideOL_opti n (.L b) d
    | .R (.meet a b) => decideOL_opti n (.R a) d && decideOL_opti n (.R b) d
    | _ =>
      match d with
      | .R (.not a) => decideOL_opti n g (.L a)
      | .L (.not a) => decideOL_opti n g (.R a)
      | .R (.meet a b) => decideOL_opti n g (.R a) && decideOL_opti n g (.R b)
      | .L (.join a b) => decideOL_opti n g (.L a) && decideOL_opti n g (.L b)
      | _ => decideOL_opti_nonInv (decideOL_opti n) g d

private theorem decideOL_opti_of_not_inv_left {n : ℕ} {g d : AnTerm}
    (hg : g.isInvertible = false) :
    decideOL_opti (n + 1) g d =
      match d with
      | .R (.not a) => decideOL_opti n g (.L a)
      | .L (.not a) => decideOL_opti n g (.R a)
      | .R (.meet a b) => decideOL_opti n g (.R a) && decideOL_opti n g (.R b)
      | .L (.join a b) => decideOL_opti n g (.L a) && decideOL_opti n g (.L b)
      | _ => decideOL_opti_nonInv (decideOL_opti n) g d := by
  cases g with
  | N => rfl
  | L t => cases t <;> simp [AnTerm.isInvertible] at hg <;> rfl
  | R t => cases t <;> simp [AnTerm.isInvertible] at hg <;> rfl

private theorem decideOL_opti_of_not_inv {n : ℕ} {g d : AnTerm}
    (hg : g.isInvertible = false) (hd : d.isInvertible = false) :
    decideOL_opti (n + 1) g d = decideOL_opti_nonInv (decideOL_opti n) g d := by
  rw [decideOL_opti_of_not_inv_left hg]
  cases d with
  | N => rfl
  | L t => cases t <;> simp [AnTerm.isInvertible] at hd <;> rfl
  | R t => cases t <;> simp [AnTerm.isInvertible] at hd <;> rfl

private theorem decideOL_opti_nonInv_sound {rec : AnTerm → AnTerm → Bool}
    (hrec : ∀ g d, rec g d = true → Nonempty (OLProof (g, d)))
    {g d : AnTerm} (h : decideOL_opti_nonInv rec g d = true) :
    Nonempty (OLProof (g, d)) := by
  unfold decideOL_opti_nonInv at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · cases g with
    | L t =>
      cases t with
      | var a =>
        cases d with
        | R u =>
          cases u with
          | var b =>
            have hab : a = b := beq_iff_eq.mp h
            subst hab
            exact ⟨.hyp a⟩
          | _ => simp at h
        | _ => simp at h
      | _ => simp at h
    | R t =>
      cases t with
      | var a =>
        cases d with
        | L u =>
          cases u with
          | var b =>
            have hab : a = b := beq_iff_eq.mp h
            subst hab
            exact ⟨.swap (.hyp a)⟩
          | _ => simp at h
        | _ => simp at h
      | _ => simp at h
    | N => simp at h
  · cases g with
    | L t =>
      cases t with
      | meet a b =>
        simp only [Bool.or_eq_true] at h
        rcases h with h1 | h2
        · rcases hrec _ _ h1 with ⟨p⟩; exact ⟨.leftAnd1 p⟩
        · rcases hrec _ _ h2 with ⟨p⟩; exact ⟨.leftAnd2 p⟩
      | _ => simp at h
    | _ => simp at h
  · cases d with
    | R t =>
      cases t with
      | join a b =>
        simp only [Bool.or_eq_true] at h
        rcases h with h1 | h2
        · rcases hrec _ _ h1 with ⟨p⟩; exact ⟨.rightOr1 p⟩
        · rcases hrec _ _ h2 with ⟨p⟩; exact ⟨.rightOr2 p⟩
      | _ => simp at h
    | _ => simp at h
  · cases d with
    | L t =>
      cases t with
      | meet a b =>
        simp only [Bool.or_eq_true] at h
        rcases h with h1 | h2
        · rcases hrec _ _ h1 with ⟨p⟩; exact ⟨.swap (.leftAnd1 (.swap p))⟩
        · rcases hrec _ _ h2 with ⟨p⟩; exact ⟨.swap (.leftAnd2 (.swap p))⟩
      | _ => simp at h
    | _ => simp at h
  · cases g with
    | R t =>
      cases t with
      | join a b =>
        simp only [Bool.or_eq_true] at h
        rcases h with h1 | h2
        · rcases hrec _ _ h1 with ⟨p⟩; exact ⟨.swap (.rightOr1 (.swap p))⟩
        · rcases hrec _ _ h2 with ⟨p⟩; exact ⟨.swap (.rightOr2 (.swap p))⟩
      | _ => simp at h
    | _ => simp at h
  · cases d with
    | N => rcases hrec _ _ h with ⟨p⟩; exact ⟨.contract p⟩
    | L _ | R _ => rcases hrec _ _ h with ⟨p⟩; exact ⟨.weaken p⟩
  · cases g with
    | N => rcases hrec _ _ h with ⟨p⟩; exact ⟨.swap (.contract p)⟩
    | L _ | R _ => rcases hrec _ _ h with ⟨p⟩; exact ⟨.swap (.weaken (.swap p))⟩

/-- Soundness of `decideOL_opti` (`sect:memoization`):
if `decideOL_opti fuel g d = true`, then `(g, d)` is provable in `OLProof`. -/
theorem decideOL_opti_sound (fuel : ℕ) (g d : AnTerm)
    (h : decideOL_opti fuel g d = true) : Nonempty (OLProof (g, d)) := by
  induction fuel generalizing g d with
  | zero => simp [decideOL_opti] at h
  | succ n ih =>
    by_cases hg : g.isInvertible = true
    · cases g with
      | N => simp [AnTerm.isInvertible] at hg
      | L t =>
        cases t with
        | not a => rcases ih _ _ h with ⟨p⟩; exact ⟨.leftNot p⟩
        | join a b =>
          simp only [decideOL_opti, Bool.and_eq_true] at h
          rcases ih _ _ h.1 with ⟨p1⟩; rcases ih _ _ h.2 with ⟨p2⟩
          exact ⟨.leftOr p1 p2⟩
        | _ => simp [AnTerm.isInvertible] at hg
      | R t =>
        cases t with
        | not a => rcases ih _ _ h with ⟨p⟩; exact ⟨.swap (.rightNot (.swap p))⟩
        | meet a b =>
          simp only [decideOL_opti, Bool.and_eq_true] at h
          rcases ih _ _ h.1 with ⟨p1⟩; rcases ih _ _ h.2 with ⟨p2⟩
          exact ⟨.swap (.rightAnd (.swap p1) (.swap p2))⟩
        | _ => simp [AnTerm.isInvertible] at hg
    · have hg' : g.isInvertible = false := Bool.eq_false_iff.mpr hg
      by_cases hd : d.isInvertible = true
      · rw [decideOL_opti_of_not_inv_left hg'] at h
        cases d with
        | N => simp [AnTerm.isInvertible] at hd
        | L t =>
          cases t with
          | not a => rcases ih _ _ h with ⟨p⟩; exact ⟨.swap (.leftNot (.swap p))⟩
          | join a b =>
            simp only [Bool.and_eq_true] at h
            rcases ih _ _ h.1 with ⟨p1⟩; rcases ih _ _ h.2 with ⟨p2⟩
            exact ⟨.swap (.leftOr (.swap p1) (.swap p2))⟩
          | _ => simp [AnTerm.isInvertible] at hd
        | R t =>
          cases t with
          | not a => rcases ih _ _ h with ⟨p⟩; exact ⟨.rightNot p⟩
          | meet a b =>
            simp only [Bool.and_eq_true] at h
            rcases ih _ _ h.1 with ⟨p1⟩; rcases ih _ _ h.2 with ⟨p2⟩
            exact ⟨.rightAnd p1 p2⟩
          | _ => simp [AnTerm.isInvertible] at hd
      · have hd' : d.isInvertible = false := Bool.eq_false_iff.mpr hd
        rw [decideOL_opti_of_not_inv hg' hd'] at h
        exact decideOL_opti_nonInv_sound ih h

/-- Soundness of `decideOL_opti` relative to `decideOL_base`. -/
theorem decideOL_opti_sound_base (fuel : ℕ) (g d : AnTerm)
    (h : decideOL_opti fuel g d = true) : ∃ n, decideOL_base n g d = true :=
  (exists_decideOL_base_iff_provable g d).mpr (decideOL_opti_sound fuel g d h)

private theorem decideOL_opti_nonInv_mono {r1 r2 : AnTerm → AnTerm → Bool}
    (hr : ∀ g d, r1 g d = true → r2 g d = true) {g d : AnTerm}
    (h : decideOL_opti_nonInv r1 g d = true) : decideOL_opti_nonInv r2 g d = true := by
  unfold decideOL_opti_nonInv at h ⊢
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
  · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_)))))
    cases g with
    | L t =>
      cases t with
      | meet _ _ => simp only [Bool.or_eq_true] at h ⊢; exact h.imp (hr _ _) (hr _ _)
      | _ => simp at h
    | _ => simp at h
  · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_))))
    cases d with
    | R t =>
      cases t with
      | join _ _ => simp only [Bool.or_eq_true] at h ⊢; exact h.imp (hr _ _) (hr _ _)
      | _ => simp at h
    | _ => simp at h
  · refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
    cases d with
    | L t =>
      cases t with
      | meet _ _ => simp only [Bool.or_eq_true] at h ⊢; exact h.imp (hr _ _) (hr _ _)
      | _ => simp at h
    | _ => simp at h
  · refine Or.inl (Or.inl (Or.inr ?_))
    cases g with
    | R t =>
      cases t with
      | join _ _ => simp only [Bool.or_eq_true] at h ⊢; exact h.imp (hr _ _) (hr _ _)
      | _ => simp at h
    | _ => simp at h
  · refine Or.inl (Or.inr ?_)
    cases d <;> exact hr _ _ h
  · refine Or.inr ?_
    cases g <;> exact hr _ _ h

/-- Monotonicity of `decideOL_opti` in fuel. -/
theorem decideOL_opti_mono {n m : ℕ} (hnm : n ≤ m) {g d : AnTerm}
    (h : decideOL_opti n g d = true) : decideOL_opti m g d = true := by
  induction n generalizing m g d with
  | zero => simp [decideOL_opti] at h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hle : n ≤ m := by omega
      by_cases hg : g.isInvertible = true
      · cases g with
        | N => simp [AnTerm.isInvertible] at hg
        | L t =>
          cases t with
          | not _ => exact ih hle h
          | join _ _ =>
            simp only [decideOL_opti, Bool.and_eq_true] at h ⊢
            exact ⟨ih hle h.1, ih hle h.2⟩
          | _ => simp [AnTerm.isInvertible] at hg
        | R t =>
          cases t with
          | not _ => exact ih hle h
          | meet _ _ =>
            simp only [decideOL_opti, Bool.and_eq_true] at h ⊢
            exact ⟨ih hle h.1, ih hle h.2⟩
          | _ => simp [AnTerm.isInvertible] at hg
      · have hg' : g.isInvertible = false := Bool.eq_false_iff.mpr hg
        by_cases hd : d.isInvertible = true
        · rw [decideOL_opti_of_not_inv_left hg'] at h ⊢
          cases d with
          | N => simp [AnTerm.isInvertible] at hd
          | L t =>
            cases t with
            | not _ => exact ih hle h
            | join _ _ =>
              simp only [Bool.and_eq_true] at h ⊢
              exact ⟨ih hle h.1, ih hle h.2⟩
            | _ => simp [AnTerm.isInvertible] at hd
          | R t =>
            cases t with
            | not _ => exact ih hle h
            | meet _ _ =>
              simp only [Bool.and_eq_true] at h ⊢
              exact ⟨ih hle h.1, ih hle h.2⟩
            | _ => simp [AnTerm.isInvertible] at hd
        · have hd' : d.isInvertible = false := Bool.eq_false_iff.mpr hd
          rw [decideOL_opti_of_not_inv hg' hd'] at h ⊢
          exact decideOL_opti_nonInv_mono (fun _ _ ↦ ih hle) h

/-! ### Size-Non-Increasing Invertibility on `CFProof` and Completeness of `decideOL_opti` -/

private def CFProof.invNotL1Aux : ∀ (fuel : ℕ) {a : Term} {d : AnTerm}
    (p : CFProof (.L (.not a)) d), p.size ≤ fuel → { q : CFProof (.R a) d // q.size ≤ p.size }
  | 0, _, _, p, h => by have := p.size_pos; omega
  | fuel + 1, _, _, p, h =>
    match p with
    | .weakenL p' => ⟨.weakenL p', by simp⟩
    | .weakenR p' =>
      let ⟨q, hq⟩ := invNotL1Aux fuel p' (by simp at h; omega)
      ⟨.weakenR q, by simp; omega⟩
    | .contractR p' =>
      let ⟨q1, hq1⟩ := invNotL1Aux fuel p' (by simp at h; omega)
      let ⟨q2, hq2⟩ := invNotL1Aux fuel q1.swap (by simp at h ⊢; omega)
      ⟨.contractR q2.swap, by simp at hq2 ⊢; omega⟩
    | .notL_1 p' => ⟨p', by simp⟩
    | .andL1_2 p' =>
      let ⟨q, hq⟩ := invNotL1Aux fuel p' (by simp at h; omega)
      ⟨.andL1_2 q, by simp; omega⟩
    | .andL2_2 p' =>
      let ⟨q, hq⟩ := invNotL1Aux fuel p' (by simp at h; omega)
      ⟨.andL2_2 q, by simp; omega⟩
    | .orL_2 p1 p2 =>
      let ⟨q1, hq1⟩ := invNotL1Aux fuel p1 (by simp at h; omega)
      let ⟨q2, hq2⟩ := invNotL1Aux fuel p2 (by simp at h; omega)
      ⟨.orL_2 q1 q2, by simp; omega⟩
    | .notL_2 p' =>
      let ⟨q, hq⟩ := invNotL1Aux fuel p' (by simp at h; omega)
      ⟨.notL_2 q, by simp; omega⟩
    | .orR1_2 p' =>
      let ⟨q, hq⟩ := invNotL1Aux fuel p' (by simp at h; omega)
      ⟨.orR1_2 q, by simp; omega⟩
    | .orR2_2 p' =>
      let ⟨q, hq⟩ := invNotL1Aux fuel p' (by simp at h; omega)
      ⟨.orR2_2 q, by simp; omega⟩
    | .andR_2 p1 p2 =>
      let ⟨q1, hq1⟩ := invNotL1Aux fuel p1 (by simp at h; omega)
      let ⟨q2, hq2⟩ := invNotL1Aux fuel p2 (by simp at h; omega)
      ⟨.andR_2 q1 q2, by simp; omega⟩
    | .notR_2 p' =>
      let ⟨q, hq⟩ := invNotL1Aux fuel p' (by simp at h; omega)
      ⟨.notR_2 q, by simp; omega⟩

private def CFProof.invNotR2Aux : ∀ (fuel : ℕ) {a : Term} {g : AnTerm}
    (p : CFProof g (.R (.not a))), p.size ≤ fuel → { q : CFProof g (.L a) // q.size ≤ p.size }
  | 0, _, _, p, h => by have := p.size_pos; omega
  | fuel + 1, _, _, p, h =>
    match p with
    | .weakenR p' => ⟨.weakenR p', by simp⟩
    | .weakenL p' =>
      let ⟨q, hq⟩ := invNotR2Aux fuel p' (by simp at h; omega)
      ⟨.weakenL q, by simp; omega⟩
    | .contractL p' =>
      let ⟨q1, hq1⟩ := invNotR2Aux fuel p' (by simp at h; omega)
      let ⟨q2, hq2⟩ := invNotR2Aux fuel q1.swap (by simp at h ⊢; omega)
      ⟨.contractL q2.swap, by simp at hq2 ⊢; omega⟩
    | .notR_2 p' => ⟨p', by simp⟩
    | .andL1_1 p' =>
      let ⟨q, hq⟩ := invNotR2Aux fuel p' (by simp at h; omega)
      ⟨.andL1_1 q, by simp; omega⟩
    | .andL2_1 p' =>
      let ⟨q, hq⟩ := invNotR2Aux fuel p' (by simp at h; omega)
      ⟨.andL2_1 q, by simp; omega⟩
    | .orL_1 p1 p2 =>
      let ⟨q1, hq1⟩ := invNotR2Aux fuel p1 (by simp at h; omega)
      let ⟨q2, hq2⟩ := invNotR2Aux fuel p2 (by simp at h; omega)
      ⟨.orL_1 q1 q2, by simp; omega⟩
    | .notL_1 p' =>
      let ⟨q, hq⟩ := invNotR2Aux fuel p' (by simp at h; omega)
      ⟨.notL_1 q, by simp; omega⟩
    | .orR1_1 p' =>
      let ⟨q, hq⟩ := invNotR2Aux fuel p' (by simp at h; omega)
      ⟨.orR1_1 q, by simp; omega⟩
    | .orR2_1 p' =>
      let ⟨q, hq⟩ := invNotR2Aux fuel p' (by simp at h; omega)
      ⟨.orR2_1 q, by simp; omega⟩
    | .andR_1 p1 p2 =>
      let ⟨q1, hq1⟩ := invNotR2Aux fuel p1 (by simp at h; omega)
      let ⟨q2, hq2⟩ := invNotR2Aux fuel p2 (by simp at h; omega)
      ⟨.andR_1 q1 q2, by simp; omega⟩
    | .notR_1 p' =>
      let ⟨q, hq⟩ := invNotR2Aux fuel p' (by simp at h; omega)
      ⟨.notR_1 q, by simp; omega⟩

private def CFProof.invOrL1Aux (left : Bool) : ∀ (fuel : ℕ) {a b : Term} {d : AnTerm}
    (p : CFProof (.L (.join a b)) d), p.size ≤ fuel →
      { q : CFProof (.L (if left then a else b)) d // q.size ≤ p.size }
  | 0, _, _, _, p, h => by have := p.size_pos; omega
  | fuel + 1, _, _, _, p, h =>
    match p with
    | .weakenL p' => ⟨.weakenL p', by simp⟩
    | .weakenR p' =>
      let ⟨q, hq⟩ := invOrL1Aux left fuel p' (by simp at h; omega)
      ⟨.weakenR q, by simp; omega⟩
    | .contractR p' =>
      let ⟨q1, hq1⟩ := invOrL1Aux left fuel p' (by simp at h; omega)
      let ⟨q2, hq2⟩ := invOrL1Aux left fuel q1.swap (by simp at h ⊢; omega)
      ⟨.contractR q2.swap, by simp at hq2 ⊢; omega⟩
    | .orL_1 p1 p2 =>
      match left with
      | true => ⟨p1, by simp; omega⟩
      | false => ⟨p2, by simp⟩
    | .andL1_2 p' =>
      let ⟨q, hq⟩ := invOrL1Aux left fuel p' (by simp at h; omega)
      ⟨.andL1_2 q, by simp; omega⟩
    | .andL2_2 p' =>
      let ⟨q, hq⟩ := invOrL1Aux left fuel p' (by simp at h; omega)
      ⟨.andL2_2 q, by simp; omega⟩
    | .orL_2 p1 p2 =>
      let ⟨q1, hq1⟩ := invOrL1Aux left fuel p1 (by simp at h; omega)
      let ⟨q2, hq2⟩ := invOrL1Aux left fuel p2 (by simp at h; omega)
      ⟨.orL_2 q1 q2, by simp; omega⟩
    | .notL_2 p' =>
      let ⟨q, hq⟩ := invOrL1Aux left fuel p' (by simp at h; omega)
      ⟨.notL_2 q, by simp; omega⟩
    | .orR1_2 p' =>
      let ⟨q, hq⟩ := invOrL1Aux left fuel p' (by simp at h; omega)
      ⟨.orR1_2 q, by simp; omega⟩
    | .orR2_2 p' =>
      let ⟨q, hq⟩ := invOrL1Aux left fuel p' (by simp at h; omega)
      ⟨.orR2_2 q, by simp; omega⟩
    | .andR_2 p1 p2 =>
      let ⟨q1, hq1⟩ := invOrL1Aux left fuel p1 (by simp at h; omega)
      let ⟨q2, hq2⟩ := invOrL1Aux left fuel p2 (by simp at h; omega)
      ⟨.andR_2 q1 q2, by simp; omega⟩
    | .notR_2 p' =>
      let ⟨q, hq⟩ := invOrL1Aux left fuel p' (by simp at h; omega)
      ⟨.notR_2 q, by simp; omega⟩

private def CFProof.invAndR2Aux (left : Bool) : ∀ (fuel : ℕ) {a b : Term} {g : AnTerm}
    (p : CFProof g (.R (.meet a b))), p.size ≤ fuel →
      { q : CFProof g (.R (if left then a else b)) // q.size ≤ p.size }
  | 0, _, _, _, p, h => by have := p.size_pos; omega
  | fuel + 1, _, _, _, p, h =>
    match p with
    | .weakenR p' => ⟨.weakenR p', by simp⟩
    | .weakenL p' =>
      let ⟨q, hq⟩ := invAndR2Aux left fuel p' (by simp at h; omega)
      ⟨.weakenL q, by simp; omega⟩
    | .contractL p' =>
      let ⟨q1, hq1⟩ := invAndR2Aux left fuel p' (by simp at h; omega)
      let ⟨q2, hq2⟩ := invAndR2Aux left fuel q1.swap (by simp at h ⊢; omega)
      ⟨.contractL q2.swap, by simp at hq2 ⊢; omega⟩
    | .andR_2 p1 p2 =>
      match left with
      | true => ⟨p1, by simp; omega⟩
      | false => ⟨p2, by simp⟩
    | .andL1_1 p' =>
      let ⟨q, hq⟩ := invAndR2Aux left fuel p' (by simp at h; omega)
      ⟨.andL1_1 q, by simp; omega⟩
    | .andL2_1 p' =>
      let ⟨q, hq⟩ := invAndR2Aux left fuel p' (by simp at h; omega)
      ⟨.andL2_1 q, by simp; omega⟩
    | .orL_1 p1 p2 =>
      let ⟨q1, hq1⟩ := invAndR2Aux left fuel p1 (by simp at h; omega)
      let ⟨q2, hq2⟩ := invAndR2Aux left fuel p2 (by simp at h; omega)
      ⟨.orL_1 q1 q2, by simp; omega⟩
    | .notL_1 p' =>
      let ⟨q, hq⟩ := invAndR2Aux left fuel p' (by simp at h; omega)
      ⟨.notL_1 q, by simp; omega⟩
    | .orR1_1 p' =>
      let ⟨q, hq⟩ := invAndR2Aux left fuel p' (by simp at h; omega)
      ⟨.orR1_1 q, by simp; omega⟩
    | .orR2_1 p' =>
      let ⟨q, hq⟩ := invAndR2Aux left fuel p' (by simp at h; omega)
      ⟨.orR2_1 q, by simp; omega⟩
    | .andR_1 p1 p2 =>
      let ⟨q1, hq1⟩ := invAndR2Aux left fuel p1 (by simp at h; omega)
      let ⟨q2, hq2⟩ := invAndR2Aux left fuel p2 (by simp at h; omega)
      ⟨.andR_1 q1 q2, by simp; omega⟩
    | .notR_1 p' =>
      let ⟨q, hq⟩ := invAndR2Aux left fuel p' (by simp at h; omega)
      ⟨.notR_1 q, by simp; omega⟩

private theorem decideOL_opti_complete_aux :
    ∀ (fSz fTm : ℕ) {g d : AnTerm} (p : CFProof g d),
      p.size ≤ fSz → g.size + d.size ≤ fTm → ∃ fuel, decideOL_opti fuel g d = true
  | 0, _, _, _, p, hsz, _ => by have := p.size_pos; omega
  | fSz + 1, fTm, g, d, p, hsz, htm => by
    have ihSz : ∀ {g' d' : AnTerm} (q : CFProof g' d'), q.size ≤ fSz →
        ∃ fuel, decideOL_opti fuel g' d' = true :=
      fun {g' d'} q hq ↦ decideOL_opti_complete_aux fSz (g'.size + d'.size) q hq le_rfl
    have ihTm : ∀ {g' d' : AnTerm} (q : CFProof g' d'),
        q.size ≤ fSz + 1 → g'.size + d'.size < g.size + d.size →
        ∃ fuel, decideOL_opti fuel g' d' = true := by
      intro g' d' q hq hlt
      cases fTm with
      | zero => omega
      | succ k => exact decideOL_opti_complete_aux (fSz + 1) k q hq (by omega)
    by_cases hg : g.isInvertible = true
    · cases g with
      | N => simp [AnTerm.isInvertible] at hg
      | L t =>
        cases t with
        | not a =>
          let ⟨q, hq⟩ := CFProof.invNotL1Aux p.size p le_rfl
          rcases ihTm q (by omega) (by simp) with ⟨n, hn⟩
          exact ⟨n + 1, by simp [decideOL_opti, hn]⟩
        | join a b =>
          let ⟨q1, hq1⟩ := CFProof.invOrL1Aux true p.size p le_rfl
          let ⟨q2, hq2⟩ := CFProof.invOrL1Aux false p.size p le_rfl
          rcases ihTm q1 (by omega) (by simp; omega) with ⟨n1, hn1⟩
          rcases ihTm q2 (by omega) (by simp; omega) with ⟨n2, hn2⟩
          have h1 := decideOL_opti_mono (le_max_left n1 n2) hn1
          have h2 := decideOL_opti_mono (le_max_right n1 n2) hn2
          exact ⟨max n1 n2 + 1, by simp only [decideOL_opti, Bool.and_eq_true]; exact ⟨h1, h2⟩⟩
        | _ => simp [AnTerm.isInvertible] at hg
      | R t =>
        cases t with
        | not a =>
          let ⟨q, hq⟩ := CFProof.invNotR2Aux p.swap.size p.swap le_rfl
          rcases ihTm q.swap (by simp at hq ⊢; omega)
            (by simp) with ⟨n, hn⟩
          exact ⟨n + 1, by simp [decideOL_opti, hn]⟩
        | meet a b =>
          let ⟨q1, hq1⟩ := CFProof.invAndR2Aux true p.swap.size p.swap le_rfl
          let ⟨q2, hq2⟩ := CFProof.invAndR2Aux false p.swap.size p.swap le_rfl
          rcases ihTm q1.swap (by simp at hq1 ⊢; omega)
            (by simp; omega) with ⟨n1, hn1⟩
          rcases ihTm q2.swap (by simp at hq2 ⊢; omega)
            (by simp; omega) with ⟨n2, hn2⟩
          have h1 := decideOL_opti_mono (le_max_left n1 n2) hn1
          have h2 := decideOL_opti_mono (le_max_right n1 n2) hn2
          exact ⟨max n1 n2 + 1, by simp only [decideOL_opti, Bool.and_eq_true]; exact ⟨h1, h2⟩⟩
        | _ => simp [AnTerm.isInvertible] at hg
    · have hg' : g.isInvertible = false := Bool.eq_false_iff.mpr hg
      by_cases hd : d.isInvertible = true
      · cases d with
        | N => simp [AnTerm.isInvertible] at hd
        | L t =>
          cases t with
          | not a =>
            let ⟨q, hq⟩ := CFProof.invNotL1Aux p.swap.size p.swap le_rfl
            rcases ihTm q.swap (by simp at hq ⊢; omega)
              (by simp) with ⟨n, hn⟩
            exact ⟨n + 1, by rw [decideOL_opti_of_not_inv_left hg']; exact hn⟩
          | join a b =>
            let ⟨q1, hq1⟩ := CFProof.invOrL1Aux true p.swap.size p.swap le_rfl
            let ⟨q2, hq2⟩ := CFProof.invOrL1Aux false p.swap.size p.swap le_rfl
            rcases ihTm q1.swap (by simp at hq1 ⊢; omega)
              (by simp; omega) with ⟨n1, hn1⟩
            rcases ihTm q2.swap (by simp at hq2 ⊢; omega)
              (by simp; omega) with ⟨n2, hn2⟩
            have h1 := decideOL_opti_mono (le_max_left n1 n2) hn1
            have h2 := decideOL_opti_mono (le_max_right n1 n2) hn2
            exact ⟨max n1 n2 + 1, by
              rw [decideOL_opti_of_not_inv_left hg']; simp only [Bool.and_eq_true]; exact ⟨h1, h2⟩⟩
          | _ => simp [AnTerm.isInvertible] at hd
        | R t =>
          cases t with
          | not a =>
            let ⟨q, hq⟩ := CFProof.invNotR2Aux p.size p le_rfl
            rcases ihTm q (by omega) (by simp) with ⟨n, hn⟩
            exact ⟨n + 1, by rw [decideOL_opti_of_not_inv_left hg']; exact hn⟩
          | meet a b =>
            let ⟨q1, hq1⟩ := CFProof.invAndR2Aux true p.size p le_rfl
            let ⟨q2, hq2⟩ := CFProof.invAndR2Aux false p.size p le_rfl
            rcases ihTm q1 (by omega) (by simp; omega) with ⟨n1, hn1⟩
            rcases ihTm q2 (by omega) (by simp; omega) with ⟨n2, hn2⟩
            have h1 := decideOL_opti_mono (le_max_left n1 n2) hn1
            have h2 := decideOL_opti_mono (le_max_right n1 n2) hn2
            exact ⟨max n1 n2 + 1, by
              rw [decideOL_opti_of_not_inv_left hg']; simp only [Bool.and_eq_true]; exact ⟨h1, h2⟩⟩
          | _ => simp [AnTerm.isInvertible] at hd
      · have hd' : d.isInvertible = false := Bool.eq_false_iff.mpr hd
        cases p with
        | hypL _ =>
          exact ⟨1, by rw [decideOL_opti_of_not_inv hg' hd']; simp [decideOL_opti_nonInv]⟩
        | hypR _ =>
          exact ⟨1, by rw [decideOL_opti_of_not_inv hg' hd']; simp [decideOL_opti_nonInv]⟩
        | weakenR p' =>
          rcases ihSz p' (by simp at hsz; omega) with ⟨n, hn⟩
          cases d with
          | N => exact ⟨n, hn⟩
          | L _ | R _ =>
            exact ⟨n + 1, by rw [decideOL_opti_of_not_inv hg' hd']; simp [decideOL_opti_nonInv, hn]⟩
        | weakenL p' =>
          rcases ihSz p' (by simp at hsz; omega) with ⟨n, hn⟩
          cases g with
          | N => exact ⟨n, hn⟩
          | L _ | R _ =>
            exact ⟨n + 1, by rw [decideOL_opti_of_not_inv hg' hd']; simp [decideOL_opti_nonInv, hn]⟩
        | contractR p' =>
          rcases ihSz p' (by simp at hsz; omega) with ⟨n, hn⟩
          exact ⟨n + 1, by rw [decideOL_opti_of_not_inv hg' hd']; simp [decideOL_opti_nonInv, hn]⟩
        | contractL p' =>
          rcases ihSz p' (by simp at hsz; omega) with ⟨n, hn⟩
          exact ⟨n + 1, by rw [decideOL_opti_of_not_inv hg' hd']; simp [decideOL_opti_nonInv, hn]⟩
        | andL1_1 p' =>
          rcases ihSz p' (by simp at hsz; omega) with ⟨n, hn⟩
          exact ⟨n + 1, by rw [decideOL_opti_of_not_inv hg' hd']; simp [decideOL_opti_nonInv, hn]⟩
        | andL2_1 p' =>
          rcases ihSz p' (by simp at hsz; omega) with ⟨n, hn⟩
          exact ⟨n + 1, by rw [decideOL_opti_of_not_inv hg' hd']; simp [decideOL_opti_nonInv, hn]⟩
        | orR1_2 p' =>
          rcases ihSz p' (by simp at hsz; omega) with ⟨n, hn⟩
          exact ⟨n + 1, by rw [decideOL_opti_of_not_inv hg' hd']; simp [decideOL_opti_nonInv, hn]⟩
        | orR2_2 p' =>
          rcases ihSz p' (by simp at hsz; omega) with ⟨n, hn⟩
          exact ⟨n + 1, by rw [decideOL_opti_of_not_inv hg' hd']; simp [decideOL_opti_nonInv, hn]⟩
        | andL1_2 p' =>
          rcases ihSz p' (by simp at hsz; omega) with ⟨n, hn⟩
          exact ⟨n + 1, by rw [decideOL_opti_of_not_inv hg' hd']; simp [decideOL_opti_nonInv, hn]⟩
        | andL2_2 p' =>
          rcases ihSz p' (by simp at hsz; omega) with ⟨n, hn⟩
          exact ⟨n + 1, by rw [decideOL_opti_of_not_inv hg' hd']; simp [decideOL_opti_nonInv, hn]⟩
        | orR1_1 p' =>
          rcases ihSz p' (by simp at hsz; omega) with ⟨n, hn⟩
          exact ⟨n + 1, by rw [decideOL_opti_of_not_inv hg' hd']; simp [decideOL_opti_nonInv, hn]⟩
        | orR2_1 p' =>
          rcases ihSz p' (by simp at hsz; omega) with ⟨n, hn⟩
          exact ⟨n + 1, by rw [decideOL_opti_of_not_inv hg' hd']; simp [decideOL_opti_nonInv, hn]⟩
        | orL_1 _ _ | notL_1 _ | andR_1 _ _ | notR_1 _ =>
          simp [AnTerm.isInvertible] at hg'
        | orL_2 _ _ | notL_2 _ | andR_2 _ _ | notR_2 _ =>
          simp [AnTerm.isInvertible] at hd'

/-- Completeness of `decideOL_opti`: every provable sequent is accepted by `decideOL_opti`
for sufficiently large fuel. -/
theorem decideOL_opti_complete (g d : AnTerm) (h : Nonempty (OLProof (g, d))) :
    ∃ fuel, decideOL_opti fuel g d = true := by
  rcases h with ⟨p⟩
  let cf := p.toCFProof
  exact decideOL_opti_complete_aux cf.size (g.size + d.size) cf le_rfl le_rfl

/-- Exact equivalence between `decideOL_opti` and `OLProof` provability. -/
theorem exists_decideOL_opti_iff_provable (g d : AnTerm) :
    (∃ fuel, decideOL_opti fuel g d = true) ↔ Nonempty (OLProof (g, d)) :=
  ⟨fun ⟨fuel, h⟩ ↦ decideOL_opti_sound fuel g d h, decideOL_opti_complete g d⟩

/-- Reflection lemma for ortholattice inequalities using `decideOL_opti` (`sect:memoization`). -/
theorem eval_le_of_decideOL_opti {fuel : ℕ} {s t : Term}
    (h : decideOL_opti fuel (.L s) (.R t) = true)
    {α : Type*} [Ortholattice α] (v : ℕ → α) : s.eval v ≤ t.eval v := by
  rcases decideOL_opti_sound fuel (.L s) (.R t) h with ⟨p⟩
  exact p.sound_le v

/-- Reflection lemma for ortholattice equalities using `decideOL_opti` (`sect:memoization`). -/
theorem eval_eq_of_decideOL_opti {fuel : ℕ} {s t : Term}
    (h1 : decideOL_opti fuel (.L s) (.R t) = true)
    (h2 : decideOL_opti fuel (.L t) (.R s) = true)
    {α : Type*} [Ortholattice α] (v : ℕ → α) : s.eval v = t.eval v :=
  le_antisymm (eval_le_of_decideOL_opti h1 v) (eval_le_of_decideOL_opti h2 v)

end Papers.arxiv_2501_09418
