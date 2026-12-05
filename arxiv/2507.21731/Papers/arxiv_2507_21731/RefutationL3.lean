module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel Marcus, Frank Westers, Anne
   Nijsten, "Modelling Arbitrary Computations in the Symbolic Model using an Equational Theory
   for Bounded Binary Circuits", arXiv:2507.21731, https://arxiv.org/abs/2507.21731. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Nontrivial.Defs
public import Papers.arxiv_2507_21731.CompletenessL0L1

/-!
# Refutation of Theorem 4 (`(Σ, B₃, Δ₃)` Completeness for `L_3`)

This module refutes Theorem 4 of arXiv:2507.21731 (`main.tex:519-521`, Appendix B
`main.tex:911-962`), which claims that the equational theory `(Σ, B₃, Δ₃)` (Table 6 /
Listing 5) is complete with respect to `L_3`.

We construct an 18-element order-sorted `Σ`-algebra `CounterElem` (splitting the two
2-variable parity functions XOR and XNOR into positive-disjunction and outer-negation
copies) that models every equation in `B₃` and every rule in `Δ₃`. Evaluating the two
logically equivalent size-3 XOR circuits
`xorPos = ¬(¬b₀ ∨ b₁) ∨ ¬(b₀ ∨ ¬b₁)` and
`xorNeg = ¬(¬(b₀ ∨ b₁) ∨ ¬(¬b₀ ∨ ¬b₁))`
in `CounterElem` yields distinct elements, proving not only that they fail to rewrite
modulo `B₃` to the same normal form, but even that they are not equivalent in the full
undirected equational theory `E₃ = B₃ ∪ Δ₃` (for any variable type with at least two
distinct bit variables, including `ℕ`).

We also record the 3-variable multiplexer counterexample (Table 7 entry 3.4) and prove
that Table 7 entry 3.6 (`¬(¬(b₀ ∨ b₁) ∨ b₂) ∨ b₃`, `main.tex:545`) is not a normal form
of `(Σ, B₃, Δ₃)`.

## Main definitions

- `CounterElem`: 18-element order-sorted `Σ`-algebra modeling `B₃ ∪ Δ₃`.
- `xorPos`, `xorNeg`: minimal 2-variable size-3 XOR counterexample circuits in `L_3`.
- `muxPos`, `muxNeg`: 3-variable size-3 multiplexer counterexample circuits in `L_3`.
- `nf36Term`: Table 7 entry 3.6 circuit `¬(¬(b₀ ∨ b₁) ∨ b₂) ∨ b₃`.

## Main results

- `not_congrEquiv_E3_xor`: `xorPos` and `xorNeg` are not provably equivalent in `B₃ ∪ Δ₃`.
- `not_eqvComplete_L3`: `(Σ, B₃, Δ₃)` is not equationally complete for `L_3`.
- `not_complete_L3`, `not_complete_L3_nat`: disproof of Theorem 4 (`main.tex:519-521`).
- `not_congrEquiv_E3_mux`: 3-variable multiplexer counterexample in `L_3`.
- `not_normal_E3_nf36Term`: Table 7 entry 3.6 is reducible under `ruleDistr`.
-/

public section

namespace Papers.arxiv_2507_21731

universe u v

/-! ### 18-Element Order-Sorted Countermodel of `E₃ = B₃ ∪ Δ₃` -/

/-- Carrier of the 18-element order-sorted `Σ`-algebra modeling `B₃ ∪ Δ₃`: the 16 2-variable
Boolean truth tables `Fin 16`, with XOR (`6`) and XNOR (`9`) split into positive (`false`)
and outer-negated (`true`) copies. -/
@[ext]
structure CounterElem : Type where
  /-- 4-bit truth table on `(b₀, b₁)` (`0 = ⊥`, `15 = ⊤`, `3 = b₀`, `5 = b₁`, `6 = XOR`,
  `9 = XNOR`). -/
  tt : Fin 16
  /-- Tag distinguishing outer-negated XOR/XNOR (`true`) from disjunctive XOR/XNOR (`false`). -/
  isNegForm : Bool
  /-- Only XOR (`6`) and XNOR (`9`) carry a `true` negation-form tag. -/
  valid : isNegForm = false ∨ tt = 6 ∨ tt = 9
  deriving DecidableEq

namespace CounterElem

/-- Bottom element `⊥ = ¬⊤` (`tt = 0`). -/
def bot : CounterElem := ⟨0, false, Or.inl rfl⟩

/-- Top element `⊤` (`tt = 15`). -/
def top : CounterElem := ⟨15, false, Or.inl rfl⟩

/-- The 6 elements of the `bit` subsort: `{⊥, ⊤, b₀, ¬b₀, b₁, ¬b₁}`. -/
def bitElem : Fin 6 → CounterElem
  | ⟨0, _⟩ => ⟨0, false, Or.inl rfl⟩
  | ⟨1, _⟩ => ⟨15, false, Or.inl rfl⟩
  | ⟨2, _⟩ => ⟨3, false, Or.inl rfl⟩
  | ⟨3, _⟩ => ⟨12, false, Or.inl rfl⟩
  | ⟨4, _⟩ => ⟨5, false, Or.inl rfl⟩
  | ⟨5, _⟩ => ⟨10, false, Or.inl rfl⟩

/-- Negation operation on `CounterElem`: complements the 4-bit truth table and flips
`isNegForm` on XOR/XNOR (`6 ↔ 9`). -/
def neg (x : CounterElem) : CounterElem where
  tt := ⟨15 - x.tt.val, by omega⟩
  isNegForm := if x.tt = 6 ∨ x.tt = 9 then !x.isNegForm else false
  valid := by
    by_cases h : x.tt = 6 ∨ x.tt = 9
    · rcases h with h6 | h9
      · right; right; ext; simp [h6]
      · right; left; ext; simp [h9]
    · left; simp [h]

private theorem lor_lt_16 (a b : Fin 16) : a.val ||| b.val < 16 := by
  have ha : a.val < 2 ^ 4 := a.isLt
  have hb : b.val < 2 ^ 4 := b.isLt
  exact Nat.or_lt_two_pow ha hb

/-- Disjunction operation on `CounterElem`: `bot` is identity, idempotent on equal elements,
and otherwise takes bitwise OR with tag `false`. -/
def disj (x y : CounterElem) : CounterElem :=
  if x = bot then y
  else if y = bot then x
  else if x = y then x
  else ⟨⟨x.tt.val ||| y.tt.val, lor_lt_16 x.tt y.tt⟩, false, Or.inl rfl⟩

private theorem eq_bot_iff (x : CounterElem) : x = bot ↔ x.tt = 0 := by
  constructor
  · rintro rfl; rfl
  · intro htt
    rcases x with ⟨tt, tag, hv⟩
    dsimp at htt; subst htt
    have ht : tag = false := by
      rcases hv with h | h | h
      · exact h
      · cases h
      · cases h
    subst ht; rfl

/-- `neg` is an involution on `CounterElem`. -/
theorem neg_neg (x : CounterElem) : x.neg.neg = x := by
  ext
  · simp only [neg]; omega
  · rcases x with ⟨tt, tag, hv⟩
    simp only [neg]
    by_cases h : tt = 6 ∨ tt = 9
    · rcases h with rfl | rfl <;> simp
    · have h6 : tt ≠ 6 := fun h' => h (Or.inl h')
      have h9 : tt ≠ 9 := fun h' => h (Or.inr h')
      have htag : tag = false := by rcases hv with ht | ht | ht <;> simp_all
      have hn : ¬ ((⟨15 - tt.val, by omega⟩ : Fin 16) = 6 ∨
          (⟨15 - tt.val, by omega⟩ : Fin 16) = 9) := by
        rintro (h' | h')
        · apply h9; ext; have := congrArg Fin.val h'; dsimp at this; omega
        · apply h6; ext; have := congrArg Fin.val h'; dsimp at this; omega
      simp [hn, htag]

/-- `disj` is commutative on `CounterElem`. -/
theorem disj_comm (x y : CounterElem) : x.disj y = y.disj x := by
  unfold disj
  by_cases hx : x = bot
  · subst hx; by_cases hy : y = bot <;> simp [hy]
  · by_cases hy : y = bot
    · subst hy; simp [hx]
    · by_cases hxy : x = y
      · subst hxy; simp [hx]
      · have hyx : y ≠ x := Ne.symm hxy
        simp only [hx, hy, hxy, hyx, ↓reduceIte]
        ext
        · exact Nat.or_comm x.tt.val y.tt.val
        · rfl

/-- `disj` annihilates with `top`. -/
theorem disj_top (x : CounterElem) : x.disj top = top := by
  unfold disj
  by_cases hx : x = bot
  · simp [hx]
  · have htb : top ≠ bot := by intro h; cases h
    by_cases hxt : x = top
    · simp [hxt, htb]
    · simp only [hx, htb, hxt, ↓reduceIte]
      ext
      · change x.tt.val ||| 15 = 15
        have h15 : ∀ n : Fin 16, n.val ||| 15 = 15 := by decide
        exact h15 x.tt
      · rfl

/-- `disj` has `neg top = bot` as right identity. -/
theorem disj_neg_top (x : CounterElem) : x.disj top.neg = x := by
  have hnt : top.neg = bot := by decide
  rw [hnt]
  unfold disj
  by_cases hx : x = bot <;> simp [hx]

private theorem disj_tt (x y : CounterElem) : (x.disj y).tt.val = x.tt.val ||| y.tt.val := by
  unfold disj
  by_cases hx : x = bot
  · subst hx; simp [bot]
  · by_cases hy : y = bot
    · subst hy
      simp only [hx, ↓reduceIte]
      change x.tt.val = x.tt.val ||| 0
      rw [Nat.or_zero]
    · by_cases hxy : x = y
      · subst hxy; simp [hx, Nat.or_self]
      · simp [hx, hy, hxy]

private theorem disj_ne_bot {x y : CounterElem} (hx : x ≠ bot) : x.disj y ≠ bot := by
  intro h0
  rw [eq_bot_iff] at h0
  have hv : (x.disj y).tt.val = 0 := congrArg Fin.val h0
  rw [disj_tt] at hv
  exact hx ((eq_bot_iff x).mpr (Fin.ext (Nat.or_eq_zero_iff.mp hv).1))

private theorem disj_disj_eq_false_of_not_all_eq {x y z : CounterElem}
    (hx : x ≠ bot) (hy : y ≠ bot) (hz : z ≠ bot) (hneq : ¬ (x = y ∧ y = z)) :
    (x.disj y).disj z =
      ⟨⟨(x.tt.val ||| y.tt.val) ||| z.tt.val, by
        have h1 := lor_lt_16 x.tt y.tt
        exact lor_lt_16 ⟨x.tt.val ||| y.tt.val, h1⟩ z.tt⟩, false, Or.inl rfl⟩ := by
  have hxy_nb : x.disj y ≠ bot := disj_ne_bot hx
  unfold disj at *
  simp only [hxy_nb, hz, ↓reduceIte]
  by_cases heq : (if x = bot then y else if y = bot then x else if x = y then x else
      ⟨⟨x.tt.val ||| y.tt.val, lor_lt_16 x.tt y.tt⟩, false, Or.inl rfl⟩) = z
  · simp only [heq, ↓reduceIte]
    have htag : z.isNegForm = false := by
      simp only [hx, hy, ↓reduceIte] at heq
      by_cases hxy : x = y
      · simp only [hxy, ↓reduceIte] at heq
        exact (hneq ⟨hxy, heq⟩).elim
      · simp only [hxy, ↓reduceIte] at heq
        rw [← heq]
    have htt : z.tt.val = x.tt.val ||| y.tt.val := by
      have := congrArg (fun e : CounterElem => e.tt.val) heq
      rw [← this]
      change (x.disj y).tt.val = x.tt.val ||| y.tt.val
      exact disj_tt x y
    ext
    · change z.tt.val = (x.tt.val ||| y.tt.val) ||| z.tt.val
      rw [← htt, Nat.or_self]
    · exact htag
  · simp only [heq, ↓reduceIte]
    ext
    · change (x.disj y).tt.val ||| z.tt.val = (x.tt.val ||| y.tt.val) ||| z.tt.val
      rw [disj_tt]
    · rfl

/-- `disj` is associative on `CounterElem`. -/
theorem disj_assoc (x y z : CounterElem) : (x.disj y).disj z = x.disj (y.disj z) := by
  by_cases hx : x = bot
  · subst hx; simp [disj]
  · by_cases hy : y = bot
    · subst hy
      have h1 : x.disj bot = x := by simp [disj, hx]
      have h2 : bot.disj z = z := by simp [disj]
      rw [h1, h2]
    · by_cases hz : z = bot
      · subst hz
        have h1 : y.disj bot = y := by simp [disj, hy]
        have hxy_ne : x.disj y ≠ bot := disj_ne_bot hx
        have h2 : (x.disj y).disj bot = x.disj y := by rw [disj]; simp [hxy_ne]
        rw [h1, h2]
      · by_cases hall : x = y ∧ y = z
        · rcases hall with ⟨rfl, rfl⟩
          simp [disj, hx]
        · have hneq' : ¬ (z = y ∧ y = x) := fun ⟨h1, h2⟩ => hall ⟨h2.symm, h1.symm⟩
          rw [disj_disj_eq_false_of_not_all_eq hx hy hz hall,
            disj_comm x (y.disj z), disj_comm y z,
            disj_disj_eq_false_of_not_all_eq hz hy hx hneq']
          ext
          · change (x.tt.val ||| y.tt.val) ||| z.tt.val = (z.tt.val ||| y.tt.val) ||| x.tt.val
            rw [Nat.or_comm z.tt.val y.tt.val, Nat.or_comm (y.tt.val ||| z.tt.val) x.tt.val,
              Nat.or_assoc]
          · rfl

/-- The 6-element `bit` subsort is closed under `neg`. -/
theorem bitElem_neg_mem (i : Fin 6) : ∃ j : Fin 6, (bitElem i).neg = bitElem j := by
  revert i; decide

/-- Every bit-sort rule of `Δ₃` holds universally on the 6-element `bit` subsort. -/
private theorem bit_rules_hold :
    (∀ i : Fin 6, (bitElem i).disj (bitElem i) = bitElem i) ∧
    (∀ i : Fin 6, (bitElem i).disj (bitElem i).neg = top) ∧
    (∀ i j : Fin 6,
      ((bitElem i).disj (bitElem j)).neg.disj (bitElem i) =
        (bitElem i).disj (bitElem j).neg) ∧
    (∀ i j : Fin 6,
      ((bitElem i).disj (bitElem j)).neg.disj (bitElem i).neg = (bitElem i).neg) ∧
    (∀ i j : Fin 6,
      ((bitElem i).neg.disj (bitElem j)).neg.disj (bitElem i) = bitElem i) ∧
    (∀ i j k : Fin 6,
      ((bitElem i).disj ((bitElem j).disj (bitElem k)).neg).neg =
        ((bitElem i).disj (bitElem j).neg).neg.disj
          ((bitElem i).disj (bitElem k).neg).neg) ∧
    (∀ i j k : Fin 6,
      (((bitElem i).disj (bitElem j)).neg.disj ((bitElem i).disj (bitElem k)).neg).neg =
        (bitElem i).disj ((bitElem j).neg.disj (bitElem k).neg).neg) ∧
    (∀ i j : Fin 6,
      ((bitElem i).disj (bitElem j)).neg.disj ((bitElem i).disj (bitElem j)).neg =
        ((bitElem i).disj (bitElem j)).neg) ∧
    (∀ i j : Fin 6,
      ((bitElem i).disj (bitElem j)).neg.disj ((bitElem i).neg.disj (bitElem j)).neg =
        (bitElem j).neg) ∧
    (∀ i j k : Fin 6,
      (((bitElem i).disj (bitElem j)).disj (bitElem k)).neg.disj (bitElem i) =
        (bitElem i).disj ((bitElem j).disj (bitElem k)).neg) ∧
    (∀ i j k : Fin 6,
      (((bitElem i).disj (bitElem j)).disj (bitElem k)).neg.disj (bitElem i).neg =
        (bitElem i).neg) ∧
    (∀ i j k : Fin 6,
      (((bitElem i).neg.disj (bitElem j)).disj (bitElem k)).neg.disj (bitElem i) =
        bitElem i) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Homomorphic interpretation of any order-sorted term `Term β γ` in `CounterElem`. -/
def interp {β : Type u} {γ : Type v} (vb : β → Fin 6) (vc : γ → CounterElem) :
    Term β γ → CounterElem
  | .top => top
  | .bvar b => bitElem (vb b)
  | .cvar c => vc c
  | .not t => (interp vb vc t).neg
  | .or t₁ t₂ => (interp vb vc t₁).disj (interp vb vc t₂)

@[simp] theorem interp_top {β : Type u} {γ : Type v} (vb : β → Fin 6) (vc : γ → CounterElem) :
    interp vb vc .top = top := by rfl
@[simp] theorem interp_bvar {β : Type u} {γ : Type v} (vb : β → Fin 6) (vc : γ → CounterElem)
    (b : β) : interp vb vc (.bvar b) = bitElem (vb b) := by rfl
@[simp] theorem interp_cvar {β : Type u} {γ : Type v} (vb : β → Fin 6) (vc : γ → CounterElem)
    (c : γ) : interp vb vc (.cvar c) = vc c := by rfl
@[simp] theorem interp_not {β : Type u} {γ : Type v} (vb : β → Fin 6) (vc : γ → CounterElem)
    (t : Term β γ) : interp vb vc (.not t) = (interp vb vc t).neg := by rfl
@[simp] theorem interp_or {β : Type u} {γ : Type v} (vb : β → Fin 6) (vc : γ → CounterElem)
    (t₁ t₂ : Term β γ) :
    interp vb vc (.or t₁ t₂) = (interp vb vc t₁).disj (interp vb vc t₂) := by rfl

/-- Any term of sort `bit` evaluates into the 6-element `bit` subsort of `CounterElem`. -/
theorem interp_mem_bit {β : Type u} {γ : Type v} (vb : β → Fin 6) (vc : γ → CounterElem)
    {t : Term β γ} (ht : t.leastSort = .bit) :
    ∃ i : Fin 6, interp vb vc t = bitElem i := by
  induction t with
  | top => exact ⟨1, rfl⟩
  | bvar b => exact ⟨vb b, rfl⟩
  | cvar _ => simp at ht
  | not t ih =>
    simp only [Term.leastSort_not] at ht
    obtain ⟨i, hi⟩ := ih ht
    obtain ⟨j, hj⟩ := bitElem_neg_mem i
    exact ⟨j, by simp [hi, hj]⟩
  | or _ _ _ _ => simp at ht

/-- Soundness of `CounterElem`: every equational consequence of `B₃ ∪ Δ₃` holds in `CounterElem`,
for arbitrary variable types `β` and `γ`. -/
theorem interp_eq_of_congrEquiv_E3 {β : Type u} {γ : Type v}
    (vb : β → Fin 6) (vc : γ → CounterElem) {t₁ t₂ : Term β γ}
    (h : CongrEquiv (B₃ ∪ Δ₃) t₁ t₂) :
    interp vb vc t₁ = interp vb vc t₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | not _ ih => simp [ih]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | rule heq σ =>
    obtain ⟨i0, hi0⟩ := interp_mem_bit vb vc (σ.bit_sort 0)
    obtain ⟨i1, hi1⟩ := interp_mem_bit vb vc (σ.bit_sort 1)
    obtain ⟨i2, hi2⟩ := interp_mem_bit vb vc (σ.bit_sort 2)
    have hbr := bit_rules_hold
    rcases heq with (rfl | rfl) | (((rfl | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl))
    · simp only [eqComm_lhs, eqComm_rhs, Subst.apply_or, Subst.apply_cvar, interp_or]
      exact disj_comm _ _
    · simp only [eqAssoc_lhs, eqAssoc_rhs, Subst.apply_or, Subst.apply_cvar, interp_or]
      exact disj_assoc _ _ _
    · simp only [ruleDoubleNeg_lhs, ruleDoubleNeg_rhs, Subst.apply_not, Subst.apply_cvar, interp_not
        ]
      exact neg_neg _
    · simp only [ruleAnnihilation_lhs, ruleAnnihilation_rhs, Subst.apply_or, Subst.apply_top,
        Subst.apply_cvar, interp_or, interp_top]
      exact disj_top _
    · simp only [ruleIdentity_lhs, ruleIdentity_rhs, Subst.apply_or, Subst.apply_not,
        Subst.apply_top, Subst.apply_cvar, interp_or, interp_not, interp_top]
      exact disj_neg_top _
    · simp only [ruleIdem0_lhs, ruleIdem0_rhs, Subst.apply_or, Subst.apply_bvar, interp_or, hi0]
      exact hbr.1 i0
    · simp only [ruleCompl_lhs, ruleCompl_rhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar,
        Subst.apply_top, interp_or, interp_not, interp_top, hi0]
      exact hbr.2.1 i0
    · simp only [ruleDistrCompl_lhs, ruleDistrCompl_rhs, Subst.apply_or, Subst.apply_not,
        Subst.apply_bvar, interp_or, interp_not, hi0, hi1]
      exact hbr.2.2.1 i0 i1
    · simp only [ruleAbsorption_lhs, ruleAbsorption_rhs, Subst.apply_or, Subst.apply_not,
        Subst.apply_bvar, interp_or, interp_not, hi0, hi1]
      exact hbr.2.2.2.1 i0 i1
    · simp only [ruleAbsorptionDual_lhs, ruleAbsorptionDual_rhs, Subst.apply_or, Subst.apply_not,
        Subst.apply_bvar, interp_or, interp_not, hi0, hi1]
      exact hbr.2.2.2.2.1 i0 i1
    · simp only [ruleDistr_lhs, ruleDistr_rhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar,
        interp_or, interp_not, hi0, hi1, hi2]
      exact hbr.2.2.2.2.2.1 i0 i1 i2
    · simp only [ruleDistrDual_lhs, ruleDistrDual_rhs, Subst.apply_or, Subst.apply_not,
        Subst.apply_bvar, interp_or, interp_not, hi0, hi1, hi2]
      exact hbr.2.2.2.2.2.2.1 i0 i1 i2
    · simp only [ruleIdem1_lhs, ruleIdem1_rhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar,
        interp_or, interp_not, hi0, hi1]
      exact hbr.2.2.2.2.2.2.2.1 i0 i1
    · simp only [ruleDistr1_lhs, ruleDistr1_rhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar,
        interp_or, interp_not, hi0, hi1]
      exact hbr.2.2.2.2.2.2.2.2.1 i0 i1
    · simp only [ruleDistr2_lhs, ruleDistr2_rhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar,
        interp_or, interp_not, hi0, hi1, hi2]
      exact hbr.2.2.2.2.2.2.2.2.2.1 i0 i1 i2
    · simp only [ruleAbs2_lhs, ruleAbs2_rhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar,
        interp_or, interp_not, hi0, hi1, hi2]
      exact hbr.2.2.2.2.2.2.2.2.2.2.1 i0 i1 i2
    · simp only [ruleAbs2Dual_lhs, ruleAbs2Dual_rhs, Subst.apply_or, Subst.apply_not,
        Subst.apply_bvar, interp_or, interp_not, hi0, hi1, hi2]
      exact hbr.2.2.2.2.2.2.2.2.2.2.2 i0 i1 i2

end CounterElem

/-! ### Minimal 2-Variable XOR Counterexample to Theorem 4 (`main.tex:519-521`) -/

/-- Positive-disjunction size-3 XOR circuit `¬(¬b₀ ∨ b₁) ∨ ¬(b₀ ∨ ¬b₁)` in `L_3`. -/
@[expose] def xorPos {β : Type u} (b₀ b₁ : β) : BitCircuit β :=
  .or (.not (.or (.not (.bvar b₀)) (.bvar b₁))) (.not (.or (.bvar b₀) (.not (.bvar b₁))))

/-- Outer-negated size-3 XOR circuit `¬(¬(b₀ ∨ b₁) ∨ ¬(¬b₀ ∨ ¬b₁))` in `L_3`
(Table 7 entry 3.3 with outer negation). -/
@[expose] def xorNeg {β : Type u} (b₀ b₁ : β) : BitCircuit β :=
  .not (.or (.not (.or (.bvar b₀) (.bvar b₁))) (.not (.or (.not (.bvar b₀)) (.not (.bvar b₁)))))

/-- `xorPos b₀ b₁` belongs to `L_3` (exact size 3). -/
theorem xorPos_mem_lang3 {β : Type u} (b₀ b₁ : β) : xorPos b₀ b₁ ∈ Lang 3 := by
  rw [mem_lang_iff]; simp [xorPos]

/-- `xorNeg b₀ b₁` belongs to `L_3` (exact size 3). -/
theorem xorNeg_mem_lang3 {β : Type u} (b₀ b₁ : β) : xorNeg b₀ b₁ ∈ Lang 3 := by
  rw [mem_lang_iff]; simp [xorNeg]

/-- `xorPos b₀ b₁` and `xorNeg b₀ b₁` are logically equivalent (both compute `b₀ ⊕ b₁`). -/
theorem xorPos_logEquiv_xorNeg {β : Type u} (b₀ b₁ : β) :
    LogEquiv (xorPos b₀ b₁) (xorNeg b₀ b₁) := by
  refine LogEquiv.intro fun V => ?_
  simp only [xorPos, xorNeg, Term.eval_or, Term.eval_not, Term.eval_bvar]
  cases V b₀ <;> cases V b₁ <;> rfl

/-- When `b₀ ≠ b₁`, `xorPos b₀ b₁` and `xorNeg b₀ b₁` are not provably equivalent even in
the full undirected equational theory `E₃ = B₃ ∪ Δ₃` (and even when embedded in `Term β γ`
with arbitrary circuit variables `γ`). -/
theorem not_congrEquiv_E3_xor_embed {β : Type u} {γ : Type v} {b₀ b₁ : β} (hne : b₀ ≠ b₁) :
    ¬ CongrEquiv (B₃ ∪ Δ₃) ((xorPos b₀ b₁).embed (γ := γ)) ((xorNeg b₀ b₁).embed (γ := γ)) := by
  classical
  intro heq
  let vb : β → Fin 6 := fun b => if b = b₀ then 2 else if b = b₁ then 4 else 0
  let vc : γ → CounterElem := fun _ => CounterElem.bot
  have hval := CounterElem.interp_eq_of_congrEquiv_E3 vb vc heq
  have hvb0 : vb b₀ = 2 := by simp [vb]
  have hvb1 : vb b₁ = 4 := by simp [vb, hne.symm]
  simp only [xorPos, xorNeg, Term.embed_or, Term.embed_not, Term.embed_bvar,
    CounterElem.interp_or, CounterElem.interp_not, CounterElem.interp_bvar, hvb0, hvb1] at hval
  exact absurd hval (by decide)

/-- `xorPos b₀ b₁` and `xorNeg b₀ b₁` are not equivalent in `E₃ = B₃ ∪ Δ₃` on `BitCircuit β`. -/
theorem not_congrEquiv_E3_xor {β : Type u} {b₀ b₁ : β} (hne : b₀ ≠ b₁) :
    ¬ CongrEquiv (B₃ ∪ Δ₃) (xorPos b₀ b₁) (xorNeg b₀ b₁) := by
  intro h
  exact not_congrEquiv_E3_xor_embed (γ := Empty) hne h.embed

/-- Refutation of undirected equational completeness for `(Σ, B₃, Δ₃)` on `L_3`
(`main.tex:320,519-521`), for any bit-variable type with at least two distinct variables. -/
theorem not_eqvComplete_L3 {β : Type u} [Nontrivial β] :
    ¬ IsEqvCompleteOn (β := β) B₃ Δ₃ (Lang 3) := by
  intro hcomp
  obtain ⟨b₀, b₁, hne⟩ := exists_pair_ne β
  exact not_congrEquiv_E3_xor hne
    (hcomp.apply (xorPos_mem_lang3 b₀ b₁) (xorNeg_mem_lang3 b₀ b₁)
      (xorPos_logEquiv_xorNeg b₀ b₁))

/-- Disproof of Theorem 4 (`main.tex:519-521`): `(Σ, B₃, Δ₃)` is NOT complete with respect to
`L_3` for any bit-variable type with at least two distinct variables. -/
theorem not_complete_L3 {β : Type u} [Nontrivial β] :
    ¬ IsCompleteOn (β := β) B₃ Δ₃ (Lang 3) :=
  fun hcomp => not_eqvComplete_L3 (isEqvCompleteOn_of_isCompleteOn hcomp)

/-- Concrete specialization of the disproof of Theorem 4 (`main.tex:519-521`) to the paper's
countably infinite bit-variable set `X_bit = {b₀, b₁, ...}` (`ℕ`). -/
theorem not_complete_L3_nat : ¬ IsCompleteOn (β := ℕ) B₃ Δ₃ (Lang 3) :=
  not_complete_L3

/-! ### Second Counterexample Family (3-Variable MUX, Table 7 Entry 3.4) -/

/-- Positive-disjunction size-3 multiplexer `¬(b₀ ∨ ¬b₁) ∨ ¬(¬b₀ ∨ ¬b₂)` in `L_3`. -/
def muxPos {β : Type u} (b₀ b₁ b₂ : β) : BitCircuit β :=
  .or (.not (.or (.bvar b₀) (.not (.bvar b₁)))) (.not (.or (.not (.bvar b₀)) (.not (.bvar b₂))))

/-- Outer-negated size-3 multiplexer `¬(¬(b₀ ∨ b₁) ∨ ¬(¬b₀ ∨ b₂))` in `L_3`
(Table 7 entry 3.4 with outer negation). -/
def muxNeg {β : Type u} (b₀ b₁ b₂ : β) : BitCircuit β :=
  .not (.or (.not (.or (.bvar b₀) (.bvar b₁))) (.not (.or (.not (.bvar b₀)) (.bvar b₂))))

/-- `muxPos b₀ b₁ b₂` belongs to `L_3`. -/
theorem muxPos_mem_lang3 {β : Type u} (b₀ b₁ b₂ : β) : muxPos b₀ b₁ b₂ ∈ Lang 3 := by
  rw [mem_lang_iff]; simp [muxPos]

/-- `muxNeg b₀ b₁ b₂` belongs to `L_3`. -/
theorem muxNeg_mem_lang3 {β : Type u} (b₀ b₁ b₂ : β) : muxNeg b₀ b₁ b₂ ∈ Lang 3 := by
  rw [mem_lang_iff]; simp [muxNeg]

/-- `muxPos` and `muxNeg` are logically equivalent (both compute `ite b₀ b₂ b₁`). -/
theorem muxPos_logEquiv_muxNeg {β : Type u} (b₀ b₁ b₂ : β) :
    LogEquiv (muxPos b₀ b₁ b₂) (muxNeg b₀ b₁ b₂) := by
  refine LogEquiv.intro fun V => ?_
  simp only [muxPos, muxNeg, Term.eval_or, Term.eval_not, Term.eval_bvar]
  cases V b₀ <;> cases V b₁ <;> cases V b₂ <;> rfl

/-- When `b₀, b₁, b₂` are pairwise distinct, `muxPos` and `muxNeg` are not provably equivalent
in `E₃ = B₃ ∪ Δ₃` (witnessed by `CounterElem` via `b₀ ↦ b₀`, `b₁ ↦ b₁`, `b₂ ↦ ¬b₁`). -/
theorem not_congrEquiv_E3_mux {β : Type u} {b₀ b₁ b₂ : β}
    (h01 : b₀ ≠ b₁) (h02 : b₀ ≠ b₂) (h12 : b₁ ≠ b₂) :
    ¬ CongrEquiv (B₃ ∪ Δ₃) (muxPos b₀ b₁ b₂) (muxNeg b₀ b₁ b₂) := by
  classical
  intro heq
  let vb : β → Fin 6 :=
    fun b => if b = b₀ then 2 else if b = b₁ then 4 else if b = b₂ then 5 else 0
  let vc : Empty → CounterElem := Empty.elim
  have hval := CounterElem.interp_eq_of_congrEquiv_E3 vb vc heq
  have hvb0 : vb b₀ = 2 := by simp [vb]
  have hvb1 : vb b₁ = 4 := by simp [vb, h01.symm]
  have hvb2 : vb b₂ = 5 := by simp [vb, h02.symm, h12.symm]
  simp only [muxPos, muxNeg, CounterElem.interp_or, CounterElem.interp_not,
    CounterElem.interp_bvar, hvb0, hvb1, hvb2] at hval
  exact absurd hval (by decide)

/-! ### Reducibility of Table 7 Entry 3.6 (`main.tex:545`) -/

/-- Table 7 entry 3.6 (`main.tex:545`): `¬(¬(b₀ ∨ b₁) ∨ b₂) ∨ b₃`, listed as a normal form
of `E₃`. -/
def nf36Term {β : Type u} (b₀ b₁ b₂ b₃ : β) : BitCircuit β :=
  .or (.not (.or (.not (.or (.bvar b₀) (.bvar b₁))) (.bvar b₂))) (.bvar b₃)

/-- `nf36Term` belongs to `L_3` (exact size 3). -/
theorem nf36Term_mem_lang3 {β : Type u} (b₀ b₁ b₂ b₃ : β) :
    nf36Term b₀ b₁ b₂ b₃ ∈ Lang 3 := by
  rw [mem_lang_iff]; simp [nf36Term]

/-- Table 7 entry 3.6 (`main.tex:545`) is NOT a normal form of `(Σ, B₃, Δ₃)`: its subterm
`¬(¬(b₀ ∨ b₁) ∨ b₂)` reduces via `ruleDistr` modulo `B₃`, producing a size-4 circuit. -/
theorem not_normal_E3_nf36Term {β : Type u} (b₀ b₁ b₂ b₃ : β) :
    ¬ Relation.Normal (StepMod B₃ Δ₃) (nf36Term b₀ b₁ b₂ b₃) := by
  intro hn
  have hDistr : ruleDistr ∈ Δ₃ := Or.inr (Or.inl rfl)
  let σ := mkBSubst (β := β) (γ := Empty) (.bvar b₂) (.bvar b₀) (.bvar b₁)
    (Term.leastSort_bvar b₂) (Term.leastSort_bvar b₀) (Term.leastSort_bvar b₁)
  have hsub : StepMod (β := β) (γ := Empty) B₃ Δ₃
      (.not (.or (.not (.or (.bvar b₀) (.bvar b₁))) (.bvar b₂)))
      (.or (.not (.or (.bvar b₂) (.not (.bvar b₀))))
        (.not (.or (.bvar b₂) (.not (.bvar b₁))))) := by
    refine StepMod.of_congrEquiv_left (congr_comm (Or.inl rfl) _ _).not ?_
    simpa [σ] using StepMod.of_rule (B := B₃) hDistr σ
  exact hn ⟨_, hsub.orLeft⟩

end Papers.arxiv_2507_21731

end
