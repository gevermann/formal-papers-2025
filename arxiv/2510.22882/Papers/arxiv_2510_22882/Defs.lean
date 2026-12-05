module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Joshi, "Multi-Way Co-Ranking:
   Index-Space Partitioning of Sorted Sequences Without Merge", arXiv:2510.22882,
   https://arxiv.org/abs/2510.22882. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sort
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WithBot

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma

/-!
# Multi-Way Co-Ranking: Core Definitions and Canonical Co-Rank Theory

Core definitions and structural properties for the multi-way co-ranking problem from
Amit Joshi, *Multi-Way Co-Ranking: Index-Space Partitioning of Sorted Sequences Without Merge*,
`arXiv:2510.22882` (Sections 1, 3, and 6).

## Main definitions

- `ExtVal`, `negInf`, `posInf`, `ofVal`: value domain extended with `-∞` and `+∞` sentinels.
- `BoundaryKey`: lexicographically tie-broken boundary keys `(v, t)` (Section 3,
  `main.tex:141-159`).
- `totalLen`, `IsFeasible`, `IsWithinBounds`: sequence length sum and cut-vector feasibility.
- `leftVal`, `rightVal`, `leftKey`, `rightKey`: per-sequence left and right boundary values.
- `maxLeftVal`, `minRightVal`, `maxLeftKey`, `minRightKey`, `imbalancePotential`:
  global frontier extrema and imbalance potential `Φ(i) = max_t ℓ_t - min_t r_t`.
- `IsValidCoRank`, `IsCanonicalCoRank`: valid and canonically tie-broken co-rank vectors.
- `canonicalCoRank`: explicit construction of the canonical tie-broken co-rank vector.

## Main results

- `canonicalCoRank_isCanonical`: existence of a canonical tie-broken co-rank vector.
- `canonical_separation`: for any feasible `idx ≠ idx*`, the max-left index `p` strictly exceeds
  `idx* p`, the min-right index `q` is strictly below `idx* q`, and `r_q < ℓ_p` in key order.
- `IsCanonicalCoRank.unique`: uniqueness of the canonical tie-broken co-rank vector.
- `IsValidCoRank.prefix_le_suffix`, `IsValidCoRank.maxLeftVal_le`, `IsValidCoRank.le_minRightVal`,
  `IsValidCoRank.imbalancePotential_le`: merge-partitioning and global optimality properties of
  valid co-rank vectors.
-/

public section

namespace Papers.arxiv_2510_22882

section ExtendedValues

/-- Value domain extended with `-∞` (`negInf`) and `+∞` (`posInf`) boundary sentinels
(Section 1, `main.tex:77`; Section 3, `main.tex:141-151`). -/
public abbrev ExtVal (α : Type*) := WithTop (WithBot α)

/-- Lexicographically ordered `(boundary value, list index)` key implementing the paper's
tie-breaking convention where lower list indices are smaller (Section 3, `main.tex:153-159`). -/
public abbrev BoundaryKey (α : Type*) (m : ℕ) := ExtVal α ×ₗ Fin m

/-- The `-∞` sentinel for an empty left prefix `i_t = 0`. -/
@[expose] public def negInf {α : Type*} : ExtVal α :=
  ((⊥ : WithBot α) : WithTop (WithBot α))

/-- The `+∞` sentinel for an empty right suffix `i_t = n_t`. -/
@[expose] public def posInf {α : Type*} : ExtVal α :=
  (⊤ : WithTop (WithBot α))

/-- Embed a finite sequence value into `ExtVal α`. -/
@[expose] public def ofVal {α : Type*} (a : α) : ExtVal α :=
  ((a : WithBot α) : WithTop (WithBot α))

/-- Difference `x - y` on `ExtVal α` taking value `⊥` (`-∞`) at sentinel boundaries and
`some (a - b)` on finite values `x = ofVal a`, `y = ofVal b`. -/
@[expose] public def extSub {α : Type*} [Sub α] (x y : ExtVal α) : WithBot α :=
  match x, y with
  | some (some a), some (some b) => some (a - b)
  | _, _ => ⊥

variable {α : Type*}

@[simp] public theorem ofVal_ne_negInf (a : α) : ofVal a ≠ negInf := by
  simp [ofVal, negInf]

@[simp] public theorem ofVal_ne_posInf (a : α) : ofVal a ≠ posInf := by
  simp [ofVal, posInf]

@[simp] public theorem negInf_ne_posInf : (negInf : ExtVal α) ≠ posInf :=
  WithTop.coe_ne_top

@[simp] public theorem posInf_ne_negInf : (posInf : ExtVal α) ≠ negInf :=
  negInf_ne_posInf.symm

/-- Injectivity of the finite-value embedding `ofVal`. -/
public theorem ofVal_injective : Function.Injective (ofVal : α → ExtVal α) := by
  intro a b h
  simpa [ofVal] using h

@[simp] public theorem ofVal_eq_ofVal {a b : α} : ofVal a = ofVal b ↔ a = b :=
  ofVal_injective.eq_iff

/-- Every element of `ExtVal α` other than `posInf` is either `negInf` or `ofVal a`. -/
public theorem eq_negInf_or_exists_ofVal {x : ExtVal α} (hx : x ≠ posInf) :
    x = negInf ∨ ∃ a : α, x = ofVal a := by
  cases x with
  | none => exact (hx rfl).elim
  | some y =>
    cases y with
    | bot => exact Or.inl rfl
    | coe a => exact Or.inr ⟨a, rfl⟩

/-- Every element of `ExtVal α` other than `negInf` is either `posInf` or `ofVal a`. -/
public theorem eq_posInf_or_exists_ofVal {x : ExtVal α} (hx : x ≠ negInf) :
    x = posInf ∨ ∃ a : α, x = ofVal a := by
  cases x with
  | none => exact Or.inl rfl
  | some y =>
    cases y with
    | bot => exact (hx rfl).elim
    | coe a => exact Or.inr ⟨a, rfl⟩

section Order

variable [LinearOrder α]

@[simp] public theorem negInf_le (x : ExtVal α) : negInf ≤ x := by
  cases x with
  | none => exact le_top
  | some y => exact WithTop.coe_le_coe.mpr bot_le

@[simp] public theorem le_posInf (x : ExtVal α) : x ≤ posInf :=
  le_top

@[simp] public theorem negInf_lt_ofVal (a : α) : negInf < ofVal a :=
  WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe a)

@[simp] public theorem ofVal_lt_posInf (a : α) : ofVal a < posInf :=
  WithTop.coe_lt_top _

@[simp] public theorem negInf_lt_posInf : (negInf : ExtVal α) < posInf :=
  WithTop.coe_lt_top _

@[simp] public theorem ofVal_le_ofVal {a b : α} : ofVal a ≤ ofVal b ↔ a ≤ b := by
  simp [ofVal]

@[simp] public theorem ofVal_lt_ofVal {a b : α} : ofVal a < ofVal b ↔ a < b := by
  simp [ofVal]

end Order

section Sub

@[simp] public theorem extSub_ofVal [Sub α] (a b : α) :
    extSub (ofVal a) (ofVal b) = (a - b : α) := rfl

@[simp] public theorem extSub_negInf [Sub α] (y : ExtVal α) :
    extSub negInf y = ⊥ := rfl

@[simp] public theorem extSub_posInf [Sub α] (x : ExtVal α) :
    extSub x posInf = ⊥ := by
  cases x with
  | none => rfl
  | some y => cases y <;> rfl

variable [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Non-positivity of `extSub x y` is equivalent to `x ≤ y` whenever `x ≠ +∞` and `y ≠ -∞`. -/
public theorem extSub_le_zero_iff {x y : ExtVal α} (hx : x ≠ posInf) (hy : y ≠ negInf) :
    extSub x y ≤ ((0 : α) : WithBot α) ↔ x ≤ y := by
  rcases eq_negInf_or_exists_ofVal hx with rfl | ⟨a, rfl⟩
  · simp
  · rcases eq_posInf_or_exists_ofVal hy with rfl | ⟨b, rfl⟩
    · simp
    · simp only [extSub_ofVal, WithBot.coe_le_coe, sub_nonpos, ofVal_le_ofVal]

/-- Strict positivity of `extSub x y` is equivalent to `y < x` whenever `x ≠ +∞` and `y ≠ -∞`. -/
public theorem zero_lt_extSub_iff {x y : ExtVal α} (hx : x ≠ posInf) (hy : y ≠ negInf) :
    ((0 : α) : WithBot α) < extSub x y ↔ y < x := by
  rw [← not_le, ← not_le, extSub_le_zero_iff hx hy]

/-- Monotonicity of `extSub` in its first argument and antitonicity in its second argument. -/
public theorem extSub_le_extSub {x₁ x₂ y₁ y₂ : ExtVal α}
    (hx₂ : x₂ ≠ posInf) (hy₁ : y₁ ≠ negInf) (hy₂ : y₂ ≠ negInf)
    (hx : x₁ ≤ x₂) (hy : y₂ ≤ y₁) :
    extSub x₁ y₁ ≤ extSub x₂ y₂ := by
  have hx₁ : x₁ ≠ posInf := by
    intro h
    rw [h] at hx
    exact hx₂ (top_unique hx)
  rcases eq_negInf_or_exists_ofVal hx₁ with rfl | ⟨a₁, rfl⟩
  · simp
  · rcases eq_posInf_or_exists_ofVal hy₁ with rfl | ⟨b₁, rfl⟩
    · simp
    · rcases eq_negInf_or_exists_ofVal hx₂ with rfl | ⟨a₂, rfl⟩
      · exact (not_le_of_gt (negInf_lt_ofVal a₁) hx).elim
      · rcases eq_posInf_or_exists_ofVal hy₂ with rfl | ⟨b₂, rfl⟩
        · exact (not_le_of_gt (ofVal_lt_posInf b₁) hy).elim
        · simp only [extSub_ofVal, WithBot.coe_le_coe]
          exact sub_le_sub (ofVal_le_ofVal.mp hx) (ofVal_le_ofVal.mp hy)

end Sub

end ExtendedValues

section CoRankDefs

variable {α : Type*} {m : ℕ}

/-- Total length `N = ∑ t, |L_t|` of a family of `m` sequences (`main.tex:71, 135`). -/
@[expose] public def totalLen (L : Fin m → List α) : ℕ :=
  ∑ t : Fin m, (L t).length

/-- Sum expansion of `totalLen`. -/
public theorem totalLen_eq_sum (L : Fin m → List α) :
    totalLen L = ∑ t : Fin m, (L t).length :=
  rfl

/-- Feasibility of a cut-index vector `idx`: each `idx t ≤ |L_t|` and `∑ t, idx t = K`
(`main.tex:73, 137`). -/
@[expose] public def IsFeasible (L : Fin m → List α) (K : ℕ) (idx : Fin m → ℕ) : Prop :=
  (∀ t : Fin m, idx t ≤ (L t).length) ∧ ∑ t : Fin m, idx t = K

/-- Bounded feasibility `Lb[t] ≤ idx[t] ≤ Ub[t] ≤ |L_t|` with `∑ t, idx[t] = K`
(`main.tex:137`). -/
@[expose] public def IsWithinBounds (L : Fin m → List α)
    (lb ub : Fin m → ℕ) (K : ℕ) (idx : Fin m → ℕ) : Prop :=
  (∀ t : Fin m, lb t ≤ idx t ∧ idx t ≤ ub t ∧ ub t ≤ (L t).length) ∧ ∑ t : Fin m, idx t = K

/-- Left boundary value `ℓ_t`: `-∞` if `idx t = 0`, else `L_t[idx t - 1]` (`main.tex:77, 142-145`).
Returns `-∞` if `idx t > |L_t|` to remain total. -/
@[expose] public def leftVal (L : Fin m → List α) (idx : Fin m → ℕ) (t : Fin m) : ExtVal α :=
  if h : 0 < idx t ∧ idx t ≤ (L t).length then
    ofVal ((L t)[idx t - 1]'(by omega))
  else
    negInf

/-- Right boundary value `r_t`: `+∞` if `idx t = |L_t|`, else `L_t[idx t]`
(`main.tex:77, 147-150`). -/
@[expose] public def rightVal (L : Fin m → List α) (idx : Fin m → ℕ) (t : Fin m) : ExtVal α :=
  if h : idx t < (L t).length then
    ofVal ((L t)[idx t]'h)
  else
    posInf

/-- Tie-broken left boundary key `(ℓ_t, t)` used by max-heap `HL` (`main.tex:142-145, 167`). -/
@[expose] public def leftKey (L : Fin m → List α) (idx : Fin m → ℕ) (t : Fin m) :
    BoundaryKey α m :=
  toLex (leftVal L idx t, t)

/-- Tie-broken right boundary key `(r_t, t)` used by min-heap `HR` (`main.tex:147-150, 168`). -/
@[expose] public def rightKey (L : Fin m → List α) (idx : Fin m → ℕ) (t : Fin m) :
    BoundaryKey α m :=
  toLex (rightVal L idx t, t)

/-- Underlying pair of `leftKey L idx t`. -/
public theorem ofLex_leftKey (L : Fin m → List α) (idx : Fin m → ℕ) (t : Fin m) :
    ofLex (leftKey L idx t) = (leftVal L idx t, t) :=
  rfl

/-- Underlying pair of `rightKey L idx t`. -/
public theorem ofLex_rightKey (L : Fin m → List α) (idx : Fin m → ℕ) (t : Fin m) :
    ofLex (rightKey L idx t) = (rightVal L idx t, t) :=
  rfl

@[simp] public theorem leftVal_zero (L : Fin m → List α) (idx : Fin m → ℕ) {t : Fin m}
    (h : idx t = 0) : leftVal L idx t = negInf := by
  simp [leftVal, h]

/-- Evaluation of `leftVal` when `0 < idx t ≤ (L t).length`. -/
public theorem leftVal_of_pos (L : Fin m → List α) (idx : Fin m → ℕ) {t : Fin m}
    (hpos : 0 < idx t) (hle : idx t ≤ (L t).length) :
    leftVal L idx t = ofVal ((L t)[idx t - 1]'(by omega)) := by
  simp [leftVal, hpos, hle]

/-- Evaluation of `rightVal` when `idx t < (L t).length`. -/
public theorem rightVal_of_lt (L : Fin m → List α) (idx : Fin m → ℕ) {t : Fin m}
    (hlt : idx t < (L t).length) :
    rightVal L idx t = ofVal ((L t)[idx t]'hlt) := by
  simp [rightVal, hlt]

@[simp] public theorem rightVal_of_ge (L : Fin m → List α) (idx : Fin m → ℕ) {t : Fin m}
    (hge : (L t).length ≤ idx t) : rightVal L idx t = posInf := by
  simp [rightVal, not_lt.mpr hge]

@[simp] public theorem leftVal_ne_posInf (L : Fin m → List α) (idx : Fin m → ℕ) (t : Fin m) :
    leftVal L idx t ≠ posInf := by
  unfold leftVal
  split_ifs <;> simp

@[simp] public theorem rightVal_ne_negInf (L : Fin m → List α) (idx : Fin m → ℕ) (t : Fin m) :
    rightVal L idx t ≠ negInf := by
  unfold rightVal
  split_ifs <;> simp

/-- `leftVal` depends only on the `t`-th coordinate of `idx`. -/
public theorem leftVal_congr {L : Fin m → List α} {i₁ i₂ : Fin m → ℕ} {t : Fin m}
    (h : i₁ t = i₂ t) : leftVal L i₁ t = leftVal L i₂ t := by
  simp [leftVal, h]

/-- `rightVal` depends only on the `t`-th coordinate of `idx`. -/
public theorem rightVal_congr {L : Fin m → List α} {i₁ i₂ : Fin m → ℕ} {t : Fin m}
    (h : i₁ t = i₂ t) : rightVal L i₁ t = rightVal L i₂ t := by
  simp [rightVal, h]

/-- `leftKey` depends only on the `t`-th coordinate of `idx`. -/
public theorem leftKey_congr {L : Fin m → List α} {i₁ i₂ : Fin m → ℕ} {t : Fin m}
    (h : i₁ t = i₂ t) : leftKey L i₁ t = leftKey L i₂ t := by
  simp [leftKey, leftVal_congr h]

/-- `rightKey` depends only on the `t`-th coordinate of `idx`. -/
public theorem rightKey_congr {L : Fin m → List α} {i₁ i₂ : Fin m → ℕ} {t : Fin m}
    (h : i₁ t = i₂ t) : rightKey L i₁ t = rightKey L i₂ t := by
  simp [rightKey, rightVal_congr h]

section SortedOrder

variable [LinearOrder α]

/-- Lexicographic order characterization between `leftKey` and `rightKey`. -/
public theorem leftKey_le_rightKey_iff (L : Fin m → List α) (idx : Fin m → ℕ) (s t : Fin m) :
    leftKey L idx s ≤ rightKey L idx t ↔
      leftVal L idx s < rightVal L idx t ∨ (leftVal L idx s = rightVal L idx t ∧ s ≤ t) :=
  Prod.Lex.le_iff

/-- Maximum left boundary value `max_t ℓ_t` across all `m` sequences (`main.tex:75`). -/
@[expose] public def maxLeftVal (L : Fin m → List α) (idx : Fin m → ℕ) (hm : 0 < m) : ExtVal α :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) (leftVal L idx)

/-- Minimum right boundary value `min_t r_t` across all `m` sequences (`main.tex:75`). -/
@[expose] public def minRightVal (L : Fin m → List α) (idx : Fin m → ℕ) (hm : 0 < m) : ExtVal α :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) (rightVal L idx)

/-- Maximum tie-broken left key `max_t (ℓ_t, t)` (`main.tex:167, 214`). -/
@[expose] public def maxLeftKey (L : Fin m → List α) (idx : Fin m → ℕ) (hm : 0 < m) :
    BoundaryKey α m :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) (leftKey L idx)

/-- Minimum tie-broken right key `min_t (r_t, t)` (`main.tex:168, 215`). -/
@[expose] public def minRightKey (L : Fin m → List α) (idx : Fin m → ℕ) (hm : 0 < m) :
    BoundaryKey α m :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) (rightKey L idx)

/-- Valid multi-way co-rank vector: feasible cut indices satisfying `max_t ℓ_t ≤ min_t r_t`
(`main.tex:72-76, 152, 281`). -/
@[expose] public def IsValidCoRank (L : Fin m → List α) (K : ℕ) (idx : Fin m → ℕ) : Prop :=
  IsFeasible L K idx ∧ ∀ s t : Fin m, leftVal L idx s ≤ rightVal L idx t

/-- Canonically tie-broken co-rank vector satisfying `max_t (ℓ_t, t) ≤_lex min_t (r_t, t)`,
matching the authoritative stopping condition of Algorithm 2 (`main.tex:153-159, 216`). -/
@[expose] public def IsCanonicalCoRank (L : Fin m → List α) (K : ℕ) (idx : Fin m → ℕ) : Prop :=
  IsFeasible L K idx ∧ ∀ s t : Fin m, leftKey L idx s ≤ rightKey L idx t

/-- Every canonical tie-broken co-rank vector is a valid co-rank vector. -/
public theorem IsCanonicalCoRank.isValidCoRank {L : Fin m → List α} {K : ℕ} {idx : Fin m → ℕ}
    (h : IsCanonicalCoRank L K idx) : IsValidCoRank L K idx :=
  ⟨h.1, fun s t ↦ Prod.Lex.monotone_fst _ _ (h.2 s t)⟩

/-- `leftVal L idx t ≤ maxLeftVal L idx hm` for every `t`. -/
public theorem leftVal_le_maxLeftVal (L : Fin m → List α) (idx : Fin m → ℕ) (hm : 0 < m)
    (t : Fin m) : leftVal L idx t ≤ maxLeftVal L idx hm :=
  Finset.le_sup' (leftVal L idx) (Finset.mem_univ t)

/-- `minRightVal L idx hm ≤ rightVal L idx t` for every `t`. -/
public theorem minRightVal_le_rightVal (L : Fin m → List α) (idx : Fin m → ℕ) (hm : 0 < m)
    (t : Fin m) : minRightVal L idx hm ≤ rightVal L idx t :=
  Finset.inf'_le (rightVal L idx) (Finset.mem_univ t)

/-- `leftKey L idx t ≤ maxLeftKey L idx hm` for every `t`. -/
public theorem leftKey_le_maxLeftKey (L : Fin m → List α) (idx : Fin m → ℕ) (hm : 0 < m)
    (t : Fin m) : leftKey L idx t ≤ maxLeftKey L idx hm :=
  Finset.le_sup' (leftKey L idx) (Finset.mem_univ t)

/-- `minRightKey L idx hm ≤ rightKey L idx t` for every `t`. -/
public theorem minRightKey_le_rightKey (L : Fin m → List α) (idx : Fin m → ℕ) (hm : 0 < m)
    (t : Fin m) : minRightKey L idx hm ≤ rightKey L idx t :=
  Finset.inf'_le (rightKey L idx) (Finset.mem_univ t)

/-- There exists an index `p` attaining `maxLeftVal`. -/
public theorem exists_maxLeftVal (L : Fin m → List α) (idx : Fin m → ℕ) (hm : 0 < m) :
    ∃ p : Fin m, leftVal L idx p = maxLeftVal L idx hm := by
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) (leftVal L idx)
  exact ⟨p, hp.symm⟩

/-- There exists an index `q` attaining `minRightVal`. -/
public theorem exists_minRightVal (L : Fin m → List α) (idx : Fin m → ℕ) (hm : 0 < m) :
    ∃ q : Fin m, rightVal L idx q = minRightVal L idx hm := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) (rightVal L idx)
  exact ⟨q, hq.symm⟩

/-- There exists an index `p` attaining `maxLeftKey`. -/
public theorem exists_maxLeftKey (L : Fin m → List α) (idx : Fin m → ℕ) (hm : 0 < m) :
    ∃ p : Fin m, leftKey L idx p = maxLeftKey L idx hm := by
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) (leftKey L idx)
  exact ⟨p, hp.symm⟩

/-- There exists an index `q` attaining `minRightKey`. -/
public theorem exists_minRightKey (L : Fin m → List α) (idx : Fin m → ℕ) (hm : 0 < m) :
    ∃ q : Fin m, rightKey L idx q = minRightKey L idx hm := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) (rightKey L idx)
  exact ⟨q, hq.symm⟩

@[simp] public theorem maxLeftVal_ne_posInf (L : Fin m → List α) (idx : Fin m → ℕ) (hm : 0 < m) :
    maxLeftVal L idx hm ≠ posInf := by
  obtain ⟨p, hp⟩ := exists_maxLeftVal L idx hm
  rw [← hp]
  exact leftVal_ne_posInf L idx p

@[simp] public theorem minRightVal_ne_negInf (L : Fin m → List α) (idx : Fin m → ℕ) (hm : 0 < m) :
    minRightVal L idx hm ≠ negInf := by
  obtain ⟨q, hq⟩ := exists_minRightVal L idx hm
  rw [← hq]
  exact rightVal_ne_negInf L idx q

/-- Equivalence between `IsValidCoRank` and the `max_t ℓ_t ≤ min_t r_t` frontier inequality. -/
public theorem isValidCoRank_iff_max_le_min {L : Fin m → List α} {K : ℕ} {idx : Fin m → ℕ}
    (hm : 0 < m) :
    IsValidCoRank L K idx ↔ IsFeasible L K idx ∧ maxLeftVal L idx hm ≤ minRightVal L idx hm := by
  constructor
  · rintro ⟨hfeas, hle⟩
    refine ⟨hfeas, ?_⟩
    rw [maxLeftVal, minRightVal, Finset.sup'_le_iff]
    intro s _
    rw [Finset.le_inf'_iff]
    intro t _
    exact hle s t
  · rintro ⟨hfeas, hle⟩
    exact ⟨hfeas, fun s t ↦
      (leftVal_le_maxLeftVal L idx hm s).trans (hle.trans (minRightVal_le_rightVal L idx hm t))⟩

/-- Equivalence between `IsCanonicalCoRank` and the tie-broken key inequality
`max_t (ℓ_t, t) ≤_lex min_t (r_t, t)`. -/
public theorem isCanonicalCoRank_iff_max_le_min {L : Fin m → List α} {K : ℕ} {idx : Fin m → ℕ}
    (hm : 0 < m) :
    IsCanonicalCoRank L K idx ↔
      IsFeasible L K idx ∧ maxLeftKey L idx hm ≤ minRightKey L idx hm := by
  constructor
  · rintro ⟨hfeas, hle⟩
    refine ⟨hfeas, ?_⟩
    rw [maxLeftKey, minRightKey, Finset.sup'_le_iff]
    intro s _
    rw [Finset.le_inf'_iff]
    intro t _
    exact hle s t
  · rintro ⟨hfeas, hle⟩
    exact ⟨hfeas, fun s t ↦
      (leftKey_le_maxLeftKey L idx hm s).trans (hle.trans (minRightKey_le_rightKey L idx hm t))⟩

/-- In a sorted sequence, `leftVal` is monotone in the cut index. -/
public theorem leftVal_mono {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {i₁ i₂ : Fin m → ℕ} {t : Fin m} (h12 : i₁ t ≤ i₂ t) (h2 : i₂ t ≤ (L t).length) :
    leftVal L i₁ t ≤ leftVal L i₂ t := by
  by_cases h1 : i₁ t = 0
  · simp [h1]
  · have h1pos : 0 < i₁ t := Nat.pos_of_ne_zero h1
    have h2pos : 0 < i₂ t := lt_of_lt_of_le h1pos h12
    rw [leftVal_of_pos L i₁ h1pos (le_trans h12 h2), leftVal_of_pos L i₂ h2pos h2, ofVal_le_ofVal]
    exact (List.sortedLE_iff_getElem_le_getElem_of_le.mp (hL t)) (by omega)

/-- In a sorted sequence, `rightVal` is monotone in the cut index. -/
public theorem rightVal_mono {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {i₁ i₂ : Fin m → ℕ} {t : Fin m} (h12 : i₁ t ≤ i₂ t) :
    rightVal L i₁ t ≤ rightVal L i₂ t := by
  by_cases h2 : i₂ t < (L t).length
  · have h1 : i₁ t < (L t).length := lt_of_le_of_lt h12 h2
    rw [rightVal_of_lt L i₁ h1, rightVal_of_lt L i₂ h2, ofVal_le_ofVal]
    exact (List.sortedLE_iff_getElem_le_getElem_of_le.mp (hL t)) h12
  · rw [rightVal_of_ge L i₂ (not_lt.mp h2)]
    exact le_posInf _

/-- In a sorted sequence, `leftVal` never exceeds `rightVal` at the same valid cut index. -/
public theorem leftVal_le_rightVal {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {idx : Fin m → ℕ} {t : Fin m} (hle : idx t ≤ (L t).length) :
    leftVal L idx t ≤ rightVal L idx t := by
  by_cases h0 : idx t = 0
  · simp [h0]
  · by_cases hlt : idx t < (L t).length
    · rw [leftVal_of_pos L idx (Nat.pos_of_ne_zero h0) hle, rightVal_of_lt L idx hlt,
        ofVal_le_ofVal]
      exact (List.sortedLE_iff_getElem_le_getElem_of_le.mp (hL t)) (by omega)
    · rw [rightVal_of_ge L idx (not_lt.mp hlt)]
      exact le_posInf _

/-- If `i₁ t < i₂ t ≤ |L_t|` in a sorted sequence, then `r_t(i₁) ≤ ℓ_t(i₂)`. -/
public theorem rightVal_le_leftVal_of_lt {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {i₁ i₂ : Fin m → ℕ} {t : Fin m} (hlt : i₁ t < i₂ t) (h2 : i₂ t ≤ (L t).length) :
    rightVal L i₁ t ≤ leftVal L i₂ t := by
  rw [rightVal_of_lt L i₁ (lt_of_lt_of_le hlt h2), leftVal_of_pos L i₂ (by omega) h2,
    ofVal_le_ofVal]
  exact (List.sortedLE_iff_getElem_le_getElem_of_le.mp (hL t)) (by omega)

/-- Monotonicity of `leftKey` in the cut index for a fixed list `t`. -/
public theorem leftKey_mono {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {i₁ i₂ : Fin m → ℕ} {t : Fin m} (h12 : i₁ t ≤ i₂ t) (h2 : i₂ t ≤ (L t).length) :
    leftKey L i₁ t ≤ leftKey L i₂ t := by
  rw [leftKey, leftKey, Prod.Lex.toLex_le_toLex]
  rcases lt_or_eq_of_le (leftVal_mono hL h12 h2) with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, le_rfl⟩

/-- Monotonicity of `rightKey` in the cut index for a fixed list `t`. -/
public theorem rightKey_mono {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {i₁ i₂ : Fin m → ℕ} {t : Fin m} (h12 : i₁ t ≤ i₂ t) :
    rightKey L i₁ t ≤ rightKey L i₂ t := by
  rw [rightKey, rightKey, Prod.Lex.toLex_le_toLex]
  rcases lt_or_eq_of_le (rightVal_mono hL h12) with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, le_rfl⟩

/-- If `i₁ t < i₂ t ≤ |L_t|` in a sorted sequence, then `rightKey L i₁ t ≤ leftKey L i₂ t`. -/
public theorem rightKey_le_leftKey_of_lt {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {i₁ i₂ : Fin m → ℕ} {t : Fin m} (hlt : i₁ t < i₂ t) (h2 : i₂ t ≤ (L t).length) :
    rightKey L i₁ t ≤ leftKey L i₂ t := by
  rw [rightKey, leftKey, Prod.Lex.toLex_le_toLex]
  rcases lt_or_eq_of_le (rightVal_le_leftVal_of_lt hL hlt h2) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

/-- Strict key inequality between distinct lists whenever their weak key inequality holds. -/
public theorem leftKey_lt_rightKey_of_ne {L : Fin m → List α} {idx : Fin m → ℕ} {s t : Fin m}
    (hne : s ≠ t) (hle : leftKey L idx s ≤ rightKey L idx t) :
    leftKey L idx s < rightKey L idx t := by
  refine lt_of_le_of_ne hle ?_
  intro heq
  have h2 : s = t := congrArg (fun k ↦ (ofLex k).2) heq
  exact hne h2

end SortedOrder

section Potential

variable [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- The imbalance potential `Φ(i) = max_t ℓ_t - min_t r_t` (Section 6, `main.tex:246`),
taking value `⊥` when `max_t ℓ_t = -∞` or `min_t r_t = +∞` and `↑(a - b)` on finite extrema. -/
@[expose] public def imbalancePotential (L : Fin m → List α) (idx : Fin m → ℕ) (hm : 0 < m) :
    WithBot α :=
  extSub (maxLeftVal L idx hm) (minRightVal L idx hm)

/-- `Φ(i) ≤ 0` holds if and only if `max_t ℓ_t ≤ min_t r_t` (`main.tex:246, 294`). -/
public theorem imbalancePotential_le_zero_iff (L : Fin m → List α) (idx : Fin m → ℕ) (hm : 0 < m) :
    imbalancePotential L idx hm ≤ ((0 : α) : WithBot α) ↔
      maxLeftVal L idx hm ≤ minRightVal L idx hm :=
  extSub_le_zero_iff (maxLeftVal_ne_posInf L idx hm) (minRightVal_ne_negInf L idx hm)

/-- `Φ(i) > 0` holds if and only if `min_t r_t < max_t ℓ_t`. -/
public theorem zero_lt_imbalancePotential_iff (L : Fin m → List α) (idx : Fin m → ℕ) (hm : 0 < m) :
    ((0 : α) : WithBot α) < imbalancePotential L idx hm ↔
      minRightVal L idx hm < maxLeftVal L idx hm :=
  zero_lt_extSub_iff (maxLeftVal_ne_posInf L idx hm) (minRightVal_ne_negInf L idx hm)

/-- `IsValidCoRank L K idx` holds iff `idx` is feasible and `Φ(idx) ≤ 0`. -/
public theorem isValidCoRank_iff_imbalancePotential_le_zero {L : Fin m → List α} {K : ℕ}
    {idx : Fin m → ℕ} (hm : 0 < m) :
    IsValidCoRank L K idx ↔
      IsFeasible L K idx ∧ imbalancePotential L idx hm ≤ ((0 : α) : WithBot α) := by
  rw [isValidCoRank_iff_max_le_min hm, imbalancePotential_le_zero_iff]

end Potential

section CanonicalCoRank

/-- Tagged element `(t, j)` from sequence `L_t` at position `j`. -/
public abbrev SeqItem (L : Fin m → List α) := Σ t : Fin m, Fin (L t).length

/-- Strictly injective total sort key `(L_t[j], t, j)` on `SeqItem L`. -/
@[expose] public def itemKey (L : Fin m → List α) (x : SeqItem L) : α ×ₗ (Fin m ×ₗ ℕ) :=
  toLex ((L x.1)[x.2], toLex (x.1, x.2.val))

/-- `itemKey L` is injective on all tagged sequence items. -/
public theorem itemKey_injective (L : Fin m → List α) : Function.Injective (itemKey L) := by
  intro ⟨t₁, j₁⟩ ⟨t₂, j₂⟩ h
  have h2 : toLex (t₁, j₁.val) = toLex (t₂, j₂.val) :=
    congrArg (fun z ↦ (ofLex z).2) h
  have ht : t₁ = t₂ := congrArg (fun z ↦ (ofLex z).1) h2
  have hj : j₁.val = j₂.val := congrArg (fun z ↦ (ofLex z).2) h2
  subst ht
  exact Sigma.ext rfl (heq_of_eq (Fin.ext hj))

variable [LinearOrder α]

private def itemLE (L : Fin m → List α) (x y : SeqItem L) : Prop :=
  itemKey L x ≤ itemKey L y

private local instance instDecidableRelItemLE (L : Fin m → List α) : DecidableRel (itemLE L) :=
  fun x y ↦ inferInstanceAs (Decidable (itemKey L x ≤ itemKey L y))

private local instance instIsTransItemLE (L : Fin m → List α) : IsTrans (SeqItem L) (itemLE L) :=
  ⟨fun _ _ _ ↦ le_trans⟩

private local instance instAntisymmItemLE (L : Fin m → List α) : Std.Antisymm (itemLE L) :=
  ⟨fun _ _ hxy hyx ↦ itemKey_injective L (le_antisymm hxy hyx)⟩

private local instance instTotalItemLE (L : Fin m → List α) : Std.Total (itemLE L) :=
  ⟨fun x y ↦ le_total (itemKey L x) (itemKey L y)⟩

/-- Sorted list of all tagged items across `L_0, ..., L_{m-1}` ordered by `(L_t[j], t, j)`. -/
private def sortedItems (L : Fin m → List α) : List (SeqItem L) :=
  Finset.univ.sort (itemLE L)

/-- The canonical global `K`-prefix of tagged items across `L_0, ..., L_{m-1}`. -/
private def canonicalPrefixSet (L : Fin m → List α) (K : ℕ) : Finset (SeqItem L) :=
  ((sortedItems L).take K).toFinset

/-- Explicit computable construction of the canonical tie-broken co-rank vector `i*`
for `m` sorted sequences `L` and target rank `K`. -/
public def canonicalCoRank (L : Fin m → List α) (K : ℕ) (t : Fin m) : ℕ :=
  ((Finset.univ : Finset (Fin (L t).length)).filter
    fun j ↦ (⟨t, j⟩ : SeqItem L) ∈ canonicalPrefixSet L K).card

private theorem sortedItems_length (L : Fin m → List α) :
    (sortedItems L).length = totalLen L := by
  change (Finset.univ.sort (itemLE L)).length = ∑ t : Fin m, (L t).length
  rw [Finset.length_sort, Finset.card_univ, Fintype.card_sigma]
  simp

private theorem sortedItems_nodup (L : Fin m → List α) : (sortedItems L).Nodup :=
  Finset.sort_nodup Finset.univ (itemLE L)

private theorem sortedItems_pairwise (L : Fin m → List α) :
    (sortedItems L).Pairwise (itemLE L) :=
  Finset.pairwise_sort Finset.univ (itemLE L)

private theorem mem_sortedItems (L : Fin m → List α) (x : SeqItem L) :
    x ∈ sortedItems L :=
  (Finset.mem_sort (itemLE L)).mpr (Finset.mem_univ x)

private theorem canonicalPrefixSet_card (L : Fin m → List α) {K : ℕ} (hK : K ≤ totalLen L) :
    (canonicalPrefixSet L K).card = K := by
  unfold canonicalPrefixSet
  rw [List.toFinset_card_of_nodup ((sortedItems_nodup L).take)]
  rw [List.length_take, sortedItems_length, min_eq_left hK]

private theorem canonicalPrefixSet_lt {L : Fin m → List α} {K : ℕ} {x y : SeqItem L}
    (hx : x ∈ canonicalPrefixSet L K) (hy : y ∉ canonicalPrefixSet L K) :
    itemKey L x < itemKey L y := by
  unfold canonicalPrefixSet at hx hy
  rw [List.mem_toFinset] at hx hy
  have hy_all : y ∈ sortedItems L := mem_sortedItems L y
  obtain ⟨ix, hix_lt, hix_eq⟩ := List.mem_iff_getElem.mp hx
  have hix_len : ix < (sortedItems L).length := by
    rw [List.length_take] at hix_lt
    exact lt_of_lt_of_le hix_lt (Nat.min_le_right _ _)
  have hix_k : ix < K := by
    rw [List.length_take] at hix_lt
    exact lt_of_lt_of_le hix_lt (Nat.min_le_left _ _)
  have hix_eq' : (sortedItems L)[ix]'hix_len = x := by
    simpa [List.getElem_take] using hix_eq
  obtain ⟨iy, hiy_len, hiy_eq⟩ := List.mem_iff_getElem.mp hy_all
  have hiy_ge : K ≤ iy := by
    by_contra hlt
    push Not at hlt
    apply hy
    rw [List.mem_iff_getElem]
    refine ⟨iy, ?_, ?_⟩
    · rw [List.length_take]
      exact lt_min hlt hiy_len
    · simpa [List.getElem_take] using hiy_eq
  have hle : itemLE L x y := by
    have hp := List.pairwise_iff_getElem.mp (sortedItems_pairwise L)
    rw [← hix_eq', ← hiy_eq]
    exact hp ix iy hix_len hiy_len (lt_of_lt_of_le hix_k hiy_ge)
  have hne : x ≠ y := by
    intro h
    subst h
    exact hy hx
  exact lt_of_le_of_ne hle (fun h ↦ hne (itemKey_injective L h))

private theorem canonicalPrefixSet_downward {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} {t : Fin m} {j₁ j₂ : Fin (L t).length} (h12 : j₁ ≤ j₂)
    (h2 : (⟨t, j₂⟩ : SeqItem L) ∈ canonicalPrefixSet L K) :
    (⟨t, j₁⟩ : SeqItem L) ∈ canonicalPrefixSet L K := by
  by_contra h1
  have hlt := canonicalPrefixSet_lt h2 h1
  have hle_val : (L t)[j₁] ≤ (L t)[j₂] :=
    (List.sortedLE_iff_getElem_le_getElem_of_le.mp (hL t)) h12
  have hle_key : itemKey L ⟨t, j₁⟩ ≤ itemKey L ⟨t, j₂⟩ := by
    rw [itemKey, itemKey, Prod.Lex.toLex_le_toLex]
    rcases lt_or_eq_of_le hle_val with hv | hv
    · exact Or.inl hv
    · refine Or.inr ⟨hv, ?_⟩
      rw [Prod.Lex.toLex_le_toLex]
      exact Or.inr ⟨rfl, h12⟩
  exact not_lt_of_ge hle_key hlt

private theorem card_filter_le_fin {n : ℕ} (j : Fin n) :
    (Finset.univ.filter fun k : Fin n ↦ k.val ≤ j.val).card = j.val + 1 := by
  have hbi :
      (Finset.univ.filter fun k : Fin n ↦ k.val ≤ j.val) =
        (Finset.range (j.val + 1)).attach.image
          (fun x ↦ ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range, true_and]
    constructor
    · intro hk
      exact ⟨k.val, by omega, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      dsimp
      omega
  rw [hbi, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Subtype.ext (congrArg Fin.val hab)

private theorem card_filter_lt_fin {n : ℕ} (j : Fin n) :
    (Finset.univ.filter fun k : Fin n ↦ k.val < j.val).card = j.val := by
  have hbi :
      (Finset.univ.filter fun k : Fin n ↦ k.val < j.val) =
        (Finset.range j.val).attach.image
          (fun x ↦ ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range, true_and]
    constructor
    · intro hk
      exact ⟨k.val, hk, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ha
  rw [hbi, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Subtype.ext (congrArg Fin.val hab)

private theorem mem_canonicalPrefixSet_iff {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} {t : Fin m} (j : Fin (L t).length) :
    (⟨t, j⟩ : SeqItem L) ∈ canonicalPrefixSet L K ↔ j.val < canonicalCoRank L K t := by
  let S : Finset (Fin (L t).length) :=
    Finset.univ.filter fun k ↦ (⟨t, k⟩ : SeqItem L) ∈ canonicalPrefixSet L K
  have hS_down : ∀ a b : Fin (L t).length, a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact canonicalPrefixSet_downward hL hab hb
  have hcard_eq : canonicalCoRank L K t = S.card := rfl
  rw [hcard_eq]
  constructor
  · intro hj
    have hjS : j ∈ S := by simp [S, hj]
    have hsub : (Finset.univ.filter fun k : Fin (L t).length ↦ k.val ≤ j.val) ⊆ S := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact hS_down k j hk hjS
    have hcard_le := Finset.card_le_card hsub
    rw [card_filter_le_fin j] at hcard_le
    omega
  · intro hlt
    by_contra hj
    have hjS : j ∉ S := by simp [S, hj]
    have hsub : S ⊆ Finset.univ.filter fun k : Fin (L t).length ↦ k.val < j.val := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hge
      push Not at hge
      exact hjS (hS_down j k hge hk)
    have hcard_le := Finset.card_le_card hsub
    rw [card_filter_lt_fin j] at hcard_le
    omega

/-- Existence: `canonicalCoRank L K` is a canonical tie-broken co-rank vector whenever all
sequences are sorted and `K ≤ totalLen L`. -/
public theorem canonicalCoRank_isCanonical {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} (hK : K ≤ totalLen L) :
    IsCanonicalCoRank L K (canonicalCoRank L K) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t
    calc
      canonicalCoRank L K t
        ≤ (Finset.univ : Finset (Fin (L t).length)).card := Finset.card_filter_le _ _
      _ = (L t).length := by simp
  · calc
      ∑ t : Fin m, canonicalCoRank L K t
        = ∑ t : Fin m,
            ((Finset.univ : Finset (Fin (L t).length)).filter
              fun j ↦ (⟨t, j⟩ : SeqItem L) ∈ canonicalPrefixSet L K).card := rfl
      _ = (Finset.univ.sigma (fun t : Fin m ↦
            (Finset.univ : Finset (Fin (L t).length)).filter
              fun j ↦ (⟨t, j⟩ : SeqItem L) ∈ canonicalPrefixSet L K)).card := by
            rw [Finset.card_sigma]
      _ = (canonicalPrefixSet L K).card := by
            congr 1
            ext ⟨t, j⟩
            simp
      _ = K := canonicalPrefixSet_card L hK
  · intro s t
    by_cases hs : canonicalCoRank L K s = 0
    · rw [leftKey, rightKey, leftVal_zero L _ hs, Prod.Lex.toLex_le_toLex]
      rcases lt_or_eq_of_le (negInf_le (rightVal L (canonicalCoRank L K) t)) with hlt | heq
      · exact Or.inl hlt
      · exact (rightVal_ne_negInf L (canonicalCoRank L K) t heq.symm).elim
    · by_cases ht : canonicalCoRank L K t < (L t).length
      · have hs_pos : 0 < canonicalCoRank L K s := Nat.pos_of_ne_zero hs
        have hs_le : canonicalCoRank L K s ≤ (L s).length := by
          calc
            canonicalCoRank L K s
              ≤ (Finset.univ : Finset (Fin (L s).length)).card := Finset.card_filter_le _ _
            _ = (L s).length := by simp
        let js : Fin (L s).length := ⟨canonicalCoRank L K s - 1, by omega⟩
        let jt : Fin (L t).length := ⟨canonicalCoRank L K t, ht⟩
        have hjs : (⟨s, js⟩ : SeqItem L) ∈ canonicalPrefixSet L K :=
          (mem_canonicalPrefixSet_iff hL js).mpr (by simp [js]; omega)
        have hjt : (⟨t, jt⟩ : SeqItem L) ∉ canonicalPrefixSet L K := by
          rw [mem_canonicalPrefixSet_iff hL jt]
          simp [jt]
        have hlt := canonicalPrefixSet_lt hjs hjt
        rw [leftKey, rightKey, leftVal_of_pos L _ hs_pos hs_le, rightVal_of_lt L _ ht,
          Prod.Lex.toLex_le_toLex]
        rw [itemKey, itemKey, Prod.Lex.toLex_lt_toLex] at hlt
        rcases hlt with hv | ⟨hv, hrest⟩
        · exact Or.inl (ofVal_lt_ofVal.mpr hv)
        · refine Or.inr ⟨congrArg ofVal hv, ?_⟩
          rw [Prod.Lex.toLex_lt_toLex] at hrest
          rcases hrest with hst | ⟨hst, _⟩
          · exact le_of_lt hst
          · exact le_of_eq hst
      · rw [leftKey, rightKey, rightVal_of_ge L _ (not_lt.mp ht), Prod.Lex.toLex_le_toLex]
        exact Or.inl (lt_of_le_of_ne (le_posInf _) (leftVal_ne_posInf L _ s))

/-- Core strict separation lemma: if `idx*` is a canonical tie-broken co-rank vector and
`idx ≠ idx*` is any other feasible cut vector, then the max-left donor `p` satisfies
`idx* p < idx p`, the min-right receiver `q` satisfies `idx q < idx* q`, `p ≠ q`, and
`rightKey q < leftKey p`. -/
public theorem canonical_separation {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} {idx idxStar : Fin m → ℕ} (hm : 0 < m)
    (hfeas : IsFeasible L K idx) (hstar : IsCanonicalCoRank L K idxStar) (hne : idx ≠ idxStar)
    {p q : Fin m}
    (hp : leftKey L idx p = maxLeftKey L idx hm)
    (hq : rightKey L idx q = minRightKey L idx hm) :
    idxStar p < idx p ∧ idx q < idxStar q ∧ p ≠ q ∧ rightKey L idx q < leftKey L idx p := by
  have hsum : ∑ t : Fin m, idx t = ∑ t : Fin m, idxStar t := hfeas.2.trans hstar.1.2.symm
  have hex_gt : ∃ s : Fin m, idxStar s < idx s := by
    by_contra hall
    push Not at hall
    have heq : ∀ t, idx t = idxStar t := by
      have hle_eq := (Finset.sum_eq_sum_iff_of_le (fun t _ ↦ hall t)).mp hsum
      exact fun t ↦ hle_eq t (Finset.mem_univ t)
    exact hne (funext heq)
  have hex_lt : ∃ r : Fin m, idx r < idxStar r := by
    by_contra hall
    push Not at hall
    have heq : ∀ t, idxStar t = idx t := by
      have hle_eq := (Finset.sum_eq_sum_iff_of_le (fun t _ ↦ hall t)).mp hsum.symm
      exact fun t ↦ hle_eq t (Finset.mem_univ t)
    exact hne (funext fun t ↦ (heq t).symm)
  obtain ⟨s, hs⟩ := hex_gt
  obtain ⟨r, hr⟩ := hex_lt
  have hp_gt : idxStar p < idx p := by
    by_contra hple
    push Not at hple
    have hlt_s : leftKey L idx p < leftKey L idx s := by
      by_cases hp0 : idx p = 0
      · have hs_pos : 0 < idx s := by omega
        rw [leftKey, leftKey, leftVal_zero L idx hp0, leftVal_of_pos L idx hs_pos (hfeas.1 s),
          Prod.Lex.toLex_lt_toLex]
        exact Or.inl (negInf_lt_ofVal _)
      · have hps : p ≠ s := by
          intro h
          subst h
          omega
        calc
          leftKey L idx p
            ≤ leftKey L idxStar p := leftKey_mono hL hple (hstar.1.1 p)
          _ < rightKey L idxStar s := leftKey_lt_rightKey_of_ne hps (hstar.2 p s)
          _ ≤ leftKey L idx s := rightKey_le_leftKey_of_lt hL hs (hfeas.1 s)
    have hge_s : leftKey L idx s ≤ leftKey L idx p := by
      rw [hp]
      exact leftKey_le_maxLeftKey L idx hm s
    exact not_lt_of_ge hge_s hlt_s
  have hq_lt : idx q < idxStar q := by
    by_contra hqge
    push Not at hqge
    have hlt_r : rightKey L idx r < rightKey L idx q := by
      by_cases hq_end : (L q).length ≤ idx q
      · have hr_lt : idx r < (L r).length := lt_of_lt_of_le hr (hstar.1.1 r)
        rw [rightKey, rightKey, rightVal_of_lt L idx hr_lt, rightVal_of_ge L idx hq_end,
          Prod.Lex.toLex_lt_toLex]
        exact Or.inl (ofVal_lt_posInf _)
      · have hrq : r ≠ q := by
          intro h
          subst h
          omega
        calc
          rightKey L idx r
            ≤ leftKey L idxStar r := rightKey_le_leftKey_of_lt hL hr (hstar.1.1 r)
          _ < rightKey L idxStar q := leftKey_lt_rightKey_of_ne hrq (hstar.2 r q)
          _ ≤ rightKey L idx q := rightKey_mono hL hqge
    have hle_r : rightKey L idx q ≤ rightKey L idx r := by
      rw [hq]
      exact minRightKey_le_rightKey L idx hm r
    exact not_lt_of_ge hle_r hlt_r
  have hpq : p ≠ q := by
    intro h
    subst h
    omega
  have hkey_lt : rightKey L idx q < leftKey L idx p := by
    calc
      rightKey L idx q
        ≤ leftKey L idxStar q := rightKey_le_leftKey_of_lt hL hq_lt (hstar.1.1 q)
      _ < rightKey L idxStar p := leftKey_lt_rightKey_of_ne hpq.symm (hstar.2 q p)
      _ ≤ leftKey L idx p := rightKey_le_leftKey_of_lt hL hp_gt (hfeas.1 p)
  exact ⟨hp_gt, hq_lt, hpq, hkey_lt⟩

/-- Uniqueness of the canonical tie-broken co-rank vector. -/
public theorem IsCanonicalCoRank.unique {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} {i₁ i₂ : Fin m → ℕ}
    (h₁ : IsCanonicalCoRank L K i₁) (h₂ : IsCanonicalCoRank L K i₂) : i₁ = i₂ := by
  by_cases hm : m = 0
  · subst hm
    exact funext fun t ↦ Fin.elim0 t
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    by_contra hne
    obtain ⟨p, hp⟩ := exists_maxLeftKey L i₁ hm_pos
    obtain ⟨q, hq⟩ := exists_minRightKey L i₁ hm_pos
    have hsep := canonical_separation hL hm_pos h₁.1 h₂ hne hp hq
    exact not_lt_of_ge (h₁.2 p q) hsep.2.2.2

/-- Every canonical co-rank vector equals `canonicalCoRank L K`. -/
public theorem IsCanonicalCoRank.eq_canonicalCoRank {L : Fin m → List α}
    (hL : ∀ t, (L t).SortedLE) {K : ℕ} {idx : Fin m → ℕ}
    (h : IsCanonicalCoRank L K idx) : idx = canonicalCoRank L K := by
  have hK : K ≤ totalLen L := by
    rw [← h.1.2]
    exact Finset.sum_le_sum fun t _ ↦ h.1.1 t
  exact h.unique hL (canonicalCoRank_isCanonical hL hK)

end CanonicalCoRank

section MergePartition

private theorem mem_finset_sum_multiset {ι : Type*} (s : Finset ι)
    (f : ι → Multiset α) (x : α) : x ∈ ∑ t ∈ s, f t ↔ ∃ t ∈ s, x ∈ f t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.mem_add, ih]
    simp

private theorem card_finset_sum_multiset {ι : Type*} (s : Finset ι)
    (f : ι → Multiset α) : (∑ t ∈ s, f t).card = ∑ t ∈ s, (f t).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.card_add, ih, Finset.sum_insert ha]

/-- Multiset of all elements across the `K`-prefixes `(L_t).take (idx t)`. -/
@[expose] public def prefixMultiset (L : Fin m → List α) (idx : Fin m → ℕ) : Multiset α :=
  ∑ t : Fin m, ((L t).take (idx t) : Multiset α)

/-- Multiset of all elements across the suffixes `(L_t).drop (idx t)`. -/
@[expose] public def suffixMultiset (L : Fin m → List α) (idx : Fin m → ℕ) : Multiset α :=
  ∑ t : Fin m, ((L t).drop (idx t) : Multiset α)

/-- Multiset of all elements across all `m` sequences. -/
@[expose] public def totalMultiset (L : Fin m → List α) : Multiset α :=
  ∑ t : Fin m, (L t : Multiset α)

/-- Sum expansion of `prefixMultiset`. -/
public theorem prefixMultiset_eq_sum (L : Fin m → List α) (idx : Fin m → ℕ) :
    prefixMultiset L idx = ∑ t : Fin m, ((L t).take (idx t) : Multiset α) :=
  rfl

/-- Membership characterization for `prefixMultiset`. -/
public theorem mem_prefixMultiset_iff {L : Fin m → List α} {idx : Fin m → ℕ} {x : α} :
    x ∈ prefixMultiset L idx ↔ ∃ t : Fin m, x ∈ (L t).take (idx t) := by
  simp [prefixMultiset]

/-- Membership characterization for `suffixMultiset`. -/
public theorem mem_suffixMultiset_iff {L : Fin m → List α} {idx : Fin m → ℕ} {x : α} :
    x ∈ suffixMultiset L idx ↔ ∃ t : Fin m, x ∈ (L t).drop (idx t) := by
  simp [suffixMultiset]

/-- The combined prefixes and suffixes partition the total multiset of all sequences. -/
public theorem prefixMultiset_add_suffixMultiset (L : Fin m → List α) (idx : Fin m → ℕ) :
    prefixMultiset L idx + suffixMultiset L idx = totalMultiset L := by
  simp only [prefixMultiset, suffixMultiset, totalMultiset, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Multiset.coe_add, List.take_append_drop]

/-- The cardinality of `prefixMultiset L idx` equals `K` for any feasible `idx`. -/
public theorem card_prefixMultiset {L : Fin m → List α} {K : ℕ} {idx : Fin m → ℕ}
    (hfeas : IsFeasible L K idx) : (prefixMultiset L idx).card = K := by
  rw [prefixMultiset, card_finset_sum_multiset]
  calc
    ∑ t : Fin m, ((L t).take (idx t) : Multiset α).card
      = ∑ t : Fin m, min (idx t) (L t).length := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Multiset.coe_card, List.length_take]
    _ = ∑ t : Fin m, idx t :=
          Finset.sum_congr rfl fun t _ ↦ min_eq_left (hfeas.1 t)
    _ = K := hfeas.2

variable [LinearOrder α]

/-- Every element in `(L t).take (idx t)` is bounded above by `leftVal L idx t` in `ExtVal α`. -/
public theorem ofVal_le_leftVal_of_mem_take {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {idx : Fin m → ℕ} {t : Fin m} (hle : idx t ≤ (L t).length) {a : α}
    (ha : a ∈ (L t).take (idx t)) : ofVal a ≤ leftVal L idx t := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
  rw [List.length_take, min_eq_left hle] at hk
  have hpos : 0 < idx t := by omega
  rw [leftVal_of_pos L idx hpos hle, List.getElem_take, ofVal_le_ofVal]
  exact (List.sortedLE_iff_getElem_le_getElem_of_le.mp (hL t)) (by omega)

/-- Every element in `(L t).drop (idx t)` is bounded below by `rightVal L idx t` in `ExtVal α`. -/
public theorem rightVal_le_ofVal_of_mem_drop {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {idx : Fin m → ℕ} {t : Fin m} {a : α}
    (ha : a ∈ (L t).drop (idx t)) : rightVal L idx t ≤ ofVal a := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
  rw [List.length_drop] at hk
  have hlt : idx t < (L t).length := by omega
  rw [rightVal_of_lt L idx hlt, List.getElem_drop, ofVal_le_ofVal]
  exact (List.sortedLE_iff_getElem_le_getElem_of_le.mp (hL t)) (by omega)

/-- Merge-partitioning property (`main.tex:77, 344-348`): for any valid co-rank vector `idx`,
every element in any prefix `(L s).take (idx s)` is `≤` every element in any suffix
`(L t).drop (idx t)`. -/
public theorem IsValidCoRank.prefix_le_suffix {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} {idx : Fin m → ℕ} (h : IsValidCoRank L K idx)
    {a b : α} (ha : a ∈ prefixMultiset L idx) (hb : b ∈ suffixMultiset L idx) : a ≤ b := by
  rw [prefixMultiset, mem_finset_sum_multiset] at ha
  rw [suffixMultiset, mem_finset_sum_multiset] at hb
  obtain ⟨s, -, has⟩ := ha
  obtain ⟨t, -, hbt⟩ := hb
  have h1 : ofVal a ≤ leftVal L idx s :=
    ofVal_le_leftVal_of_mem_take hL (h.1.1 s) (Multiset.mem_coe.mp has)
  have h2 : leftVal L idx s ≤ rightVal L idx t := h.2 s t
  have h3 : rightVal L idx t ≤ ofVal b :=
    rightVal_le_ofVal_of_mem_drop hL (Multiset.mem_coe.mp hbt)
  exact ofVal_le_ofVal.mp (h1.trans (h2.trans h3))

/-- Every valid co-rank vector achieves the global minimum `maxLeftVal` among all feasible cut
vectors of total rank `K`. -/
public theorem IsValidCoRank.maxLeftVal_le {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} {idx j : Fin m → ℕ} (hm : 0 < m)
    (hvalid : IsValidCoRank L K idx) (hj : IsFeasible L K j) :
    maxLeftVal L idx hm ≤ maxLeftVal L j hm := by
  by_contra hlt
  push Not at hlt
  obtain ⟨p, hp⟩ := exists_maxLeftVal L idx hm
  rw [← hp] at hlt
  rcases eq_negInf_or_exists_ofVal (leftVal_ne_posInf L idx p) with hneg | ⟨a, ha⟩
  · rw [hneg] at hlt
    exact not_lt_of_ge (negInf_le _) hlt
  · rw [ha] at hlt
    have hj_lt : ∀ x ∈ prefixMultiset L j, x < a := by
      intro x hx
      rw [prefixMultiset, mem_finset_sum_multiset] at hx
      obtain ⟨t, -, hxt⟩ := hx
      have h1 : ofVal x ≤ leftVal L j t :=
        ofVal_le_leftVal_of_mem_take hL (hj.1 t) (Multiset.mem_coe.mp hxt)
      have h2 : leftVal L j t ≤ maxLeftVal L j hm := leftVal_le_maxLeftVal L j hm t
      exact ofVal_lt_ofVal.mp (lt_of_le_of_lt (h1.trans h2) hlt)
    have hidx_ge : ∀ x ∈ suffixMultiset L idx, a ≤ x := by
      intro x hx
      rw [suffixMultiset, mem_finset_sum_multiset] at hx
      obtain ⟨t, -, hxt⟩ := hx
      have h1 : ofVal a ≤ rightVal L idx t := by
        rw [← ha]
        exact hvalid.2 p t
      have h2 : rightVal L idx t ≤ ofVal x :=
        rightVal_le_ofVal_of_mem_drop hL (Multiset.mem_coe.mp hxt)
      exact ofVal_le_ofVal.mp (h1.trans h2)
    have ha_mem : a ∈ prefixMultiset L idx := by
      have hp_pos : 0 < idx p := by
        by_contra h0
        have : idx p = 0 := by omega
        rw [leftVal_zero L idx this] at ha
        exact ofVal_ne_negInf a ha.symm
      rw [leftVal_of_pos L idx hp_pos (hvalid.1.1 p), ofVal_eq_ofVal] at ha
      rw [prefixMultiset, mem_finset_sum_multiset]
      refine ⟨p, Finset.mem_univ p, Multiset.mem_coe.mpr ?_⟩
      rw [List.mem_iff_getElem]
      refine ⟨idx p - 1, ?_, ?_⟩
      · rw [List.length_take, min_eq_left (hvalid.1.1 p)]
        omega
      · simp [ha]
    have hcount_j : K ≤ ((totalMultiset L).filter (· < a)).card := by
      rw [← prefixMultiset_add_suffixMultiset L j, Multiset.filter_add, Multiset.card_add]
      have hfilt : (prefixMultiset L j).filter (· < a) = prefixMultiset L j :=
        Multiset.filter_eq_self.mpr hj_lt
      rw [hfilt, card_prefixMultiset hj]
      exact Nat.le_add_right K _
    have hcount_idx : ((totalMultiset L).filter (· < a)).card < K := by
      rw [← prefixMultiset_add_suffixMultiset L idx, Multiset.filter_add, Multiset.card_add]
      have hsuf : (suffixMultiset L idx).filter (· < a) = 0 :=
        Multiset.filter_eq_nil.mpr fun x hx ↦ not_lt_of_ge (hidx_ge x hx)
      rw [hsuf, Multiset.card_zero, add_zero, ← card_prefixMultiset hvalid.1]
      apply Multiset.card_lt_card
      rw [Multiset.lt_iff_cons_le]
      refine ⟨a, ?_⟩
      rw [Multiset.le_iff_count]
      intro x
      by_cases hxa : x = a
      · subst hxa
        have hpos : 0 < (prefixMultiset L idx).count x := Multiset.count_pos.mpr ha_mem
        simp only [Multiset.count_cons_self, Multiset.count_filter, lt_self_iff_false,
          ↓reduceIte]
        omega
      · simp only [Multiset.count_cons_of_ne hxa, Multiset.count_filter]
        split_ifs <;> omega
    omega

/-- Every valid co-rank vector achieves the global maximum `minRightVal` among all feasible cut
vectors of total rank `K`. -/
public theorem IsValidCoRank.le_minRightVal {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} {idx j : Fin m → ℕ} (hm : 0 < m)
    (hvalid : IsValidCoRank L K idx) (hj : IsFeasible L K j) :
    minRightVal L j hm ≤ minRightVal L idx hm := by
  by_contra hlt
  push Not at hlt
  obtain ⟨q, hq⟩ := exists_minRightVal L idx hm
  rw [← hq] at hlt
  rcases eq_posInf_or_exists_ofVal (rightVal_ne_negInf L idx q) with hpos | ⟨b, hb⟩
  · rw [hpos] at hlt
    exact not_lt_of_ge (le_posInf _) hlt
  · rw [hb] at hlt
    have hj_gt : ∀ x ∈ suffixMultiset L j, b < x := by
      intro x hx
      rw [suffixMultiset, mem_finset_sum_multiset] at hx
      obtain ⟨t, -, hxt⟩ := hx
      have h1 : minRightVal L j hm ≤ rightVal L j t := minRightVal_le_rightVal L j hm t
      have h2 : rightVal L j t ≤ ofVal x :=
        rightVal_le_ofVal_of_mem_drop hL (Multiset.mem_coe.mp hxt)
      exact ofVal_lt_ofVal.mp (lt_of_lt_of_le hlt (h1.trans h2))
    have hidx_le : ∀ x ∈ prefixMultiset L idx, x ≤ b := by
      intro x hx
      rw [prefixMultiset, mem_finset_sum_multiset] at hx
      obtain ⟨t, -, hxt⟩ := hx
      have h1 : ofVal x ≤ leftVal L idx t :=
        ofVal_le_leftVal_of_mem_take hL (hvalid.1.1 t) (Multiset.mem_coe.mp hxt)
      have h2 : leftVal L idx t ≤ ofVal b := by
        rw [← hb]
        exact hvalid.2 t q
      exact ofVal_le_ofVal.mp (h1.trans h2)
    have hb_mem : b ∈ suffixMultiset L idx := by
      have hq_lt : idx q < (L q).length := by
        by_contra hge
        rw [rightVal_of_ge L idx (not_lt.mp hge)] at hb
        exact ofVal_ne_posInf b hb.symm
      rw [rightVal_of_lt L idx hq_lt, ofVal_eq_ofVal] at hb
      rw [suffixMultiset, mem_finset_sum_multiset]
      refine ⟨q, Finset.mem_univ q, Multiset.mem_coe.mpr ?_⟩
      rw [List.mem_iff_getElem]
      refine ⟨0, ?_, ?_⟩
      · rw [List.length_drop]
        omega
      · simp [hb]
    have hcard_suf_eq : (suffixMultiset L j).card = (suffixMultiset L idx).card := by
      have h1 := congrArg Multiset.card (prefixMultiset_add_suffixMultiset L j)
      have h2 := congrArg Multiset.card (prefixMultiset_add_suffixMultiset L idx)
      rw [Multiset.card_add, card_prefixMultiset hj] at h1
      rw [Multiset.card_add, card_prefixMultiset hvalid.1] at h2
      omega
    have hcount_j : (suffixMultiset L idx).card ≤ ((totalMultiset L).filter (b < ·)).card := by
      rw [← hcard_suf_eq, ← prefixMultiset_add_suffixMultiset L j, Multiset.filter_add,
        Multiset.card_add]
      have hfilt : (suffixMultiset L j).filter (b < ·) = suffixMultiset L j :=
        Multiset.filter_eq_self.mpr hj_gt
      rw [hfilt]
      exact Nat.le_add_left _ _
    have hcount_idx : ((totalMultiset L).filter (b < ·)).card < (suffixMultiset L idx).card := by
      rw [← prefixMultiset_add_suffixMultiset L idx, Multiset.filter_add, Multiset.card_add]
      have hpre : (prefixMultiset L idx).filter (b < ·) = 0 :=
        Multiset.filter_eq_nil.mpr fun x hx ↦ not_lt_of_ge (hidx_le x hx)
      rw [hpre, Multiset.card_zero, zero_add]
      apply Multiset.card_lt_card
      rw [Multiset.lt_iff_cons_le]
      refine ⟨b, ?_⟩
      rw [Multiset.le_iff_count]
      intro x
      by_cases hxb : x = b
      · subst hxb
        have hpos : 0 < (suffixMultiset L idx).count x := Multiset.count_pos.mpr hb_mem
        simp only [Multiset.count_cons_self, Multiset.count_filter, lt_self_iff_false,
          ↓reduceIte]
        omega
      · simp only [Multiset.count_cons_of_ne hxb, Multiset.count_filter]
        split_ifs <;> omega
    omega

/-- Every valid co-rank vector achieves the global minimum of the imbalance potential `Φ`
over all feasible cut vectors of rank `K`. -/
public theorem IsValidCoRank.imbalancePotential_le
    {β : Type*} [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {L : Fin m → List β} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} {idx j : Fin m → ℕ} (hm : 0 < m)
    (hvalid : IsValidCoRank L K idx) (hj : IsFeasible L K j) :
    imbalancePotential L idx hm ≤ imbalancePotential L j hm :=
  extSub_le_extSub (maxLeftVal_ne_posInf L j hm) (minRightVal_ne_negInf L idx hm)
    (minRightVal_ne_negInf L j hm) (hvalid.maxLeftVal_le hL hm hj)
    (hvalid.le_minRightVal hL hm hj)

end MergePartition

end CoRankDefs

end Papers.arxiv_2510_22882
