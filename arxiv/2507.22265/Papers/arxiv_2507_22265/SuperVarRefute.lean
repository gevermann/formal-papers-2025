module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Xin Lyu, Weiqiang
   Yuan, "Cell-Probe Lower Bounds via Semi-Random CSP Refutation: Simplified and the
   Odd-Locality Case", arXiv:2507.22265, https://arxiv.org/abs/2507.22265. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22265.Defs
public import Papers.arxiv_2507_22265.KikuchiEven
public import Papers.arxiv_2507_22265.KikuchiOdd
public import Papers.arxiv_2507_22265.XORReduction

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Certification Theorem and Cell-Probe Data Structure Lower Bounds

Formalizes:
- **Super-variable `z_{j, β}` XOR reduction** for adaptive decision-tree circuits
  `C : Σ^n → {0,1}^m` (`|Σ| = 2^w`) over `N = 8 * n * 2^w` Boolean super-variables (eliminating
  any extraneous factor of `t` from the variable count in Theorems 1 and 2).
- **Theorem 1 (`thm: main odd arity`, `main.tex:94-104`)**: high-probability deterministic
  certification that `min_{x ∈ Σ^n} Δ(C(x), b) ≥ 1/2 - ε` under `k`-wise `η`-biased (and
  `η`-almost `k`-wise independent) distributions for all `t ≥ 2` (even and odd), together with
  sharp boundary counterexamples showing `t ≥ 2` and an upper bound on `k`
  are mathematically necessary.
- **Theorem 2 (`thm: data structure lb`, `main.tex:149-154`)**: static adaptive cell-probe space
  lower bound `S ≥ m ^ (2 / t) * k ^ (1 - 2 / t) / (2 ^ (O(w)) * log m)` for all `t ≥ 2`.
- **Limited-independence data structure lower bound (`main.tex:655`)**: static cell-probe lower
  bound under `ℓ`-wise independent distributions (`ℓ = 2 * p`) for even `t = 2 * q`, derived from
  Theorem 8 (`thm_refute_even_smaller_independence`).
-/

public section

namespace Papers.arxiv_2507_22265

open Finset Cslib Cslib.BitString Cslib.Probability.PMF
open scoped BigOperators

/-! ### Super-Variable `z_{j, β}` Read-Once XOR Reduction -/

/-- Canonical flattening equivalence `Fin n × Finset (Fin w) ≃ Fin (n * 2 ^ w)` indexing
super-variables `z_{j, β} = ∏_{r ∈ β} x_{j, r}`. -/
noncomputable def superVarEquiv (n w : ℕ) : Fin n × Finset (Fin w) ≃ Fin (n * 2 ^ w) :=
  Fintype.equivFinOfCardEq <| by
    simp [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]

/-- Lift a word-array input `x : Fin n → Fin w → Bool` to its `n * 2 ^ w` Boolean super-variables
`z (j, β) = parityOn β (x j)`. -/
noncomputable def liftSuperVar {n w : ℕ} (x : Fin n → Fin w → Bool) :
    Fin (n * 2 ^ w) → Bool :=
  fun idx ↦
    let p := (superVarEquiv n w).symm idx
    parityOn p.2 (x p.1)

/-- Restrict a `WordDecisionTree` by fixing cell `j` to symbol `a`, pruning all queries to `j`. -/
def restrictWordDT {n : ℕ} {α β : Type*} (j : Fin n) (a : α) :
    WordDecisionTree n α β → WordDecisionTree n α β
  | .leaf v => .leaf v
  | .node i br =>
    if i = j then restrictWordDT j a (br a)
    else .node i (fun σ ↦ restrictWordDT j a (br σ))

/-- Restricting a `WordDecisionTree` agrees with evaluating on `Function.update x j a`. -/
theorem eval_restrictWordDT {n : ℕ} {α β : Type*} (j : Fin n) (a : α)
    (T : WordDecisionTree n α β) (x : Fin n → α) :
    (restrictWordDT j a T).eval x = T.eval (Function.update x j a) := by
  induction T with
  | leaf v => simp [restrictWordDT]
  | node i br ih =>
    by_cases hij : i = j
    · subst hij
      simp [restrictWordDT, ih]
    · simp [restrictWordDT, hij, ih]

/-- Restricting a `WordDecisionTree` preserves depth bounds. -/
theorem hasDepthLe_restrictWordDT {n : ℕ} {α β : Type*} (j : Fin n) (a : α) :
    ∀ {d : ℕ} {T : WordDecisionTree n α β}, T.HasDepthLe d → (restrictWordDT j a T).HasDepthLe d
  | d, .leaf v, _ => WordDecisionTree.hasDepthLe_leaf d v
  | 0, .node i br, h => False.elim (WordDecisionTree.hasDepthLe_node_zero i br h)
  | d + 1, .node i br, h => by
    by_cases hij : i = j
    · subst hij
      simp only [restrictWordDT, ↓reduceIte]
      have ha := (WordDecisionTree.hasDepthLe_node_succ d i br).mp h a
      exact (hasDepthLe_restrictWordDT i a ha).mono (Nat.le_succ d)
    · simp only [restrictWordDT, hij, ↓reduceIte, WordDecisionTree.hasDepthLe_node_succ]
      intro σ
      exact hasDepthLe_restrictWordDT j a ((WordDecisionTree.hasDepthLe_node_succ d i br).mp h σ)

/-- Predicate asserting that cell `j` is never queried anywhere in `T`. -/
def NotQueries {n : ℕ} {α β : Type*} (j : Fin n) : WordDecisionTree n α β → Prop
  | .leaf _ => True
  | .node i br => i ≠ j ∧ ∀ σ, NotQueries j (br σ)

/-- `restrictWordDT j a T` never queries cell `j`. -/
theorem notQueries_restrictWordDT {n : ℕ} {α β : Type*} (j : Fin n) (a : α)
    (T : WordDecisionTree n α β) : NotQueries j (restrictWordDT j a T) := by
  induction T with
  | leaf v => trivial
  | node i br ih =>
    by_cases hij : i = j
    · subst hij
      simpa [restrictWordDT] using ih a
    · simp only [restrictWordDT, hij, ↓reduceIte, NotQueries]
      exact ⟨hij, fun σ ↦ ih σ⟩

/-- `restrictWordDT` preserves `NotQueries j'` for every other cell `j'`. -/
theorem notQueries_restrictWordDT_of {n : ℕ} {α β : Type*} {j j' : Fin n} (a : α)
    {T : WordDecisionTree n α β} (h : NotQueries j' T) :
    NotQueries j' (restrictWordDT j a T) := by
  induction T with
  | leaf v => trivial
  | node i br ih =>
    by_cases hij : i = j
    · subst hij
      simpa [restrictWordDT] using ih a (h.2 a)
    · simp only [restrictWordDT, hij, ↓reduceIte, NotQueries]
      exact ⟨h.1, fun σ ↦ ih σ (h.2 σ)⟩

/-- Prune repeated cell queries along every path of a Boolean `WordDecisionTree` of depth `≤ d`. -/
def pruneWordDT {n : ℕ} {α : Type*} :
    ℕ → WordDecisionTree n α Bool → WordDecisionTree n α Bool
  | _, .leaf v => .leaf v
  | 0, .node _ _ => .leaf false
  | d + 1, .node j br => .node j (fun a ↦ pruneWordDT d (restrictWordDT j a (br a)))

/-- `pruneWordDT d T` evaluates identically to `T` whenever `T.HasDepthLe d`. -/
theorem eval_pruneWordDT {n : ℕ} {α : Type*} :
    ∀ {d : ℕ} (T : WordDecisionTree n α Bool), T.HasDepthLe d →
      ∀ x : Fin n → α, (pruneWordDT d T).eval x = T.eval x
  | _, .leaf v, _, _ => by simp [pruneWordDT]
  | 0, .node j br, h, _ => False.elim (WordDecisionTree.hasDepthLe_node_zero j br h)
  | d + 1, .node j br, h, x => by
    simp only [pruneWordDT, WordDecisionTree.eval_node]
    have hx := (WordDecisionTree.hasDepthLe_node_succ d j br).mp h (x j)
    rw [eval_pruneWordDT (restrictWordDT j (x j) (br (x j)))
      (hasDepthLe_restrictWordDT j (x j) hx) x, eval_restrictWordDT]
    simp

/-- `pruneWordDT d T` has depth at most `min d (n - #avoid)` whenever `T` avoids `avoid`. -/
theorem hasDepthLe_pruneWordDT {n : ℕ} {α : Type*} :
    ∀ {d : ℕ} (T : WordDecisionTree n α Bool) (avoid : Finset (Fin n)),
      T.HasDepthLe d → (∀ j ∈ avoid, NotQueries j T) →
      (pruneWordDT d T).HasDepthLe (min d (n - #avoid))
  | _, .leaf v, _, _, _ => by simp [pruneWordDT]
  | 0, .node j br, _, h, _ => False.elim (WordDecisionTree.hasDepthLe_node_zero j br h)
  | d + 1, .node j br, avoid, h, havoid => by
    have hj_not : j ∉ avoid := fun hmem ↦ (havoid j hmem).1 rfl
    have hcard_ins : #(insert j avoid) = #avoid + 1 := card_insert_of_notMem hj_not
    have hcard_le : #(insert j avoid) ≤ n := (card_le_univ _).trans_eq (by simp)
    have hmin_eq : min (d + 1) (n - #avoid) = min d (n - #(insert j avoid)) + 1 := by omega
    rw [pruneWordDT, hmin_eq, WordDecisionTree.hasDepthLe_node_succ]
    intro a
    refine hasDepthLe_pruneWordDT (restrictWordDT j a (br a)) (insert j avoid)
      (hasDepthLe_restrictWordDT j a ((WordDecisionTree.hasDepthLe_node_succ d j br).mp h a))
      fun j' hj' ↦ ?_
    rcases mem_insert.mp hj' with hj'eq | hmem
    · rw [hj'eq]; exact notQueries_restrictWordDT j a (br a)
    · exact notQueries_restrictWordDT_of a ((havoid j' hmem).2 a)

/-- Point indicator on `Fin w → Bool` as a uniform average of `2^w` Fourier characters. -/
private theorem ite_eq_sum_chi_word {w : ℕ} (u a : Fin w → Bool) :
    (if u = a then (1 : ℝ) else 0) =
      ((2 ^ w : ℝ))⁻¹ * ∑ β : Finset (Fin w), chi ℝ β a * chi ℝ β u := by
  have h := sum_chi_mul_chi (ι := Fin w) a u
  have hcard : (2 : ℝ) ^ Fintype.card (Fin w) = 2 ^ w := by simp
  rw [hcard] at h
  rw [h]
  by_cases hua : u = a
  · subst hua; simp
  · have hau : a ≠ u := Ne.symm hua
    simp [hua, hau]

/-- Step equivalence `((Fin w → Bool) × Finset (Fin w)) × Fin (4^(d*w)) ≃ Fin (4^((d+1)*w))`. -/
private noncomputable def superStepEquiv (d w : ℕ) :
    ((Fin w → Bool) × Finset (Fin w)) × Fin (4 ^ (d * w)) ≃ Fin (4 ^ ((d + 1) * w)) :=
  Fintype.equivFinOfCardEq <| by
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_finset, Fintype.card_fin,
      Fintype.card_bool, prod_const, card_univ]
    rw [show (2 : ℕ) ^ w * 2 ^ w = 4 ^ w by rw [← mul_pow]; norm_num, ← pow_add,
      show w + d * w = (d + 1) * w by ring]

/-- **Super-variable monomial expansion of a depth-`≤ d` Boolean `WordDecisionTree`**:
expands `signVal (T.eval x)` into `4 ^ (d * w)` weighted characters over `Fin (n * 2 ^ w)`
super-variables `liftSuperVar x`, each of degree `≤ d`, magnitude `≤ 1`, and avoiding `avoid`. -/
theorem exists_superVar_expansion {n w : ℕ} :
    ∀ {d : ℕ} (T : WordDecisionTree n (Fin w → Bool) Bool), T.HasDepthLe d →
      ∀ (avoid : Finset (Fin n)), (∀ j ∈ avoid, NotQueries j T) →
      ∃ (e : Fin (4 ^ (d * w)) → Finset (Fin (n * 2 ^ w))) (c : Fin (4 ^ (d * w)) → ℝ),
        (∀ ℓ, #(e ℓ) ≤ d) ∧
        (∀ ℓ, |c ℓ| ≤ 1) ∧
        (∀ ℓ idx, idx ∈ e ℓ → ((superVarEquiv n w).symm idx).1 ∉ avoid) ∧
        ∀ x : Fin n → Fin w → Bool,
          signVal (T.eval x) =
            ((2 ^ (d * w) : ℝ))⁻¹ * ∑ ℓ : Fin (4 ^ (d * w)), c ℓ * chi ℝ (e ℓ) (liftSuperVar x)
  | 0, .leaf v, _, _, _ => by
    refine ⟨fun _ ↦ ∅, fun _ ↦ signVal v, fun _ ↦ by simp, fun _ ↦ by simp [abs_signVal],
      fun _ _ h ↦ False.elim (notMem_empty _ h), fun x ↦ ?_⟩
    simp
  | 0, .node j br, h, _, _ => False.elim (WordDecisionTree.hasDepthLe_node_zero j br h)
  | d + 1, .leaf v, _, avoid, _ => by
    obtain ⟨e₀, c₀, hdeg₀, hbd₀, hav₀, heval₀⟩ :=
      exists_superVar_expansion (d := d) (.leaf v : WordDecisionTree n (Fin w → Bool) Bool)
        (WordDecisionTree.hasDepthLe_leaf d v) avoid (fun _ _ ↦ trivial)
    let es := superStepEquiv d w
    let e : Fin (4 ^ ((d + 1) * w)) → Finset (Fin (n * 2 ^ w)) := fun ℓ ↦ e₀ (es.symm ℓ).2
    let c : Fin (4 ^ ((d + 1) * w)) → ℝ :=
      fun ℓ ↦ if (es.symm ℓ).1.2 = ∅ then c₀ (es.symm ℓ).2 else 0
    refine ⟨e, c, fun ℓ ↦ (hdeg₀ _).trans (Nat.le_succ d), fun ℓ ↦ ?_,
      fun ℓ idx hidx ↦ hav₀ _ idx hidx, fun x ↦ ?_⟩
    · dsimp only [c]
      split_ifs
      · exact hbd₀ _
      · norm_num
    · have hsum : (∑ ℓ : Fin (4 ^ ((d + 1) * w)), c ℓ * chi ℝ (e ℓ) (liftSuperVar x)) =
          (2 ^ w : ℝ) * ∑ ℓ' : Fin (4 ^ (d * w)), c₀ ℓ' * chi ℝ (e₀ ℓ') (liftSuperVar x) := by
        rw [← es.sum_comp, Fintype.sum_prod_type]
        have hinner : ∀ p : (Fin w → Bool) × Finset (Fin w),
            (∑ ℓ' : Fin (4 ^ (d * w)), c (es (p, ℓ')) * chi ℝ (e (es (p, ℓ'))) (liftSuperVar x)) =
            if p.2 = ∅ then ∑ ℓ' : Fin (4 ^ (d * w)), c₀ ℓ' * chi ℝ (e₀ ℓ') (liftSuperVar x)
            else 0 := by
          intro p
          by_cases hp : p.2 = ∅
          · rw [ite_eq_left hp]
            refine sum_congr rfl fun ℓ' _ ↦ ?_
            simp [e, c, hp]
          · rw [ite_eq_right hp]
            refine sum_eq_zero fun ℓ' _ ↦ ?_
            simp [c, hp]
        simp_rw [hinner]
        rw [Fintype.sum_prod_type]
        have hβ : ∀ a : Fin w → Bool,
            (∑ β : Finset (Fin w),
              if (a, β).2 = ∅ then ∑ ℓ', c₀ ℓ' * chi ℝ (e₀ ℓ') (liftSuperVar x) else 0) =
            ∑ ℓ', c₀ ℓ' * chi ℝ (e₀ ℓ') (liftSuperVar x) := by
          intro a
          rw [sum_eq_single ∅]
          · simp
          · intro β _ hβ; exact ite_eq_right hβ
          · intro h; exact absurd (mem_univ _) h
        rw [sum_congr rfl fun a _ ↦ hβ a]
        simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hpow : ((2 : ℝ) ^ ((d + 1) * w))⁻¹ = ((2 : ℝ) ^ w)⁻¹ * ((2 : ℝ) ^ (d * w))⁻¹ := by
        rw [show (d + 1) * w = w + d * w by ring, pow_add, mul_inv]
      rw [hsum, hpow]
      have h2w : (2 : ℝ) ^ w ≠ 0 := by positivity
      have hcancel : ((2 : ℝ) ^ w)⁻¹ * ((2 : ℝ) ^ (d * w))⁻¹ *
            ((2 : ℝ) ^ w * ∑ ℓ', c₀ ℓ' * chi ℝ (e₀ ℓ') (liftSuperVar x)) =
          ((2 : ℝ) ^ (d * w))⁻¹ * ∑ ℓ', c₀ ℓ' * chi ℝ (e₀ ℓ') (liftSuperVar x) := by
        field_simp
      rw [hcancel]
      exact heval₀ x
  | d + 1, .node j br, h, avoid, havoid => by
    classical
    have hj_not : j ∉ avoid := fun hmem ↦ (havoid j hmem).1 rfl
    have hbranch : ∀ a : Fin w → Bool,
        ∃ (ea : Fin (4 ^ (d * w)) → Finset (Fin (n * 2 ^ w))) (ca : Fin (4 ^ (d * w)) → ℝ),
          (∀ ℓ', #(ea ℓ') ≤ d) ∧ (∀ ℓ', |ca ℓ'| ≤ 1) ∧
          (∀ ℓ' idx, idx ∈ ea ℓ' → ((superVarEquiv n w).symm idx).1 ∉ insert j avoid) ∧
          ∀ x : Fin n → Fin w → Bool,
            signVal ((restrictWordDT j a (br a)).eval x) =
              ((2 ^ (d * w) : ℝ))⁻¹ *
                ∑ ℓ' : Fin (4 ^ (d * w)), ca ℓ' * chi ℝ (ea ℓ') (liftSuperVar x) := by
      intro a
      refine exists_superVar_expansion (restrictWordDT j a (br a))
        (hasDepthLe_restrictWordDT j a ((WordDecisionTree.hasDepthLe_node_succ d j br).mp h a))
        (insert j avoid) fun j' hj' ↦ ?_
      rcases mem_insert.mp hj' with hj'eq | hmem
      · rw [hj'eq]; exact notQueries_restrictWordDT j a (br a)
      · exact notQueries_restrictWordDT_of a ((havoid j' hmem).2 a)
    choose ea ca hdeg_a hbd_a hav_a heval_a using hbranch
    let es := superStepEquiv d w
    let mkE (a : Fin w → Bool) (β : Finset (Fin w)) (ℓ' : Fin (4 ^ (d * w))) :
        Finset (Fin (n * 2 ^ w)) :=
      if β = ∅ then ea a ℓ' else insert (superVarEquiv n w (j, β)) (ea a ℓ')
    let mkC (a : Fin w → Bool) (β : Finset (Fin w)) (ℓ' : Fin (4 ^ (d * w))) : ℝ :=
      chi ℝ β a * ca a ℓ'
    let e : Fin (4 ^ ((d + 1) * w)) → Finset (Fin (n * 2 ^ w)) :=
      fun ℓ ↦ mkE (es.symm ℓ).1.1 (es.symm ℓ).1.2 (es.symm ℓ).2
    let c : Fin (4 ^ ((d + 1) * w)) → ℝ :=
      fun ℓ ↦ mkC (es.symm ℓ).1.1 (es.symm ℓ).1.2 (es.symm ℓ).2
    refine ⟨e, c, ?_, ?_, ?_, ?_⟩
    · intro ℓ
      dsimp only [e, mkE]
      split_ifs
      · exact (hdeg_a _ _).trans (Nat.le_succ d)
      · exact (card_insert_le _ _).trans (Nat.succ_le_succ (hdeg_a _ _))
    · intro ℓ
      dsimp only [c, mkC]
      rw [abs_mul, abs_chi, one_mul]
      exact hbd_a _ _
    · intro ℓ idx hidx
      dsimp only [e, mkE] at hidx
      split_ifs at hidx with hβ
      · exact fun hmem ↦ hav_a _ _ idx hidx (mem_insert_of_mem hmem)
      · rcases mem_insert.mp hidx with rfl | hmem
        · simpa using hj_not
        · exact fun ha ↦ hav_a _ _ idx hmem (mem_insert_of_mem ha)
    · intro x
      have hpoint : signVal ((WordDecisionTree.node j br).eval x) =
          ∑ a : Fin w → Bool, (if x j = a then (1 : ℝ) else 0) *
            signVal ((restrictWordDT j a (br a)).eval x) := by
        rw [sum_eq_single (x j)]
        · simp only [↓reduceIte, one_mul, eval_restrictWordDT, Function.update_eq_self,
            WordDecisionTree.eval_node]
        · intro a _ ha; simp [Ne.symm ha]
        · intro h; exact absurd (mem_univ _) h
      have hchi_step : ∀ (a : Fin w → Bool) (β : Finset (Fin w)) (ℓ' : Fin (4 ^ (d * w))),
          chi ℝ (mkE a β ℓ') (liftSuperVar x) =
            chi ℝ β (x j) * chi ℝ (ea a ℓ') (liftSuperVar x) := by
        intro a β ℓ'
        dsimp only [mkE]
        by_cases hβ : β = ∅
        · rw [ite_eq_left hβ, hβ, chi_empty, one_mul]
        · rw [ite_eq_right hβ]
          have hnotmem : superVarEquiv n w (j, β) ∉ ea a ℓ' := by
            intro hmem
            have h1 := hav_a a ℓ' (superVarEquiv n w (j, β)) hmem
            simp at h1
          rw [chi_eq_prod_signVal, prod_insert hnotmem, ← chi_eq_prod_signVal]
          congr 1
          dsimp only [liftSuperVar]
          rw [Equiv.symm_apply_apply, ← chi_eq_signVal_parityOn]
      rw [hpoint, ← es.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [ite_eq_sum_chi_word (x j), heval_a]
      have hpow : ((2 : ℝ) ^ ((d + 1) * w))⁻¹ = ((2 : ℝ) ^ w)⁻¹ * ((2 : ℝ) ^ (d * w))⁻¹ := by
        rw [show (d + 1) * w = w + d * w by ring, pow_add, mul_inv]
      rw [hpow, mul_sum]
      refine sum_congr rfl fun a _ ↦ ?_
      have hrhs : (∑ β : Finset (Fin w), ∑ ℓ' : Fin (4 ^ (d * w)),
            c (es ((a, β), ℓ')) * chi ℝ (e (es ((a, β), ℓ'))) (liftSuperVar x)) =
          (∑ β : Finset (Fin w), chi ℝ β a * chi ℝ β (x j)) *
            (∑ ℓ' : Fin (4 ^ (d * w)), ca a ℓ' * chi ℝ (ea a ℓ') (liftSuperVar x)) := by
        rw [sum_mul]
        refine sum_congr rfl fun β _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun ℓ' _ ↦ ?_
        simp only [e, c, Equiv.symm_apply_apply, hchi_step, mkC]
        ring
      rw [hrhs]
      ring

/-- **Padded Super-Variable XOR Reduction for `AdaptiveDTCircuit`**:
Given `C : AdaptiveDTCircuit t n m α` (`Fintype.card α = 2 ^ w`, `2 ≤ n`, `2 ≤ t`, `1 ≤ w`),
sets `t' := min t n` and `N := 8 * n * 2 ^ w`, and constructs `(t' + 1) * 4 ^ (t' * w)` weighted
`s`-XOR schemes on `Fin N` (`s ∈ {0, ..., t'}`) whose edges all avoid the reserved coordinate
`⟨N - 1, _⟩`, such that refuting every scheme to `2 * ε / ((t' + 1) * 2 ^ (t' * w))` certifies
`1 / 2 - ε ≤ relHammingDist (C.eval x) b` for ALL `x : Fin n → α`. -/
theorem exists_superVar_schemes_padded {t n m w : ℕ} {α : Type*} [Fintype α]
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hw : 1 ≤ w) (hm : 0 < m) (hα : Fintype.card α = 2 ^ w)
    (C : AdaptiveDTCircuit t n m α) :
    let t' := min t n
    let N := 8 * n * 2 ^ w
    ∃ schemes : ∀ s : Fin (t' + 1), Fin (4 ^ (t' * w)) → WeightedKXORScheme s.val N m,
      (∀ (ℓ : Fin (4 ^ (t' * w))) (c : Fin m),
        (⟨N - 1, by
          have : 0 < 8 * n * 2 ^ w := by positivity
          omega⟩ : Fin N) ∉
          (schemes ⟨1, by omega⟩ ℓ).hypergraph.edges c) ∧
      ∀ (b : Fin m → Bool) (ε : ℝ), 0 ≤ ε →
        (∀ s ℓ, (schemes s ℓ).val b ≤ 2 * ε / (((t' + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (t' * w))) →
        ∀ x : Fin n → α, 1 / 2 - ε ≤ relHammingDist (C.eval x) b := by
  classical
  intro t' N
  let eα : (Fin w → Bool) ≃ α := Fintype.equivOfCardEq (by simp [hα])
  have hN_ge : n * 2 ^ w + 2 ≤ N := by
    have h2w : 2 ≤ 2 ^ w := le_self_pow₀ (by norm_num) (by omega)
    dsimp only [N]
    nlinarith
  have ht'_le : t' ≤ N - 1 := by
    have h2w : 2 ≤ 2 ^ w := le_self_pow₀ (by norm_num) (by omega)
    have htn : t' ≤ n := min_le_right t n
    have hN2 : 2 * n ≤ N := by dsimp only [N]; nlinarith
    omega
  have hexp : ∀ i : Fin m,
      ∃ (ei : Fin (4 ^ (t' * w)) → Finset (Fin (n * 2 ^ w))) (ci : Fin (4 ^ (t' * w)) → ℝ),
        (∀ ℓ, #(ei ℓ) ≤ t') ∧ (∀ ℓ, |ci ℓ| ≤ 1) ∧
        ∀ x : Fin n → Fin w → Bool,
          signVal (((C.tree i).comapAlphabet eα).eval x) =
            ((2 ^ (t' * w) : ℝ))⁻¹ *
              ∑ ℓ : Fin (4 ^ (t' * w)), ci ℓ * chi ℝ (ei ℓ) (liftSuperVar x) := by
    intro i
    let Ti := (C.tree i).comapAlphabet eα
    have hdep : Ti.HasDepthLe t := WordDecisionTree.hasDepthLe_comapAlphabet eα (C.depth_le i)
    have hpr_dep : (pruneWordDT t Ti).HasDepthLe t' := by
      have h1 := hasDepthLe_pruneWordDT Ti ∅ hdep (fun _ h ↦ False.elim (notMem_empty _ h))
      simpa [t'] using h1
    obtain ⟨ei, ci, hdeg, hbd, _, heval⟩ :=
      exists_superVar_expansion (pruneWordDT t Ti) hpr_dep ∅
        (fun _ h ↦ False.elim (notMem_empty _ h))
    refine ⟨ei, ci, hdeg, hbd, fun x ↦ ?_⟩
    rw [← eval_pruneWordDT Ti hdep x]
    exact heval x
  choose ei ci hdeg_i hbd_i heval_i using hexp
  let emb : Fin (n * 2 ^ w) ↪ Fin N := Fin.castLEEmb (by omega)
  -- Dummy `s`-subset of `Fin (N - 1)` avoiding `⟨N - 1, _⟩`
  let dummyEdge (s : Fin (t' + 1)) : Finset (Fin N) :=
    (Finset.range s.val).attach.image (fun j ↦ ⟨j.val, by
      have hj := Finset.mem_range.mp j.2
      have : s.val ≤ t' := Nat.lt_succ_iff.mp s.isLt
      omega⟩)
  have hdummy_card : ∀ s : Fin (t' + 1), #(dummyEdge s) = s.val := by
    intro s
    rw [card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
      have hv := congrArg Fin.val h; exact hv))]
    simp
  have hdummy_avoid : ∀ s : Fin (t' + 1),
      (⟨N - 1, by
        have : 0 < 8 * n * 2 ^ w := by positivity
        omega⟩ : Fin N) ∉ dummyEdge s := by
    intro s hmem
    obtain ⟨j, _, hjEq⟩ := mem_image.mp hmem
    have hj := Finset.mem_range.mp j.2
    have hval := congrArg Fin.val hjEq
    dsimp only at hval
    have : s.val ≤ t' := Nat.lt_succ_iff.mp s.isLt
    omega
  let schemes (s : Fin (t' + 1)) (ℓ : Fin (4 ^ (t' * w))) : WeightedKXORScheme s.val N m :=
    { hypergraph :=
        { edges := fun i ↦ if #(ei i ℓ) = s.val then (ei i ℓ).map emb else dummyEdge s
          card_eq := fun i ↦ by
            split_ifs with hcard
            · rw [card_map, hcard]
            · exact hdummy_card s }
      weights := fun i ↦ if #(ei i ℓ) = s.val then ci i ℓ else 0
      abs_weight_le_one := fun i ↦ by
        split_ifs
        · exact hbd_i i ℓ
        · norm_num }
  refine ⟨schemes, ?_, ?_⟩
  · intro ℓ i
    dsimp only [schemes]
    split_ifs
    · intro hmem
      obtain ⟨u, _, huEq⟩ := mem_map.mp hmem
      have hval := congrArg Fin.val huEq
      have hu : u.val < n * 2 ^ w := u.isLt
      simp only [emb, Fin.coe_castLEEmb, Fin.val_castLE] at hval
      omega
    · exact hdummy_avoid ⟨1, by omega⟩
  · intro b ε _ hvals x
    let x' : Fin n → Fin w → Bool := fun j ↦ eα.symm (x j)
    let z : Fin N → Bool :=
      fun idx ↦ if h : idx.val < n * 2 ^ w then liftSuperVar x' ⟨idx.val, h⟩ else false
    have hchi_map : ∀ (S : Finset (Fin (n * 2 ^ w))),
        chi ℝ (S.map emb) z = chi ℝ S (liftSuperVar x') := by
      intro S
      rw [chi_eq_prod_signVal, chi_eq_prod_signVal, prod_map]
      refine prod_congr rfl fun u _ ↦ ?_
      have hlt : ((emb u : Fin N) : ℕ) < n * 2 ^ w := u.isLt
      simp only [z, hlt, ↓reduceDIte]
      rfl
    have hterm_sum : ∀ (i : Fin m) (ℓ : Fin (4 ^ (t' * w))),
        ∑ s : Fin (t' + 1),
            (schemes s ℓ).weights i * signVal (b i) *
              chi ℝ ((schemes s ℓ).hypergraph.edges i) z =
          ci i ℓ * signVal (b i) * chi ℝ (ei i ℓ) (liftSuperVar x') := by
      intro i ℓ
      let s₀ : Fin (t' + 1) := ⟨#(ei i ℓ), Nat.lt_succ_of_le (hdeg_i i ℓ)⟩
      rw [sum_eq_single s₀]
      · dsimp only [schemes, s₀]
        rw [ite_eq_left rfl, ite_eq_left rfl, hchi_map]
      · intro s _ hs
        have hne : #(ei i ℓ) ≠ s.val := fun heq ↦ hs (Fin.ext heq.symm)
        dsimp only [schemes]
        rw [ite_eq_right hne, zero_mul, zero_mul]
      · intro h; exact absurd (mem_univ _) h
    have hcorr_eq : signCorr (C.eval x) b =
        ((2 ^ (t' * w) : ℝ))⁻¹ *
          ∑ s : Fin (t' + 1), ∑ ℓ : Fin (4 ^ (t' * w)), (schemes s ℓ).eval b z := by
      rw [signCorr_eq_sum_div]
      have hbit : ∀ i : Fin m,
          signVal (C.eval x i) * signVal (b i) =
            ((2 ^ (t' * w) : ℝ))⁻¹ *
              ∑ s : Fin (t' + 1), ∑ ℓ : Fin (4 ^ (t' * w)),
                (schemes s ℓ).weights i * signVal (b i) *
                  chi ℝ ((schemes s ℓ).hypergraph.edges i) z := by
        intro i
        have hev : C.eval x i = ((C.tree i).comapAlphabet eα).eval x' := by
          simp [x']
        rw [hev, heval_i i x', mul_assoc, sum_mul]
        congr 1
        rw [sum_comm]
        refine sum_congr rfl fun ℓ _ ↦ ?_
        rw [hterm_sum i ℓ]
        ring
      simp_rw [hbit, ← mul_sum, mul_div_assoc, sum_div]
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun s _ ↦ ?_
      rw [sum_comm]
      refine sum_congr rfl fun ℓ _ ↦ ?_
      rw [WeightedKXORScheme.eval_eq_sum_div, sum_div]
    have hcorr_le : signCorr (C.eval x) b ≤ 2 * ε := by
      calc signCorr (C.eval x) b
          ≤ |signCorr (C.eval x) b| := le_abs_self _
        _ = ((2 ^ (t' * w) : ℝ))⁻¹ *
              |∑ s : Fin (t' + 1), ∑ ℓ : Fin (4 ^ (t' * w)), (schemes s ℓ).eval b z| := by
              rw [hcorr_eq, abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ ((2 ^ (t' * w) : ℝ))⁻¹ *
              ∑ s : Fin (t' + 1), ∑ ℓ : Fin (4 ^ (t' * w)), |(schemes s ℓ).eval b z| := by
              gcongr
              exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ ↦ abs_sum_le_sum_abs _ _)
        _ ≤ ((2 ^ (t' * w) : ℝ))⁻¹ *
              ∑ s : Fin (t' + 1), ∑ ℓ : Fin (4 ^ (t' * w)), (schemes s ℓ).val b := by
              gcongr with s _ ℓ _
              exact (schemes s ℓ).abs_eval_le_val b z
        _ ≤ ((2 ^ (t' * w) : ℝ))⁻¹ *
              ∑ _s : Fin (t' + 1), ∑ _ℓ : Fin (4 ^ (t' * w)),
                (2 * ε / (((t' + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (t' * w))) := by
              gcongr with s _ ℓ _
              exact hvals s ℓ
        _ = 2 * ε := by
              simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
                Nat.cast_ofNat]
              have h4 : (4 : ℝ) ^ (t' * w) = (2 : ℝ) ^ (t' * w) * (2 : ℝ) ^ (t' * w) := by
                rw [← mul_pow]; norm_num
              rw [h4]
              have h2pos : (2 : ℝ) ^ (t' * w) ≠ 0 := by positivity
              have htpos : (((t' + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
              field_simp
    exact half_sub_le_relHammingDist_of_signCorr_le hm hcorr_le

/-! ### Dummy-Variable `0`/`1`-XOR Embeddings and `N ^ (-98 * r)` Refutation Engine -/

/-- Embed a `0`-XOR scheme on `N ≥ 2` variables into a `2`-XOR scheme on the same `N` variables
by mapping every empty edge to `{0, 1}`. Preserves (in fact equals) `val b` for every `b`. -/
def embedZeroXORToTwo {N m : ℕ} (hN : 2 ≤ N) (ψ : WeightedKXORScheme 0 N m) :
    WeightedKXORScheme 2 N m where
  hypergraph :=
    { edges := fun _ ↦
        let v0 : Fin N := ⟨0, by omega⟩
        let v1 : Fin N := ⟨1, by omega⟩
        {v0, v1}
      card_eq := fun _ ↦ by
        dsimp only
        rw [card_pair]
        intro h
        have hv := congrArg Fin.val h
        norm_num at hv }
  weights := ψ.weights
  abs_weight_le_one := ψ.abs_weight_le_one

/-- `embedZeroXORToTwo` upper-bounds the value of the original `0`-XOR scheme. -/
theorem val_le_embedZeroXORToTwo {N m : ℕ} (hN : 2 ≤ N) (ψ : WeightedKXORScheme 0 N m)
    (b : Fin m → Bool) : ψ.val b ≤ (embedZeroXORToTwo hN ψ).val b := by
  rw [WeightedKXORScheme.val_le_iff]
  intro x
  have heq : ψ.eval b x = (embedZeroXORToTwo hN ψ).eval b (fun _ ↦ false) := by
    rw [WeightedKXORScheme.eval_eq_sum_div, WeightedKXORScheme.eval_eq_sum_div]
    congr 1
    refine sum_congr rfl fun c _ ↦ ?_
    have he0 : ψ.hypergraph.edges c = ∅ := card_eq_zero.mp (ψ.hypergraph.card_eq c)
    rw [he0, chi_empty]
    simp [embedZeroXORToTwo, chi_eq_prod_signVal]
  rw [heq]
  exact (embedZeroXORToTwo hN ψ).abs_eval_le_val b (fun _ ↦ false)

/-- Embed a `1`-XOR scheme on `N ≥ 2` variables whose edges avoid `⟨N - 1, _⟩` into a `2`-XOR
scheme on the same `N` variables by inserting `⟨N - 1, _⟩` into every singleton edge. -/
def embedOneXORToTwo {N m : ℕ} (hN : 2 ≤ N) (ψ : WeightedKXORScheme 1 N m)
    (havoid : ∀ c, (⟨N - 1, by omega⟩ : Fin N) ∉ ψ.hypergraph.edges c) :
    WeightedKXORScheme 2 N m where
  hypergraph :=
    { edges := fun c ↦ insert (⟨N - 1, by omega⟩ : Fin N) (ψ.hypergraph.edges c)
      card_eq := fun c ↦ by rw [card_insert_of_notMem (havoid c), ψ.hypergraph.card_eq c] }
  weights := ψ.weights
  abs_weight_le_one := ψ.abs_weight_le_one

/-- `embedOneXORToTwo` upper-bounds the value of the original `1`-XOR scheme. -/
theorem val_le_embedOneXORToTwo {N m : ℕ} (hN : 2 ≤ N) (ψ : WeightedKXORScheme 1 N m)
    (havoid : ∀ c, (⟨N - 1, by omega⟩ : Fin N) ∉ ψ.hypergraph.edges c) (b : Fin m → Bool) :
    ψ.val b ≤ (embedOneXORToTwo hN ψ havoid).val b := by
  rw [WeightedKXORScheme.val_le_iff]
  intro x
  let x' : Fin N → Bool := Function.update x ⟨N - 1, by omega⟩ false
  have heq : ψ.eval b x = (embedOneXORToTwo hN ψ havoid).eval b x' := by
    rw [WeightedKXORScheme.eval_eq_sum_div, WeightedKXORScheme.eval_eq_sum_div]
    congr 1
    refine sum_congr rfl fun c _ ↦ ?_
    dsimp only [embedOneXORToTwo]
    rw [chi_eq_prod_signVal, chi_eq_prod_signVal, prod_insert (havoid c)]
    have hx'last : x' ⟨N - 1, by omega⟩ = false := by simp [x']
    rw [hx'last, signVal_false, one_mul]
    congr 1
    refine prod_congr rfl fun u hu ↦ ?_
    have hne : u ≠ ⟨N - 1, by omega⟩ := fun h ↦ havoid c (h ▸ hu)
    simp [x', hne]
  rw [heq]
  exact (embedOneXORToTwo hN ψ havoid).abs_eval_le_val b x'

/-- Even-arity refutation retaining full `2 / N ^ (100 * r)` failure-probability decay. -/
private theorem refute_even_r_decay {q N m r : ℕ} (hq : 1 ≤ q) (hkr : 2 * q ≤ r)
    (hrN : 8 * r ≤ N) (hN : 2 ≤ N) (hm : 0 < m) {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hη : 0 ≤ η)
    {D : PMF (Fin m → Bool)} (hD : IsKWiseSmallBias (2 * ⌈(r : ℝ) * Real.log N⌉₊) η D)
    (ψ : WeightedKXORScheme (2 * q) N m)
    (hm_ge : 100 * Real.exp 102 * (N : ℝ) * Real.log N *
      ((N : ℝ) / (r : ℝ)) ^ (q - 1) / ε ^ 2 ≤ m)
    (hη_le : η ≤ (N : ℝ) ^ (-(r : ℤ)) *
      (Real.exp (-51) * ε) ^ (2 * ⌈(r : ℝ) * Real.log N⌉₊)) :
    ∃ cert : (Fin m → Bool) → Prop,
      (∀ b, cert b → ψ.val b ≤ ε) ∧
      (D.toOuterMeasure {b | ¬cert b}).toReal ≤ 2 / (N : ℝ) ^ (100 * r) := by
  let p := ⌈(r : ℝ) * Real.log N⌉₊
  let cert : (Fin m → Bool) → Prop := fun b ↦
    ((evenKikuchiReweighted ψ r b) ^ (2 * p)).trace < (ε / 2) ^ (2 * p)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hrlog_pos : 0 < (r : ℝ) * Real.log N := mul_pos hr_pos hlog_pos
  have hp_pos : 0 < p := Nat.ceil_pos.mpr hrlog_pos
  have hlam_pos : 0 < ε / 2 := by positivity
  have hqr : q ≤ r := by omega
  have hrq : r + q ≤ N := by omega
  have hd_ge := evenKikuchiAvgDeg_ge (n := N) (m := m) (r := r) (q := q) hq hkr hrN
  have hp_le : (p : ℝ) ≤ 3 * ((r : ℝ) * Real.log N) := by
    have hceil := Nat.ceil_lt_add_one hrlog_pos.le
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log N := hln2.trans (Real.log_le_log (by norm_num) h2)
    have hrlog_ge : (1 / 2 : ℝ) ≤ (r : ℝ) * Real.log N := by nlinarith only [hr_ge1, hlog2]
    linarith only [hceil, hrlog_ge]
  have hd_lb : 50 * Real.exp 102 * ((r : ℝ) * Real.log N) / ε ^ 2 ≤
      evenKikuchiAvgDeg N m r q := by
    have hmul := mul_le_mul_of_nonneg_left hm_ge
      (show 0 ≤ (1 / 2 : ℝ) * ((r : ℝ) / (N : ℝ)) ^ q by positivity)
    refine le_trans ?_ (hmul.trans hd_ge)
    have hpow_split :
        ((r : ℝ) / (N : ℝ)) ^ q * ((N : ℝ) / (r : ℝ)) ^ (q - 1) = (r : ℝ) / (N : ℝ) := by
      have hqeq : q = (q - 1) + 1 := by omega
      conv_lhs => rw [hqeq, pow_succ]
      have hinv : ((r : ℝ) / (N : ℝ)) ^ (q - 1) * ((N : ℝ) / (r : ℝ)) ^ (q - 1) = 1 := by
        rw [← mul_pow]
        have : (r : ℝ) / (N : ℝ) * ((N : ℝ) / (r : ℝ)) = 1 := by field_simp
        rw [this, one_pow]
      calc ((r : ℝ) / (N : ℝ)) ^ (q - 1) * ((r : ℝ) / (N : ℝ)) * ((N : ℝ) / (r : ℝ)) ^ (q - 1)
          = (((r : ℝ) / (N : ℝ)) ^ (q - 1) * ((N : ℝ) / (r : ℝ)) ^ (q - 1)) *
              ((r : ℝ) / (N : ℝ)) := by ring
        _ = 1 * ((r : ℝ) / (N : ℝ)) := by rw [hinv]
        _ = (r : ℝ) / (N : ℝ) := one_mul _
    apply le_of_eq
    calc 50 * Real.exp 102 * ((r : ℝ) * Real.log N) / ε ^ 2
        = (1 / 2 : ℝ) * (100 * Real.exp 102 * (N : ℝ) * Real.log N *
            ((r : ℝ) / (N : ℝ)) / ε ^ 2) := by field_simp; ring
      _ = (1 / 2 : ℝ) * (100 * Real.exp 102 * (N : ℝ) * Real.log N *
            (((r : ℝ) / (N : ℝ)) ^ q * ((N : ℝ) / (r : ℝ)) ^ (q - 1)) / ε ^ 2) := by
          rw [hpow_split]
      _ = (1 / 2 : ℝ) * ((r : ℝ) / (N : ℝ)) ^ q *
            (100 * Real.exp 102 * (N : ℝ) * Real.log N *
              ((N : ℝ) / (r : ℝ)) ^ (q - 1) / ε ^ 2) := by ring
  have hd_pos : 0 < evenKikuchiAvgDeg N m r q := evenKikuchiAvgDeg_pos hm hqr hrq
  have hpd : (p : ℝ) ≤ evenKikuchiAvgDeg N m r q := by
    have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
    have h1 : (1 : ℝ) ≤ 1 / ε ^ 2 := by rw [le_div_iff₀ (by positivity), one_mul]; exact hε2
    have hexp1 : (1 : ℝ) ≤ Real.exp 102 := Real.one_le_exp (by norm_num)
    have hprod1 : (1 : ℝ) ≤ Real.exp 102 / ε ^ 2 := by
      rw [div_eq_mul_inv, ← one_div]; nlinarith only [hexp1, h1]
    have hle1 : (p : ℝ) ≤ 50 * Real.exp 102 * ((r : ℝ) * Real.log N) / ε ^ 2 := by
      have : 50 * Real.exp 102 * ((r : ℝ) * Real.log N) / ε ^ 2 =
          50 * ((r : ℝ) * Real.log N) * (Real.exp 102 / ε ^ 2) := by ring
      rw [this]
      nlinarith only [hp_le, hrlog_pos, hprod1]
    exact hle1.trans hd_lb
  refine ⟨cert, fun b hcert ↦ le_of_lt (by
    have := (evenKikuchi_cert_sound hm hqr hrq hp_pos hlam_pos ψ b hcert).2
    linarith), ?_⟩
  have hcompl_eq : {b | ¬cert b} =
      {b | (ε / 2) ^ (2 * p) ≤ ((evenKikuchiReweighted ψ r b) ^ (2 * p)).trace} := by
    ext b; simp [cert, not_lt]
  rw [hcompl_eq]
  have htail := evenKikuchi_traceCert_tail hm hqr hrq hp_pos hη hlam_pos hD ψ hpd
  have hterm1 : (N.choose r : ℝ) *
      (4 * (p : ℝ) / ((ε / 2) ^ 2 * evenKikuchiAvgDeg N m r q)) ^ p ≤ 1 / (N : ℝ) ^ (100 * r) := by
    have hratio : 4 * (p : ℝ) / ((ε / 2) ^ 2 * evenKikuchiAvgDeg N m r q) ≤ Real.exp (-101) := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by positivity) (Real.exp_pos 101)]
      have h1 : (ε / 2) ^ 2 * (50 * Real.exp 102 * ((r : ℝ) * Real.log N) / ε ^ 2) =
          (25 / 2 : ℝ) * Real.exp 102 * ((r : ℝ) * Real.log N) := by field_simp; ring
      have h2 : (25 / 2 : ℝ) * Real.exp 102 * ((r : ℝ) * Real.log N) ≤
          (ε / 2) ^ 2 * evenKikuchiAvgDeg N m r q := by
        rw [← h1]; exact mul_le_mul_of_nonneg_left hd_lb (by positivity)
      have hexp_split : Real.exp 102 = Real.exp 1 * Real.exp 101 := by rw [← Real.exp_add]; norm_num
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have hexp_pos : 0 < Real.exp 101 := Real.exp_pos 101
      have h25 : 25 * Real.exp 101 * ((r : ℝ) * Real.log N) ≤
          (25 / 2 : ℝ) * Real.exp 102 * ((r : ℝ) * Real.log N) := by
        rw [hexp_split]
        have : 2 * Real.exp 101 ≤ Real.exp 1 * Real.exp 101 := by nlinarith only [he1, hexp_pos]
        nlinarith only [this, hrlog_pos]
      nlinarith only [hp_le, h2, h25, hexp_pos]
    have hpow := (pow_le_pow_left₀ (by positivity) hratio p).trans
      (exp_neg_mul_pow_le_rpow (r := r) (p := p) hN (a := 101) (by norm_num) (Nat.le_ceil _))
    calc (N.choose r : ℝ) * (4 * (p : ℝ) / ((ε / 2) ^ 2 * evenKikuchiAvgDeg N m r q)) ^ p
        ≤ (N : ℝ) ^ r * (N : ℝ) ^ (-(101 * (r : ℝ))) :=
          mul_le_mul (choose_le_pow_real N r) hpow (by positivity) (by positivity)
      _ = (N : ℝ) ^ ((r : ℝ) + -(101 * (r : ℝ))) := by
          rw [← Real.rpow_natCast (N : ℝ) r, ← Real.rpow_add hN_pos]
      _ = (N : ℝ) ^ (-((100 * r : ℕ) : ℝ)) := by congr 1; push_cast; ring
      _ = 1 / (N : ℝ) ^ (100 * r) := by rw [Real.rpow_neg hN_pos.le, one_div, Real.rpow_natCast]
  have hterm2 : η * (N.choose r : ℝ) / (ε / 2) ^ (2 * p) ≤ 1 / (N : ℝ) ^ (100 * r) := by
    have h1 : η * (N.choose r : ℝ) ≤ (Real.exp (-51) * ε) ^ (2 * p) := by
      have hch := choose_le_pow_real N r
      have hinv : (N : ℝ) ^ (-(r : ℤ)) * (N : ℝ) ^ r = 1 := by
        rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
      calc η * (N.choose r : ℝ)
          ≤ ((N : ℝ) ^ (-(r : ℤ)) * (Real.exp (-51) * ε) ^ (2 * p)) * (N : ℝ) ^ r :=
            mul_le_mul hη_le hch (Nat.cast_nonneg _) (by positivity)
        _ = ((N : ℝ) ^ (-(r : ℤ)) * (N : ℝ) ^ r) * (Real.exp (-51) * ε) ^ (2 * p) := by ring
        _ = (Real.exp (-51) * ε) ^ (2 * p) := by rw [hinv, one_mul]
    have h2 : (Real.exp (-51) * ε) ^ (2 * p) / (ε / 2) ^ (2 * p) =
        (2 * Real.exp (-51)) ^ (2 * p) := by rw [← div_pow]; congr 1; field_simp
    have hbase : 2 * Real.exp (-51) ≤ Real.exp (-50) := by
      rw [show (-50 : ℝ) = 1 + (-51) by norm_num, Real.exp_add]
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have hexp_pos : 0 < Real.exp (-51) := Real.exp_pos (-51)
      nlinarith only [he1, hexp_pos]
    have hpow2 : (2 * Real.exp (-51)) ^ (2 * p) ≤ (Real.exp (-100)) ^ p := by
      calc (2 * Real.exp (-51)) ^ (2 * p)
          ≤ (Real.exp (-50)) ^ (2 * p) := pow_le_pow_left₀ (by positivity) hbase (2 * p)
        _ = (Real.exp (-50) ^ 2) ^ p := pow_mul _ 2 p
        _ = (Real.exp (-100)) ^ p := by congr 1; rw [sq, ← Real.exp_add]; norm_num
    have hexp_le := exp_neg_mul_pow_le_rpow (r := r) (p := p) hN (a := 100) (by norm_num)
      (Nat.le_ceil _)
    calc η * (N.choose r : ℝ) / (ε / 2) ^ (2 * p)
        ≤ (Real.exp (-51) * ε) ^ (2 * p) / (ε / 2) ^ (2 * p) := by gcongr
      _ = (2 * Real.exp (-51)) ^ (2 * p) := h2
      _ ≤ (Real.exp (-100)) ^ p := hpow2
      _ ≤ (N : ℝ) ^ (-(100 * (r : ℝ))) := hexp_le
      _ = (N : ℝ) ^ (-((100 * r : ℕ) : ℝ)) := by congr 1; push_cast; ring
      _ = 1 / (N : ℝ) ^ (100 * r) := by rw [Real.rpow_neg hN_pos.le, one_div, Real.rpow_natCast]
  have hsum2 : 1 / (N : ℝ) ^ (100 * r) + 1 / (N : ℝ) ^ (100 * r) = 2 / (N : ℝ) ^ (100 * r) := by
    ring
  linarith only [htail, hterm1, hterm2, hsum2]

/-- Odd-arity refutation retaining full `2 / N ^ (98 * r)` failure-probability decay. -/
private theorem refute_odd_r_decay {k N m r : ℕ} (hN : 2 ≤ N) (hk3 : 3 ≤ k) (hkr : k ≤ r)
    (hrN : 8 * r ≤ N) {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 ≤ η)
    (hm_ge : cRefute ^ k * (N : ℝ) * Real.log N * ((N : ℝ) / r) ^ ((k : ℝ) / 2 - 1) / ε ^ 4 ≤ m)
    (hη_le : η ≤ (N : ℝ) ^ (-(r : ℤ)) * (cAlmost * ε) ^ (2 * ⌈(r : ℝ) * Real.log N⌉₊))
    {D : PMF (Fin m → Bool)} (hD : IsKWiseSmallBias (2 * ⌈(r : ℝ) * Real.log N⌉₊) η D)
    (ψ : WeightedKXORScheme k N m) :
    ∃ cert : (Fin m → Bool) → Prop,
      (∀ b, cert b → ψ.val b ≤ ε) ∧
      (D.toOuterMeasure {b | ¬cert b}).toReal ≤ 2 / (N : ℝ) ^ (98 * r) := by
  have hr1 : 1 ≤ r := by omega
  have hr3 : 3 ≤ r := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog_ge : (69 / 100 : ℝ) < Real.log N :=
    hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hlog_pos : 0 < Real.log N := by linarith only [hlog_ge]
  have hrlog_ge2 : (2 : ℝ) < (r : ℝ) * Real.log N := by
    have hr3R : (3 : ℝ) ≤ r := by exact_mod_cast hr3
    nlinarith only [hr3R, hlog_ge]
  let M := ⌈(r : ℝ) * Real.log N⌉₊
  have hM_ge3 : 3 ≤ M := by
    have h1 : (2 : ℝ) < (M : ℝ) := hrlog_ge2.trans_le (Nat.le_ceil _)
    have h2 : 2 < M := by exact_mod_cast h1
    omega
  let p := M / 2
  have hp_pos : 0 < p := by omega
  have h4p_le : 4 * p ≤ 2 * M := by omega
  have hD' : IsKWiseSmallBias (4 * p) η D := fun S hS hS4 ↦ hD S hS (hS4.trans h4p_le)
  have hp_ge : (r : ℝ) * Real.log N / 3 ≤ (p : ℝ) := by
    have h1 : (r : ℝ) * Real.log N ≤ (M : ℝ) := Nat.le_ceil _
    have h2 : (M : ℝ) ≤ 3 * (p : ℝ) := by exact_mod_cast (show M ≤ 3 * p by omega)
    linarith only [h1, h2]
  have hp_le : (p : ℝ) ≤ (r : ℝ) * Real.log N := by
    have hM_lt : (M : ℝ) < (r : ℝ) * Real.log N + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2pR : 2 * (p : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 2 * p ≤ M by omega)
    linarith only [hM_lt, h2pR, hrlog_ge2]
  have hm_pos : 0 < m := by
    have hc_pos : 0 < cRefute ^ k := by rw [cRefute_eq]; positivity
    have hpos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm_ge
    exact_mod_cast hpos
  have hc_ge : (32 : ℝ) * 256 * 4096 * (k : ℝ) * (288 : ℝ) ^ k * Real.exp 306 ≤ cRefute ^ k := by
    have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
    have h288_le : (288 : ℝ) ^ k ≤ (512 : ℝ) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hexp306 : Real.exp 306 ≤ (2 : ℝ) ^ (500 : ℕ) := by
      have he : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
      have h35 : (3 : ℝ) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (8 : ℕ) := by norm_num
      have h305 : (3 : ℝ) ^ (305 : ℕ) ≤ (2 : ℝ) ^ (488 : ℕ) := by
        calc (3 : ℝ) ^ (305 : ℕ) = ((3 : ℝ) ^ (5 : ℕ)) ^ (61 : ℕ) := by rw [← pow_mul]
          _ ≤ ((2 : ℝ) ^ (8 : ℕ)) ^ (61 : ℕ) := pow_le_pow_left₀ (by norm_num) h35 61
          _ = (2 : ℝ) ^ (488 : ℕ) := by rw [← pow_mul]
      calc Real.exp 306 = Real.exp ((306 : ℕ) * (1 : ℝ)) := by norm_num
        _ = (Real.exp 1) ^ (306 : ℕ) := Real.exp_nat_mul 1 306
        _ ≤ (3 : ℝ) ^ (306 : ℕ) := pow_le_pow_left₀ (Real.exp_pos 1).le he 306
        _ = (3 : ℝ) ^ (305 : ℕ) * 3 := by rw [pow_succ]
        _ ≤ (2 : ℝ) ^ (488 : ℕ) * (2 : ℝ) ^ (12 : ℕ) :=
            mul_le_mul h305 (by norm_num) (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ (500 : ℕ) := by rw [← pow_add]
    have hpow_comb : (32 : ℝ) * 256 * 4096 * (2 : ℝ) ^ k * (512 : ℝ) ^ k * (2 : ℝ) ^ (500 : ℕ) ≤
        cRefute ^ k := by
      rw [cRefute_eq]
      rw [show (32 : ℝ) * 256 * 4096 = (2 : ℝ) ^ (25 : ℕ) by norm_num,
        show (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) by norm_num, ← pow_mul, ← pow_mul]
      have hlhs : (2 : ℝ) ^ (25 : ℕ) * (2 : ℝ) ^ k * (2 : ℝ) ^ (9 * k) * (2 : ℝ) ^ (500 : ℕ) =
          (2 : ℝ) ^ (525 + 10 * k) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      rw [hlhs]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc (32 : ℝ) * 256 * 4096 * (k : ℝ) * (288 : ℝ) ^ k * Real.exp 306
        ≤ (32 : ℝ) * 256 * 4096 * (2 : ℝ) ^ k * (512 : ℝ) ^ k * (2 : ℝ) ^ (500 : ℕ) := by gcongr
      _ ≤ cRefute ^ k := hpow_comb
  have hnum_le : 32 * (p : ℝ) * (256 * (288 : ℝ) ^ k) * (k : ℝ) *
      ((N : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4) ≤ Real.exp (-306) * (m : ℝ) := by
    have hsplit_nr : (r : ℝ) * ((N : ℝ) / r) ^ ((k : ℝ) / 2) =
        (N : ℝ) * ((N : ℝ) / r) ^ ((k : ℝ) / 2 - 1) := by
      have h1 : ((N : ℝ) / r) ^ ((k : ℝ) / 2) =
          ((N : ℝ) / r) ^ ((k : ℝ) / 2 - 1) * ((N : ℝ) / r) := by
        calc ((N : ℝ) / r) ^ ((k : ℝ) / 2)
            = ((N : ℝ) / r) ^ (((k : ℝ) / 2 - 1) + 1) := by congr 1; ring
          _ = ((N : ℝ) / r) ^ ((k : ℝ) / 2 - 1) * ((N : ℝ) / r) ^ (1 : ℝ) :=
              Real.rpow_add (by positivity) _ _
          _ = ((N : ℝ) / r) ^ ((k : ℝ) / 2 - 1) * ((N : ℝ) / r) := by rw [Real.rpow_one]
      rw [h1]
      have hcancel : (r : ℝ) * ((N : ℝ) / r) = (N : ℝ) := mul_div_cancel₀ _ hr_pos.ne'
      calc (r : ℝ) * (((N : ℝ) / r) ^ ((k : ℝ) / 2 - 1) * ((N : ℝ) / r))
          = ((r : ℝ) * ((N : ℝ) / r)) * ((N : ℝ) / r) ^ ((k : ℝ) / 2 - 1) := by ring
        _ = (N : ℝ) * ((N : ℝ) / r) ^ ((k : ℝ) / 2 - 1) := by rw [hcancel]
    have hbound1 : 32 * (p : ℝ) * (256 * (288 : ℝ) ^ k) * (k : ℝ) *
        ((N : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4) * Real.exp 306 ≤ (m : ℝ) := by
      calc _ ≤ 32 * ((r : ℝ) * Real.log N) * (256 * (288 : ℝ) ^ k) * (k : ℝ) *
              ((N : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4) * Real.exp 306 := by gcongr
        _ = ((32 : ℝ) * 256 * 4096 * (k : ℝ) * (288 : ℝ) ^ k * Real.exp 306) *
              ((r : ℝ) * ((N : ℝ) / r) ^ ((k : ℝ) / 2)) * Real.log N / ε ^ 4 := by ring
        _ = ((32 : ℝ) * 256 * 4096 * (k : ℝ) * (288 : ℝ) ^ k * Real.exp 306) *
              ((N : ℝ) * ((N : ℝ) / r) ^ ((k : ℝ) / 2 - 1)) * Real.log N / ε ^ 4 := by
              rw [hsplit_nr]
        _ ≤ cRefute ^ k * ((N : ℝ) * ((N : ℝ) / r) ^ ((k : ℝ) / 2 - 1)) * Real.log N / ε ^ 4 := by
              gcongr
        _ = cRefute ^ k * (N : ℝ) * Real.log N * ((N : ℝ) / r) ^ ((k : ℝ) / 2 - 1) / ε ^ 4 := by
              ring
        _ ≤ (m : ℝ) := hm_ge
    rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos 306)]
    exact hbound1
  have hm_ratio : 32 * (p : ℝ) * (256 * (288 : ℝ) ^ k) * (k : ℝ) *
      ((N : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4) ≤ (m : ℝ) :=
    hnum_le.trans (mul_le_of_le_one_left (Nat.cast_nonneg _)
      (Real.exp_le_one_iff.mpr (by norm_num)))
  have hm_left : (N : ℝ) * (2 * ((max 2 ⌈64 / ε ^ 2⌉₊ : ℕ) : ℝ) *
      ((N : ℝ) / r) ^ ((k : ℝ) / 2 - 1)) ≤ (ε / 8) * (m : ℝ) := by
    have hτb_le : ((max 2 ⌈64 / ε ^ 2⌉₊ : ℕ) : ℝ) ≤ 65 / ε ^ 2 := by
      rw [Nat.cast_max, Nat.cast_ofNat]
      refine max_le ?_ ?_
      · have : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
        rw [le_div_iff₀ (by positivity)]
        nlinarith only [this]
      · have hc := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 64 / ε ^ 2 by positivity)).le
        have h1 : (1 : ℝ) ≤ 1 / ε ^ 2 := by
          rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ hε.le hε1
        have h65 : 64 / ε ^ 2 + 1 / ε ^ 2 = 65 / ε ^ 2 := by ring
        linarith only [hc, h1, h65]
    have hε43 : ε ^ 4 ≤ ε ^ 3 := by
      have hmul : ε ^ 4 = ε * ε ^ 3 := by ring
      nlinarith only [hmul, hε, hε1, pow_nonneg hε.le 3]
    have h1040 : (1040 : ℝ) ≤ cRefute ^ k * Real.log N := by
      have hc1 : (2 : ℝ) ^ (200 : ℕ) ≤ cRefute ^ k := by
        rw [cRefute_eq]; exact le_self_pow₀ (by norm_num) (by omega)
      nlinarith only [hc1, hlog_ge]
    calc (N : ℝ) * (2 * ((max 2 ⌈64 / ε ^ 2⌉₊ : ℕ) : ℝ) * ((N : ℝ) / r) ^ ((k : ℝ) / 2 - 1))
        ≤ (N : ℝ) * (2 * (65 / ε ^ 2) * ((N : ℝ) / r) ^ ((k : ℝ) / 2 - 1)) := by gcongr
      _ = (ε / 8) * (1040 * (N : ℝ) * ((N : ℝ) / r) ^ ((k : ℝ) / 2 - 1) / ε ^ 3) := by
          field_simp; ring
      _ ≤ (ε / 8) * (1040 * (N : ℝ) * ((N : ℝ) / r) ^ ((k : ℝ) / 2 - 1) / ε ^ 4) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hε43
      _ ≤ (ε / 8) * (cRefute ^ k * Real.log N * (N : ℝ) *
            ((N : ℝ) / r) ^ ((k : ℝ) / 2 - 1) / ε ^ 4) := by gcongr
      _ = (ε / 8) * (cRefute ^ k * (N : ℝ) * Real.log N *
            ((N : ℝ) / r) ^ ((k : ℝ) / 2 - 1) / ε ^ 4) := by ring
      _ ≤ (ε / 8) * (m : ℝ) := by gcongr
  obtain ⟨cert, hsound, hfail⟩ := oddKikuchi_refute_flexible hm_pos hk3 (by omega) (by omega)
    (by omega) hp_pos hε hε1 hη hm_left hm_ratio hD' ψ
  refine ⟨cert, hsound, ?_⟩
  have h2N_ch : ((2 * N).choose r : ℝ) ≤ (2 * (N : ℝ)) ^ r := by
    simpa using choose_le_pow_real (2 * N) r
  have hterm1 : ((2 * N).choose r : ℝ) *
      ((32 * (p : ℝ) * (256 * (288 : ℝ) ^ k) * (k : ℝ) *
        ((N : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4)) / (m : ℝ)) ^ p ≤
      1 / (N : ℝ) ^ (100 * r) := by
    have hdiv_le : (32 * (p : ℝ) * (256 * (288 : ℝ) ^ k) * (k : ℝ) *
        ((N : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4)) / (m : ℝ) ≤ Real.exp (-306) := by
      rw [div_le_iff₀ (by exact_mod_cast hm_pos)]; exact hnum_le
    have h2N_le : (2 * (N : ℝ)) ^ r ≤ (N : ℝ) ^ (2 * r) := by
      have h2N : 2 * (N : ℝ) ≤ (N : ℝ) ^ 2 := by
        have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
        nlinarith only [hN2]
      calc (2 * (N : ℝ)) ^ r ≤ ((N : ℝ) ^ 2) ^ r := pow_le_pow_left₀ (by positivity) h2N r
        _ = (N : ℝ) ^ (2 * r) := (pow_mul _ 2 r).symm
    have hexp_p : Real.exp (-306) ^ p ≤ (N : ℝ) ^ (-(102 * (r : ℝ))) := by
      rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hN_pos]
      apply Real.exp_le_exp.mpr
      nlinarith only [hp_ge]
    calc ((2 * N).choose r : ℝ) * _ ^ p
        ≤ (N : ℝ) ^ (2 * r) * (Real.exp (-306)) ^ p :=
          mul_le_mul (h2N_ch.trans h2N_le) (pow_le_pow_left₀ (by positivity) hdiv_le p)
            (by positivity) (by positivity)
      _ ≤ (N : ℝ) ^ (2 * r) * (N : ℝ) ^ (-(102 * (r : ℝ))) := by gcongr
      _ = (N : ℝ) ^ ((2 * r : ℝ) + -(102 * (r : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hN_pos]; push_cast; rfl
      _ = (N : ℝ) ^ (-((100 * r : ℕ) : ℝ)) := by congr 1; push_cast; ring
      _ = 1 / (N : ℝ) ^ (100 * r) := by rw [Real.rpow_neg hN_pos.le, one_div, Real.rpow_natCast]
  have hterm2 : η * ((2 * N).choose r : ℝ) / (ε ^ 2 / 64) ^ (2 * p) ≤
      1 / (N : ℝ) ^ (100 * r) := by
    have hcε_le1 : cAlmost * ε ≤ 1 := by
      rw [cAlmost_eq]
      have h1 : Real.exp (-2000) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have h2 : 0 ≤ Real.exp (-2000) := (Real.exp_pos _).le
      nlinarith only [hε, hε1, h1, h2]
    have hη_4p : η ≤ (N : ℝ) ^ (-(r : ℤ)) * (cAlmost * ε) ^ (4 * p) :=
      hη_le.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by rw [cAlmost_eq]; positivity) hcε_le1 h4p_le) (by positivity))
    have h1 : η * ((2 * N).choose r : ℝ) ≤ (2 : ℝ) ^ r * (cAlmost * ε) ^ (4 * p) := by
      have hinv : (N : ℝ) ^ (-(r : ℤ)) * (N : ℝ) ^ r = 1 := by
        rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
      calc η * ((2 * N).choose r : ℝ)
          ≤ ((N : ℝ) ^ (-(r : ℤ)) * (cAlmost * ε) ^ (4 * p)) * ((2 : ℝ) ^ r * (N : ℝ) ^ r) := by
            rw [← mul_pow]
            exact mul_le_mul hη_4p h2N_ch (Nat.cast_nonneg _) (by rw [cAlmost_eq]; positivity)
        _ = ((N : ℝ) ^ (-(r : ℤ)) * (N : ℝ) ^ r) * (2 : ℝ) ^ r * (cAlmost * ε) ^ (4 * p) := by ring
        _ = (2 : ℝ) ^ r * (cAlmost * ε) ^ (4 * p) := by rw [hinv, one_mul]
    have hden : (ε ^ 2 / 64) ^ (2 * p) = (ε / 8) ^ (4 * p) := by
      rw [show ε ^ 2 / 64 = (ε / 8) ^ 2 by ring, ← pow_mul]
      congr 1; omega
    have hquot : (cAlmost * ε) ^ (4 * p) / (ε / 8) ^ (4 * p) = (8 * cAlmost) ^ (4 * p) := by
      rw [← div_pow]; congr 1; field_simp
    have h8c : 8 * cAlmost ≤ Real.exp (-1000) := by
      rw [cAlmost_eq]
      rw [show (-1000 : ℝ) = 1000 + (-2000) by norm_num, Real.exp_add]
      have h8e : (8 : ℝ) ≤ Real.exp 1000 := by linarith only [Real.add_one_le_exp (1000 : ℝ)]
      have hexp_pos := Real.exp_pos (-2000)
      nlinarith only [h8e, hexp_pos]
    have h2r_le : (2 : ℝ) ^ r ≤ (N : ℝ) ^ r :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hN) r
    have h4p_ge : (r : ℝ) * Real.log N ≤ ((4 * p : ℕ) : ℝ) := by
      push_cast; linarith only [hp_ge, hrlog_ge2]
    have hexp_4p : (Real.exp (-1000)) ^ (4 * p) ≤ (N : ℝ) ^ (-(1000 * (r : ℝ))) := by
      rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hN_pos]
      apply Real.exp_le_exp.mpr
      nlinarith only [h4p_ge]
    calc η * ((2 * N).choose r : ℝ) / (ε ^ 2 / 64) ^ (2 * p)
        ≤ (2 : ℝ) ^ r * (cAlmost * ε) ^ (4 * p) / (ε / 8) ^ (4 * p) := by rw [hden]; gcongr
      _ = (2 : ℝ) ^ r * (8 * cAlmost) ^ (4 * p) := by rw [mul_div_assoc, hquot]
      _ ≤ (N : ℝ) ^ r * (Real.exp (-1000)) ^ (4 * p) :=
          mul_le_mul h2r_le (pow_le_pow_left₀ (by rw [cAlmost_eq]; positivity) h8c _)
            (by rw [cAlmost_eq]; positivity) (by positivity)
      _ ≤ (N : ℝ) ^ r * (N : ℝ) ^ (-(1000 * (r : ℝ))) := by gcongr
      _ = (N : ℝ) ^ ((r : ℝ) + -(1000 * (r : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hN_pos]
      _ ≤ (N : ℝ) ^ (-((100 * r : ℕ) : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega))
          push_cast; linarith only [hr_pos]
      _ = 1 / (N : ℝ) ^ (100 * r) := by rw [Real.rpow_neg hN_pos.le, one_div, Real.rpow_natCast]
  have hk_le_N : ((k - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show k - 1 ≤ N by omega)
  have hN_pow : (N : ℝ) * (2 / (N : ℝ) ^ (100 * r)) ≤ 2 / (N : ℝ) ^ (98 * r) := by
    have h1 : (N : ℝ) ≤ (N : ℝ) ^ (2 * r) := by
      calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (N : ℝ) ^ (2 * r) := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ N by omega))
            (by omega)
    have hsplit : (N : ℝ) ^ (100 * r) = (N : ℝ) ^ (2 * r) * (N : ℝ) ^ (98 * r) := by
      rw [← pow_add]; congr 1; omega
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), hsplit]
    have hpos : 0 < 2 * (N : ℝ) ^ (98 * r) := by positivity
    nlinarith only [h1, hpos]
  calc (D.toOuterMeasure {b | ¬cert b}).toReal
      ≤ ((k - 1 : ℕ) : ℝ) * (1 / (N : ℝ) ^ (100 * r) + 1 / (N : ℝ) ^ (100 * r)) :=
        hfail.trans (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (Nat.cast_nonneg _))
    _ = ((k - 1 : ℕ) : ℝ) * (2 / (N : ℝ) ^ (100 * r)) := by ring
    _ ≤ (N : ℝ) * (2 / (N : ℝ) ^ (100 * r)) := mul_le_mul_of_nonneg_right hk_le_N (by positivity)
    _ ≤ 2 / (N : ℝ) ^ (98 * r) := hN_pow

/-- Unified refutation for ALL arities `s ≤ r` (including `s = 0` and `s = 1`, when edges avoid
`⟨N - 1, _⟩`) retaining `2 / N ^ (98 * r)` failure-probability decay. -/
theorem refute_any_arity_r_decay {s N m r : ℕ} (hN : 2 ≤ N) (hr2 : 2 ≤ r) (hsr : s ≤ r)
    (hrN : 8 * r ≤ N) (hm : 0 < m) {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 ≤ η)
    (hm_ge : cRefute ^ (max 3 s) * (N : ℝ) * Real.log N *
      ((N : ℝ) / r) ^ (max (0 : ℝ) ((s : ℝ) / 2 - 1)) / ε ^ 4 ≤ m)
    (hη_le : η ≤ (N : ℝ) ^ (-(r : ℤ)) * (cAlmost * ε) ^ (2 * ⌈(r : ℝ) * Real.log N⌉₊))
    {D : PMF (Fin m → Bool)} (hD : IsKWiseSmallBias (2 * ⌈(r : ℝ) * Real.log N⌉₊) η D)
    (ψ : WeightedKXORScheme s N m)
    (havoid1 : s = 1 → ∀ c, (⟨N - 1, by omega⟩ : Fin N) ∉ ψ.hypergraph.edges c) :
    ∃ cert : (Fin m → Bool) → Prop,
      (∀ b, cert b → ψ.val b ≤ ε) ∧
      (D.toOuterMeasure {b | ¬cert b}).toReal ≤ 2 / (N : ℝ) ^ (98 * r) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hNr_ge1 : (1 : ℝ) ≤ (N : ℝ) / r :=
    (one_le_div (by exact_mod_cast (show 0 < r by omega))).mpr
      (by exact_mod_cast (show r ≤ N by omega))
  have hη_even : η ≤ (N : ℝ) ^ (-(r : ℤ)) *
      (Real.exp (-51) * ε) ^ (2 * ⌈(r : ℝ) * Real.log N⌉₊) := by
    have hc_le : cAlmost ≤ Real.exp (-51) := by
      rw [cAlmost_eq]; exact Real.exp_le_exp.mpr (by norm_num)
    exact hη_le.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by rw [cAlmost_eq]; positivity) (by gcongr) _) (by positivity))
  have h100_le : 100 * Real.exp 102 ≤ cRefute ^ (max 3 s) := by
    have he : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    have hexp : Real.exp 102 ≤ (3 : ℝ) ^ (102 : ℕ) := by
      calc Real.exp 102 = Real.exp ((102 : ℕ) * (1 : ℝ)) := by norm_num
        _ = (Real.exp 1) ^ (102 : ℕ) := Real.exp_nat_mul 1 102
        _ ≤ (3 : ℝ) ^ (102 : ℕ) := pow_le_pow_left₀ (Real.exp_pos 1).le he 102
    have h35 : (3 : ℝ) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (8 : ℕ) := by norm_num
    have h100 : (3 : ℝ) ^ (100 : ℕ) ≤ (2 : ℝ) ^ (160 : ℕ) := by
      calc (3 : ℝ) ^ (100 : ℕ) = ((3 : ℝ) ^ (5 : ℕ)) ^ (20 : ℕ) := by rw [← pow_mul]
        _ ≤ ((2 : ℝ) ^ (8 : ℕ)) ^ (20 : ℕ) := pow_le_pow_left₀ (by norm_num) h35 20
        _ = (2 : ℝ) ^ (160 : ℕ) := by rw [← pow_mul]
    have h200 : (100 : ℝ) * (3 : ℝ) ^ (102 : ℕ) ≤ (2 : ℝ) ^ (200 : ℕ) := by
      calc (100 : ℝ) * (3 : ℝ) ^ (102 : ℕ)
          = (3 : ℝ) ^ (100 : ℕ) * (100 * 9) := by
            rw [show (102 : ℕ) = 100 + 2 by rfl, pow_add]; ring
        _ ≤ (2 : ℝ) ^ (160 : ℕ) * (2 : ℝ) ^ (40 : ℕ) :=
            mul_le_mul h100 (by norm_num) (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ (200 : ℕ) := by rw [← pow_add]
    have hc : (2 : ℝ) ^ (200 : ℕ) ≤ cRefute ^ (max 3 s) := by
      rw [cRefute_eq]; exact le_self_pow₀ (by norm_num) (by omega)
    nlinarith only [hexp, h200, hc]
  have hε24 : ε ^ 4 ≤ ε ^ 2 := by
    have h2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
    have hmul : ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
    nlinarith only [hmul, h2, sq_nonneg ε]
  have h98 : 2 / (N : ℝ) ^ (100 * r) ≤ 2 / (N : ℝ) ^ (98 * r) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ N by omega)) (by omega)
  have hc_nn : 0 ≤ cRefute ^ (max 3 s) := by rw [cRefute_eq]; positivity
  by_cases hs0 : s = 0
  · subst hs0
    have hm_two : 100 * Real.exp 102 * (N : ℝ) * Real.log N *
        ((N : ℝ) / (r : ℝ)) ^ (1 - 1) / ε ^ 2 ≤ m := by
      have hrpow_ge1 : (1 : ℝ) ≤ ((N : ℝ) / r) ^ (max (0 : ℝ) ((0 : ℕ) / 2 - 1)) :=
        Real.one_le_rpow hNr_ge1 (le_max_left _ _)
      calc 100 * Real.exp 102 * (N : ℝ) * Real.log N * ((N : ℝ) / (r : ℝ)) ^ (1 - 1) / ε ^ 2
          = 100 * Real.exp 102 * (N : ℝ) * Real.log N * 1 / ε ^ 2 := by simp
        _ ≤ cRefute ^ (max 3 0) * (N : ℝ) * Real.log N *
              ((N : ℝ) / r) ^ (max (0 : ℝ) (((0 : ℕ) : ℝ) / 2 - 1)) / ε ^ 2 := by gcongr
        _ ≤ cRefute ^ (max 3 0) * (N : ℝ) * Real.log N *
              ((N : ℝ) / r) ^ (max (0 : ℝ) (((0 : ℕ) : ℝ) / 2 - 1)) / ε ^ 4 :=
            div_le_div_of_nonneg_left (by rw [cRefute_eq]; positivity) (by positivity) hε24
        _ ≤ m := hm_ge
    obtain ⟨cert, hsound, hfail⟩ := refute_even_r_decay (q := 1) le_rfl (by omega) hrN hN hm hε hε1
      hη hD (embedZeroXORToTwo hN ψ) hm_two hη_even
    exact ⟨cert, fun b hb ↦ (val_le_embedZeroXORToTwo hN ψ b).trans (hsound b hb), hfail.trans h98⟩
  · by_cases hs1 : s = 1
    · subst hs1
      have hm_two : 100 * Real.exp 102 * (N : ℝ) * Real.log N *
          ((N : ℝ) / (r : ℝ)) ^ (1 - 1) / ε ^ 2 ≤ m := by
        have hrpow_ge1 : (1 : ℝ) ≤ ((N : ℝ) / r) ^ (max (0 : ℝ) (((1 : ℕ) : ℝ) / 2 - 1)) :=
          Real.one_le_rpow hNr_ge1 (le_max_left _ _)
        calc 100 * Real.exp 102 * (N : ℝ) * Real.log N * ((N : ℝ) / (r : ℝ)) ^ (1 - 1) / ε ^ 2
            = 100 * Real.exp 102 * (N : ℝ) * Real.log N * 1 / ε ^ 2 := by simp
          _ ≤ cRefute ^ (max 3 1) * (N : ℝ) * Real.log N *
                ((N : ℝ) / r) ^ (max (0 : ℝ) (((1 : ℕ) : ℝ) / 2 - 1)) / ε ^ 2 := by gcongr
          _ ≤ cRefute ^ (max 3 1) * (N : ℝ) * Real.log N *
                ((N : ℝ) / r) ^ (max (0 : ℝ) (((1 : ℕ) : ℝ) / 2 - 1)) / ε ^ 4 :=
              div_le_div_of_nonneg_left (by rw [cRefute_eq]; positivity) (by positivity) hε24
          _ ≤ m := hm_ge
      obtain ⟨cert, hsound, hfail⟩ := refute_even_r_decay (q := 1) le_rfl (by omega) hrN hN hm hε
        hε1 hη hD (embedOneXORToTwo hN ψ (havoid1 rfl)) hm_two hη_even
      exact ⟨cert, fun b hb ↦ (val_le_embedOneXORToTwo hN ψ (havoid1 rfl) b).trans (hsound b hb),
        hfail.trans h98⟩
    · by_cases heven : Even s
      · obtain ⟨q, hsq⟩ := heven
        have hsq2 : s = 2 * q := by omega
        subst hsq2
        have hq1 : 1 ≤ q := by omega
        have hexp_eq : max (0 : ℝ) (((2 * q : ℕ) : ℝ) / 2 - 1) = ((q - 1 : ℕ) : ℝ) := by
          have h1 : (((2 * q : ℕ) : ℝ) / 2 - 1) = ((q - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub hq1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
          rw [h1, max_eq_right (Nat.cast_nonneg _)]
        have hm_even : 100 * Real.exp 102 * (N : ℝ) * Real.log N *
            ((N : ℝ) / (r : ℝ)) ^ (q - 1) / ε ^ 2 ≤ m := by
          rw [hexp_eq, Real.rpow_natCast] at hm_ge
          calc 100 * Real.exp 102 * (N : ℝ) * Real.log N * ((N : ℝ) / (r : ℝ)) ^ (q - 1) / ε ^ 2
              ≤ cRefute ^ (max 3 (2 * q)) * (N : ℝ) * Real.log N *
                  ((N : ℝ) / (r : ℝ)) ^ (q - 1) / ε ^ 2 := by gcongr
            _ ≤ cRefute ^ (max 3 (2 * q)) * (N : ℝ) * Real.log N *
                  ((N : ℝ) / (r : ℝ)) ^ (q - 1) / ε ^ 4 :=
                div_le_div_of_nonneg_left (by rw [cRefute_eq]; positivity) (by positivity) hε24
            _ ≤ m := hm_ge
        obtain ⟨cert, hsound, hfail⟩ :=
          refute_even_r_decay hq1 hsr hrN hN hm hε hε1 hη hD ψ hm_even hη_even
        exact ⟨cert, hsound, hfail.trans h98⟩
      · have hs3 : 3 ≤ s := by
          by_contra hlt
          have : s = 2 := by omega
          exact heven ⟨1, by omega⟩
        have hmax3 : max 3 s = s := max_eq_right hs3
        have hmax0 : max (0 : ℝ) ((s : ℝ) / 2 - 1) = (s : ℝ) / 2 - 1 := by
          apply max_eq_right
          have hs3R : (3 : ℝ) ≤ s := by exact_mod_cast hs3
          linarith only [hs3R]
        rw [hmax3, hmax0] at hm_ge
        exact refute_odd_r_decay hN hs3 hsr hrN hε hε1 hη hm_ge hη_le hD ψ

end Papers.arxiv_2507_22265
