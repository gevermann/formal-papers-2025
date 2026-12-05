module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexej Schelle, "Secure Text Mail
   Encryption with Generative Adversarial Networks", arXiv:2504.07140,
   https://arxiv.org/abs/2504.07140, DOI: https://doi.org/10.32604/jihpp.2025.067510. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07140.Defs
public import Cslib.Computability.Circuit.Boolean.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary Encoding, Logical Gates, and Reversible `NOT`-Gate Circuits (`arXiv:2504.07140`)

Proves the structural properties of Section II (Eq. (1), Eq. (4), Table I) and Section III of
Alexej Schelle, *"Secure Text Mail Encryption with Generative Adversarial Networks"*
(`arXiv:2504.07140`, `main.tex`):

## Main results

- `Papers.arxiv_2504_07140.standardBinaryEquiv`: canonical bijection
  `(Fin N → ZMod 2) ≃ Fin (2 ^ N)`.
- `Papers.arxiv_2504_07140.binaryValue_even`, `binaryValue_injective`, `range_binaryValue`,
  `complexKeyMap_injective`: injectivity, exact range `{n | Even n ∧ n < 2 ^ (N + 1)}`, and
  guaranteed evenness of the 1-indexed Eq. (1) binary map $m : \mathbb{Z}_2^N \times
  \mathbb{Z}_2^N \to \mathbb{C}$ (`main.tex:88-92`).
- `Papers.arxiv_2504_07140.tableI_and`, `tableI_or`, `tableI_nor`, `tableI_xor`,
  `tableI_notPair`: exact verification of all four rows of Table I (`main.tex:138-153`), together
  with equivalence to `Cslib.Circuits.Boolean.interpretation`.
- `Papers.arxiv_2504_07140.not_injective_of_binaryGate`, `gateAnd_not_injective`,
  `gateOr_not_injective`, `gateNor_not_injective`, `gateXor_not_injective`,
  `not_injective_of_bitReduction`, `gateNotPair_bijective`: irreversibility of 2-to-1 and
  width-reducing gates vs. bijectivity of pairwise `NOT` (`main.tex:96-99, 152, 212-216`), plus
  sharpness for fixed-operand `XOR` and `CNOT`.
- `Papers.arxiv_2504_07140.evalNotCircuit_bijective`, `evalNotCircuit_append`,
  `evalNotCircuit_comm`, `existsUnique_dynamicKey_zero_deviation`,
  `unique_key_recovery_iff_bijective`, `ncard_range_evalNotCircuit`: algebraic structure, unique
  zero-deviation convergence (`main.tex:107, 185-186`), and exact cardinality $2^N$ of the set of
  realizable $N$-bit `NOT`-gate circuit transformations independent of gate count $L$.
-/

public section

namespace Papers.arxiv_2504_07140

/-! ### Equation (1): Binary Decoding and Complex Key Encoding -/

/-- Every coordinate of `x : Fin N → ZMod 2` has canonical natural value strictly less than `2`. -/
private lemma zmod2_val_lt (a : ZMod 2) : a.val < 2 :=
  ZMod.val_lt a

/-- The 0-indexed binary value of any $N$-bit vector is strictly less than $2^N$. -/
theorem standardBinaryValue_lt {N : ℕ} (x : Fin N → ZMod 2) :
    standardBinaryValue x < 2 ^ N := by
  induction N with
  | zero =>
    rw [standardBinaryValue_finZero]
    norm_num
  | succ N ih =>
    rw [standardBinaryValue_succ]
    have h0 : (x 0).val < 2 := zmod2_val_lt (x 0)
    have htail : standardBinaryValue (fun j : Fin N ↦ x j.succ) < 2 ^ N :=
      ih (fun j ↦ x j.succ)
    rw [pow_succ']
    omega

/-- The 0-indexed binary decoding is injective on $\mathbb{Z}_2^N$. -/
theorem standardBinaryValue_injective (N : ℕ) :
    Function.Injective (standardBinaryValue (N := N)) := by
  induction N with
  | zero =>
    intro x y _
    exact Subsingleton.elim x y
  | succ N ih =>
    intro x y hxy
    rw [standardBinaryValue_succ, standardBinaryValue_succ] at hxy
    have hx0 : (x 0).val < 2 := zmod2_val_lt (x 0)
    have hy0 : (y 0).val < 2 := zmod2_val_lt (y 0)
    have h0val : (x 0).val = (y 0).val := by omega
    have h0 : x 0 = y 0 := ZMod.val_injective 2 h0val
    have htailval :
        standardBinaryValue (fun j : Fin N ↦ x j.succ) =
          standardBinaryValue (fun j : Fin N ↦ y j.succ) := by
      omega
    have htail : (fun j : Fin N ↦ x j.succ) = (fun j : Fin N ↦ y j.succ) := ih htailval
    ext i
    refine Fin.cases h0 (fun j ↦ congrFun htail j) i

/-- Canonical bijection between $N$-bit vectors $\mathbb{Z}_2^N$ and `Fin (2 ^ N)` via
0-indexed binary expansion. -/
noncomputable def standardBinaryEquiv (N : ℕ) : (Fin N → ZMod 2) ≃ Fin (2 ^ N) :=
  Equiv.ofBijective (fun x ↦ ⟨standardBinaryValue x, standardBinaryValue_lt x⟩) <| by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
    · intro x y h
      exact standardBinaryValue_injective N (congrArg Fin.val h)
    · simp

/-- Underlying natural number of `standardBinaryEquiv N x` is `standardBinaryValue x`. -/
@[simp]
theorem standardBinaryEquiv_val (N : ℕ) (x : Fin N → ZMod 2) :
    (standardBinaryEquiv N x).val = standardBinaryValue x := by
  simp [standardBinaryEquiv]

/-- The 1-indexed Eq. (1) binary value $\sum_{j=1}^N a_j 2^j$ is always even (`main.tex:89`). -/
theorem binaryValue_even {N : ℕ} (x : Fin N → ZMod 2) :
    Even (binaryValue x) := by
  refine ⟨standardBinaryValue x, ?_⟩
  rw [binaryValue_eq_two_mul, two_mul]

/-- The 1-indexed Eq. (1) binary value satisfies `binaryValue x < 2 ^ (N + 1)`. -/
theorem binaryValue_lt {N : ℕ} (x : Fin N → ZMod 2) :
    binaryValue x < 2 ^ (N + 1) := by
  rw [binaryValue_eq_two_mul, pow_succ']
  have h := standardBinaryValue_lt x
  omega

/-- Sharp upper bound `binaryValue x + 2 ≤ 2 ^ (N + 1)` for every $N$-bit vector. -/
theorem binaryValue_add_two_le {N : ℕ} (x : Fin N → ZMod 2) :
    binaryValue x + 2 ≤ 2 ^ (N + 1) := by
  rw [binaryValue_eq_two_mul, pow_succ']
  have h := standardBinaryValue_lt x
  omega

/-- Maximum 0-indexed binary value: the all-ones vector encodes `2 ^ N - 1`. -/
theorem standardBinaryValue_ones (N : ℕ) :
    standardBinaryValue (fun _ : Fin N ↦ (1 : ZMod 2)) = 2 ^ N - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [standardBinaryValue_succ, ih]
    have h1 : ((1 : ZMod 2)).val = 1 := by decide
    have hp : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    rw [h1, pow_succ']
    omega

/-- Maximum 1-indexed Eq. (1) binary value: the all-ones vector encodes `2 ^ (N + 1) - 2`. -/
theorem binaryValue_ones (N : ℕ) :
    binaryValue (fun _ : Fin N ↦ (1 : ZMod 2)) = 2 ^ (N + 1) - 2 := by
  rw [binaryValue_eq_two_mul, standardBinaryValue_ones, pow_succ']
  have hp : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  omega

/-- The 1-indexed Eq. (1) binary decoding is injective on $\mathbb{Z}_2^N$. -/
theorem binaryValue_injective (N : ℕ) :
    Function.Injective (binaryValue (N := N)) := by
  intro x y h
  rw [binaryValue_eq_two_mul, binaryValue_eq_two_mul] at h
  exact standardBinaryValue_injective N (by omega)

/-- Exact image of `binaryValue` on $\mathbb{Z}_2^N$: all even naturals below `2 ^ (N + 1)`. -/
theorem range_binaryValue (N : ℕ) :
    Set.range (binaryValue (N := N)) = {n : ℕ | Even n ∧ n < 2 ^ (N + 1)} := by
  ext n
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨binaryValue_even x, binaryValue_lt x⟩
  · rintro ⟨⟨k, rfl⟩, hlt⟩
    have hk : k < 2 ^ N := by
      rw [pow_succ'] at hlt
      omega
    refine ⟨(standardBinaryEquiv N).symm ⟨k, hk⟩, ?_⟩
    rw [binaryValue_eq_two_mul]
    have hval : standardBinaryValue ((standardBinaryEquiv N).symm ⟨k, hk⟩) = k := by
      rw [← standardBinaryEquiv_val, Equiv.apply_symm_apply]
    rw [hval, two_mul]

/-- The complex encoding $m : \mathbb{Z}_2^N \times \mathbb{Z}_2^N \to \mathbb{C}$ of Eq. (1)
(`main.tex:88-92`) is injective. -/
theorem complexKeyMap_injective (N : ℕ) :
    Function.Injective (fun p : (Fin N → ZMod 2) × (Fin N → ZMod 2) ↦ complexKeyMap p.1 p.2) := by
  rintro ⟨G₁, R₁⟩ ⟨G₂, R₂⟩ h
  have hre : (binaryValue G₁ : ℝ) = (binaryValue G₂ : ℝ) := by
    simpa [complexKeyMap_re] using congrArg Complex.re h
  have him : (binaryValue R₁ : ℝ) = (binaryValue R₂ : ℝ) := by
    simpa [complexKeyMap_im] using congrArg Complex.im h
  exact Prod.ext (binaryValue_injective N (Nat.cast_injective hre))
    (binaryValue_injective N (Nat.cast_injective him))

/-! ### Table I Logical Gates, `Cslib` Boolean Bridge, and Irreversibility -/

/-- Exact Table I truth table for `AND` (`main.tex:142-147`). -/
theorem tableI_and :
    gateAnd 0 0 = 0 ∧ gateAnd 0 1 = 0 ∧ gateAnd 1 0 = 0 ∧ gateAnd 1 1 = 1 := by
  simp only [gateAnd_eq_mul]
  decide

/-- Exact Table I truth table for `OR` (`main.tex:142-147`). -/
theorem tableI_or :
    gateOr 0 0 = 0 ∧ gateOr 0 1 = 1 ∧ gateOr 1 0 = 1 ∧ gateOr 1 1 = 1 := by
  simp only [gateOr_eq]
  decide

/-- Exact Table I truth table for `NOR` (`main.tex:142-147`). -/
theorem tableI_nor :
    gateNor 0 0 = 1 ∧ gateNor 0 1 = 0 ∧ gateNor 1 0 = 0 ∧ gateNor 1 1 = 0 := by
  simp only [gateNor_eq]
  decide

/-- Exact Table I truth table for `XOR` (`main.tex:142-147`). -/
theorem tableI_xor :
    gateXor 0 0 = 0 ∧ gateXor 0 1 = 1 ∧ gateXor 1 0 = 1 ∧ gateXor 1 1 = 0 := by
  simp only [gateXor_eq_add]
  decide

/-- Exact Table I truth table for pairwise `NOT` (`main.tex:142-147`). -/
theorem tableI_notPair :
    gateNotPair (0, 0) = (1, 1) ∧ gateNotPair (0, 1) = (1, 0) ∧
      gateNotPair (1, 0) = (0, 1) ∧ gateNotPair (1, 1) = (0, 0) := by
  simp only [gateNotPair_eq]
  decide

/-- Canonical equivalence between $\mathbb{Z}_2$ and `Bool` (`0 ↦ false`, `1 ↦ true`). -/
def zmod2EquivBool : ZMod 2 ≃ Bool where
  toFun a := a == 1
  invFun b := if b then 1 else 0
  left_inv a := by fin_cases a <;> rfl
  right_inv b := by cases b <;> rfl

/-- `gateAnd` agrees with `Cslib.Circuits.Boolean.interpretation` on `.and`. -/
theorem zmod2EquivBool_gateAnd (a b : ZMod 2) :
    zmod2EquivBool (gateAnd a b) =
      Cslib.Circuits.Boolean.interpretation .and
        (fun k : Fin 2 ↦ if k = 0 then zmod2EquivBool a else zmod2EquivBool b) := by
  rw [gateAnd_eq_mul]
  fin_cases a <;> fin_cases b <;> rfl

/-- `gateOr` agrees with `Cslib.Circuits.Boolean.interpretation` on `.or`. -/
theorem zmod2EquivBool_gateOr (a b : ZMod 2) :
    zmod2EquivBool (gateOr a b) =
      Cslib.Circuits.Boolean.interpretation .or
        (fun k : Fin 2 ↦ if k = 0 then zmod2EquivBool a else zmod2EquivBool b) := by
  rw [gateOr_eq]
  fin_cases a <;> fin_cases b <;> rfl

/-- `wireNot` on coordinate `j` agrees with `Cslib.Circuits.Boolean.interpretation` on `.not`. -/
theorem zmod2EquivBool_wireNot {N : ℕ} (j : Fin N) (x : Fin N → ZMod 2) :
    zmod2EquivBool (wireNot j x j) =
      Cslib.Circuits.Boolean.interpretation .not (fun _ : Fin 1 ↦ zmod2EquivBool (x j)) := by
  rw [wireNot_apply_same]
  generalize x j = a
  fin_cases a <;> rfl

/-- By pigeonhole (`4 > 2`), no 2-to-1 Boolean gate $\mathbb{Z}_2 \times \mathbb{Z}_2 \to
\mathbb{Z}_2$ is injective. -/
theorem not_injective_of_binaryGate (g : ZMod 2 × ZMod 2 → ZMod 2) :
    ¬ Function.Injective g := by
  intro hinj
  have hle := Fintype.card_le_of_injective g hinj
  have hcard : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide
  have hcard2 : Fintype.card (ZMod 2) = 2 := by decide
  omega

/-- `AND` is irreversible (Table I, `main.tex:98, 152`). -/
theorem gateAnd_not_injective :
    ¬ Function.Injective (fun p : ZMod 2 × ZMod 2 ↦ gateAnd p.1 p.2) :=
  not_injective_of_binaryGate _

/-- `OR` is irreversible (Table I, `main.tex:98, 152`). -/
theorem gateOr_not_injective :
    ¬ Function.Injective (fun p : ZMod 2 × ZMod 2 ↦ gateOr p.1 p.2) :=
  not_injective_of_binaryGate _

/-- `NOR` is irreversible (Table I, `main.tex:98, 152`). -/
theorem gateNor_not_injective :
    ¬ Function.Injective (fun p : ZMod 2 × ZMod 2 ↦ gateNor p.1 p.2) :=
  not_injective_of_binaryGate _

/-- `XOR` viewed as a 2-to-1 gate is irreversible (Table I, `main.tex:98, 152`). -/
theorem gateXor_not_injective :
    ¬ Function.Injective (fun p : ZMod 2 × ZMod 2 ↦ gateXor p.1 p.2) :=
  not_injective_of_binaryGate _

/-- Pairwise `NOT` is an involution on $\mathbb{Z}_2 \times \mathbb{Z}_2$ (`main.tex:142-152`). -/
theorem gateNotPair_involutive : Function.Involutive gateNotPair := by
  rintro ⟨a, b⟩
  simp only [gateNotPair_eq]
  fin_cases a <;> fin_cases b <;> rfl

/-- Pairwise `NOT` is bijective (reversible; Table I, `main.tex:98, 152`). -/
theorem gateNotPair_bijective : Function.Bijective gateNotPair :=
  gateNotPair_involutive.bijective

/-- Sharpness remark on `XOR`: fixing the second operand yields a bijective involution on
$\mathbb{Z}_2$. -/
theorem gateXor_fixed_right_bijective (c : ZMod 2) :
    Function.Bijective (fun a : ZMod 2 ↦ gateXor a c) := by
  refine Function.Involutive.bijective fun a ↦ ?_
  simp only [gateXor_eq_add]
  fin_cases a <;> fin_cases c <;> rfl

/-- Sharpness remark on `XOR`: the 2-to-2 controlled-NOT gate `(a, b) ↦ (a, a ⊕ b)` is a
bijective involution on $\mathbb{Z}_2 \times \mathbb{Z}_2$. -/
theorem cnot_bijective :
    Function.Bijective (fun p : ZMod 2 × ZMod 2 ↦ (p.1, gateXor p.1 p.2)) := by
  refine Function.Involutive.bijective fun ⟨a, b⟩ ↦ ?_
  simp only [gateXor_eq_add]
  fin_cases a <;> fin_cases b <;> rfl

/-- Any circuit transformation strictly reducing bit width (`N' < N`) is irreversible
(`main.tex:212-216`). -/
theorem not_injective_of_bitReduction {N N' : ℕ} (h : N' < N)
    (T : (Fin N → ZMod 2) → (Fin N' → ZMod 2)) :
    ¬ Function.Injective T := by
  intro hinj
  have hle := Fintype.card_le_of_injective T hinj
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hle
  have hlt : 2 ^ N' < 2 ^ N := Nat.pow_lt_pow_right (by omega) h
  omega

/-- Applying any 2-to-1 Boolean gate coordinatewise across `n ≥ 1` bit pairs is irreversible. -/
theorem pairwiseGateLayer_not_injective {n : ℕ} (hn : 0 < n)
    (g : ZMod 2 × ZMod 2 → ZMod 2) :
    ¬ Function.Injective (fun x : Fin n → ZMod 2 × ZMod 2 ↦ fun i : Fin n ↦ g (x i)) := by
  intro hinj
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin] at hle
  have h4 : (2 * 2) ^ n = 4 ^ n := rfl
  have hlt : 2 ^ n < 4 ^ n := Nat.pow_lt_pow_left (by omega) (by omega)
  omega

/-! ### `NOT`-Gate Circuits, Zero-Deviation Convergence, and Realizable Circuit Count -/

/-- Every `NOT`-gate circuit `C` defines a bijective map on $\mathbb{Z}_2^N$
(`main.tex:97-99, 184`). -/
theorem evalNotCircuit_bijective {N : ℕ} (C : List (Fin N)) :
    Function.Bijective (evalNotCircuit C) :=
  (evalNotCircuit_involutive C).bijective

/-- Concatenating two `NOT`-gate circuits corresponds to sequential composition. -/
theorem evalNotCircuit_append {N : ℕ} (C₁ C₂ : List (Fin N)) (x : Fin N → ZMod 2) :
    evalNotCircuit (C₁ ++ C₂) x = evalNotCircuit C₂ (evalNotCircuit C₁ x) := by
  induction C₁ generalizing x with
  | nil => simp
  | cons j C₁ ih => simp [ih]

/-- Any two `NOT`-gate circuits commute on $\mathbb{Z}_2^N$. -/
theorem evalNotCircuit_comm {N : ℕ} (C₁ C₂ : List (Fin N)) (x : Fin N → ZMod 2) :
    evalNotCircuit C₁ (evalNotCircuit C₂ x) = evalNotCircuit C₂ (evalNotCircuit C₁ x) := by
  rw [evalNotCircuit_eq_add_mask, evalNotCircuit_eq_add_mask,
    evalNotCircuit_eq_add_mask, evalNotCircuit_eq_add_mask]
  ext i
  simp only [Pi.add_apply]
  ring

/-- Every bit mask `m : Fin N → ZMod 2` is realized as `notCircuitMask C` for a `NOT`-gate
circuit `C` of length at most `N`. -/
theorem exists_notCircuit_with_mask {N : ℕ} (m : Fin N → ZMod 2) :
    ∃ C : List (Fin N), notCircuitMask C = m := by
  refine ⟨(List.finRange N).filter (fun j ↦ decide (m j = 1)), ?_⟩
  ext i
  rw [notCircuitMask_apply]
  have hnd : ((List.finRange N).filter (fun j ↦ decide (m j = 1))).Nodup :=
    (List.nodup_finRange N).filter _
  rw [List.Nodup.count hnd]
  have hv : m i = 0 ∨ m i = 1 := by
    generalize m i = v
    fin_cases v
    · left; rfl
    · right; rfl
  rcases hv with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Zero-deviation convergence uniqueness (`main.tex:107, 185-186`): for every `NOT`-gate circuit
`C` and reference key `R`, there is a unique dynamic key `G` whose relative deviation
`ganRelativeRef (evalNotCircuit C) G R` vanishes, namely `G = evalNotCircuit C R`. -/
theorem existsUnique_dynamicKey_zero_deviation {N : ℕ}
    (C : List (Fin N)) (R : Fin N → ZMod 2) :
    ∃! G : Fin N → ZMod 2, ganRelativeRef (evalNotCircuit C) G R = 0 := by
  refine ⟨evalNotCircuit C R, ?_, ?_⟩
  · dsimp only
    rw [ganRelativeRef_eq_zero_iff, evalNotCircuit_involutive C]
  · intro G hG
    rw [ganRelativeRef_eq_zero_iff] at hG
    rw [← hG, evalNotCircuit_involutive C]

/-- General reversibility equivalence (`main.tex:96-99, 184`): every reference key `R` admits a
unique dynamic key `G` with `T G = R` if and only if the circuit map `T` is bijective. -/
theorem unique_key_recovery_iff_bijective {N : ℕ}
    (T : (Fin N → ZMod 2) → (Fin N → ZMod 2)) :
    (∀ R, ∃! G, T G = R) ↔ Function.Bijective T := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro G₁ G₂ hEq
      obtain ⟨G₀, _, huniq⟩ := h (T G₂)
      exact (huniq G₁ hEq).trans (huniq G₂ rfl).symm
    · intro R
      obtain ⟨G, hG, _⟩ := h R
      exact ⟨G, hG⟩
  · intro hbij R
    obtain ⟨G, hG⟩ := hbij.2 R
    exact ⟨G, hG, fun G' hG' ↦ hbij.1 (hG'.trans hG.symm)⟩

/-- Exact cardinality of realizable `NOT`-gate circuit transformations: regardless of the number
$L$ of `NOT` gates, the set of distinct functions on $\mathbb{Z}_2^N$ realizable by `NOT`-gate
circuits has exact cardinality $2^N$. -/
theorem ncard_range_evalNotCircuit (N : ℕ) :
    (Set.range (fun C : List (Fin N) ↦ evalNotCircuit C)).ncard = 2 ^ N := by
  have hrange :
      Set.range (fun C : List (Fin N) ↦ evalNotCircuit C) =
        Set.range (fun m : Fin N → ZMod 2 ↦ fun x : Fin N → ZMod 2 ↦ x + m) := by
    ext f
    simp only [Set.mem_range]
    constructor
    · rintro ⟨C, rfl⟩
      refine ⟨notCircuitMask C, funext fun x ↦ (evalNotCircuit_eq_add_mask C x).symm⟩
    · rintro ⟨m, rfl⟩
      obtain ⟨C, hC⟩ := exists_notCircuit_with_mask m
      refine ⟨C, funext fun x ↦ ?_⟩
      rw [evalNotCircuit_eq_add_mask, hC]
  rw [hrange]
  have hinj : Function.Injective (fun m : Fin N → ZMod 2 ↦ fun x : Fin N → ZMod 2 ↦ x + m) := by
    intro m₁ m₂ h
    simpa using congrFun h 0
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
  simp

end Papers.arxiv_2504_07140
