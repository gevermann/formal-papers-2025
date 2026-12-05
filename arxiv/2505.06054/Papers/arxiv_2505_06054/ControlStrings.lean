module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Pagni, Gary Schmiedinghoff, Kevin
   Lively, Michael Epping, Michael Felderer, "Sublinear Classical-to-Quantum Data Encoding using
   $n$-Toffoli Gates", arXiv:2505.06054, https://arxiv.org/abs/2505.06054, DOI:
   https://doi.org/10.1109/QCE65121.2025.00034. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Control Strings, MCX Gates, $\mathcal{W}_{\mathbf{b}}$ Operators, and Kronecker Decomposition

This module formalizes Section 4.1 (`ss:W_properties`, Eqs. `eq:MCX_decomposition`,
`eq:MCX_projector`, `eq:MCX_join`, control-string counting, and $\mathcal{W}_{\mathbf{b}}$
properties) and Section 4.3 (`ss:kronecker_decomp_view`, Eq. `kronecker_decomposition` and
the MCX–Kronecker equivalence) of `arXiv:2505.06054` (`main.tex`).

## Main definitions

* `Papers.arxiv_2505_06054.ControlSymbol`, `Papers.arxiv_2505_06054.ControlString`:
  control alphabet $\{0, 1, \mathrm{I}\}$ and length-$n$ control strings $\{0, 1, \mathrm{I}\}^n$.
* `Papers.arxiv_2505_06054.ControlString.kroneckerVec`: Kronecker vector
  $\mathbf{b}_{\mathbf{c}} = \bigotimes_{i=0}^{n-1} \mathbf{t}(c_i) \in \mathbb{F}_2^{2^n}$.
* `Papers.arxiv_2505_06054.subspaceProjector`: subspace projector $\mathbb{P}_{\mathbf{c}, S}$.
* `Papers.arxiv_2505_06054.mcxMatrix`, `Papers.arxiv_2505_06054.mcxGate`:
  $\mathrm{MCX}(\mathbf{c}) = \mathbb{P}_{\mathbf{c},S} \otimes X_T +
  (\mathbb{1}_S - \mathbb{P}_{\mathbf{c},S}) \otimes \mathbb{1}_T$ as a
  `Cslib.Quantum.Gate (n + 1)`.
* `Papers.arxiv_2505_06054.shiftGate`: the shift operator $\mathcal{W}_{\mathbf{b}}$ as a
  `Cslib.Quantum.Gate (n + 1)`.
* `Papers.arxiv_2505_06054.directDecomposition`: naive fully-controlled MCX decomposition.
* `Papers.arxiv_2505_06054.mcxCost`: minimum number of MCX gates implementing
  $\mathcal{W}_{\mathbf{b}}$.

## Main results

* `Papers.arxiv_2505_06054.card_controlString`,
  `Papers.arxiv_2505_06054.card_controlStrings_withControlCount`,
  `Papers.arxiv_2505_06054.card_controlStrings_withIdCount`,
  `Papers.arxiv_2505_06054.sum_two_pow_mul_choose`: control-string counting identities and
  `Papers.arxiv_2505_06054.source_note_eq_651_counterexample`.
* `Papers.arxiv_2505_06054.shiftGate_kroneckerVec`: $\mathcal{W}_{\mathbf{b}_{\mathbf{c}}} =
  \mathrm{MCX}(\mathbf{c})$ (`main.tex:804`).
* `Papers.arxiv_2505_06054.shiftGate_mul`, `Papers.arxiv_2505_06054.shiftGate_comm`,
  `Papers.arxiv_2505_06054.shiftGate_mul_self`, `Papers.arxiv_2505_06054.star_shiftGate`:
  group and involution laws for $\mathcal{W}_{\mathbf{b}}$ (`main.tex:673-677`).
* `Papers.arxiv_2505_06054.mcxGate_join_zero_one`,
  `Papers.arxiv_2505_06054.mcxGate_join_zero_id`,
  `Papers.arxiv_2505_06054.mcxGate_join_one_id`: MCX joining/splitting laws (`eq:MCX_join`).
* `Papers.arxiv_2505_06054.listProd_mcxGate_eq_shiftGate_iff` and
  `Papers.arxiv_2505_06054.finsetProd_mcxGate_eq_shiftGate_iff`: exact equivalence between
  MCX decompositions of $\mathcal{W}_{\mathbf{b}}$ and Kronecker XOR decompositions of $\mathbf{b}$.
* `Papers.arxiv_2505_06054.mcxCost_add_le`, `Papers.arxiv_2505_06054.nodup_of_minimal_mcxList`:
  subadditivity and uniqueness in minimal MCX decompositions.
* Fig. 5 worked example (`main.tex:639-641`): `fig5Vec`, `fig5_mcxCost_eq_one`.
-/

public section

namespace Papers.arxiv_2505_06054

open Cslib.Quantum Matrix Finset
open scoped Kronecker

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

private theorem zmod2_xor_decide (a b : ZMod 2) :
    xor (decide (b ≠ 0)) (decide (a ≠ 0)) = decide (a + b ≠ 0) := by
  fin_cases a <;> fin_cases b <;> decide

private theorem zmod2_eq_of_decide_ne_zero {a b : ZMod 2}
    (h : decide (a ≠ 0) = decide (b ≠ 0)) : a = b := by
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

/-! ### Control alphabet and control strings -/

/-- A single-qubit control symbol in $\{0, 1, \mathrm{I}\}$ (`main.tex:629`):
`zero` for 0-control, `one` for 1-control, and `id` ($\mathrm{I}$) for uncontrolled. -/
inductive ControlSymbol : Type
  | zero
  | one
  | id
  deriving DecidableEq, Repr

/-- Finite-type instance on `ControlSymbol` with cardinality 3. -/
instance instFintypeControlSymbol : Fintype ControlSymbol where
  elems := {.zero, .one, .id}
  complete := fun s ↦ by cases s <;> simp

/-- `ControlSymbol` has cardinality 3. -/
@[simp] theorem card_controlSymbol : Fintype.card ControlSymbol = 3 := rfl

/-- Whether a basis bit `b : Bool` satisfies the single-qubit control condition `s`. -/
def ControlSymbol.matches (s : ControlSymbol) (b : Bool) : Bool :=
  match s with
  | .zero => !b
  | .one  => b
  | .id   => true

/-- `0`-control matches `!b`. -/
@[simp] theorem ControlSymbol.matches_zero (b : Bool) :
    ControlSymbol.zero.matches b = !b := by rfl

/-- `1`-control matches `b`. -/
@[simp] theorem ControlSymbol.matches_one (b : Bool) :
    ControlSymbol.one.matches b = b := by rfl

/-- Uncontrolled (`I`) matches every bit. -/
@[simp] theorem ControlSymbol.matches_id (b : Bool) :
    ControlSymbol.id.matches b = true := by rfl

/-- Elementary 2-dimensional binary vector $\mathbf{t}(c_i) \in \mathbb{F}_2^2$:
`t(0) = (1, 0)`, `t(1) = (0, 1)`, `t(I) = (1, 1)` (`main.tex:792-800`). -/
def ControlSymbol.kroneckerVec (s : ControlSymbol) (b : Bool) : ZMod 2 :=
  if s.matches b then 1 else 0

/-- `t(0) + t(1) = t(I)` in $\mathbb{F}_2^2$. -/
theorem ControlSymbol.kroneckerVec_zero_add_one (b : Bool) :
    ControlSymbol.zero.kroneckerVec b + ControlSymbol.one.kroneckerVec b =
      ControlSymbol.id.kroneckerVec b := by
  cases b <;> decide

/-- A control string $\mathbf{c} \in \{0, 1, \mathrm{I}\}^n$ (`main.tex:629`). -/
abbrev ControlString (n : ℕ) := Fin n → ControlSymbol

/-- Total number of control strings of length `n` is `3^n` (`main.tex:656`). -/
theorem card_controlString (n : ℕ) : Fintype.card (ControlString n) = 3 ^ n := by
  simp

/-- Whether an `n`-bit string `x : Fin n → Bool` matches control string `c` on all coordinates. -/
def ControlString.matches {n : ℕ} (c : ControlString n) (x : Fin n → Bool) : Bool :=
  decide (∀ i : Fin n, (c i).matches (x i) = true)

/-- Characterization of `ControlString.matches`. -/
theorem ControlString.matches_iff {n : ℕ} (c : ControlString n) (x : Fin n → Bool) :
    c.matches x = true ↔ ∀ i : Fin n, (c i).matches (x i) = true := by
  unfold ControlString.matches
  exact decide_eq_true_iff

/-- The Kronecker binary vector $\mathbf{b}_{\mathbf{c}} = \bigotimes_{i=0}^{n-1} \mathbf{t}(c_i)
\in \mathbb{F}_2^{2^n}$ (`main.tex:787`). -/
def ControlString.kroneckerVec {n : ℕ} (c : ControlString n) (x : Fin n → Bool) : ZMod 2 :=
  ∏ i : Fin n, (c i).kroneckerVec (x i)

/-- Entry characterization: `c.kroneckerVec x = 1` if `c.matches x`, and `0` otherwise. -/
theorem ControlString.kroneckerVec_eq_ite {n : ℕ} (c : ControlString n) (x : Fin n → Bool) :
    c.kroneckerVec x = if c.matches x then 1 else 0 := by
  unfold ControlString.kroneckerVec ControlString.matches
  by_cases h : ∀ i : Fin n, (c i).matches (x i) = true
  · rw [decide_eq_true h, ite_eq_left rfl]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [ControlSymbol.kroneckerVec, h i]
  · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true]
    push Not at h
    obtain ⟨i, hi⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [ControlSymbol.kroneckerVec, hi]

/-- Recursive Kronecker product identity: appending symbol `s` to `c` multiplies by
`s.kroneckerVec` (`main.tex:787`). -/
theorem ControlString.kroneckerVec_snoc {n : ℕ} (c : ControlString n) (s : ControlSymbol)
    (x : Fin n → Bool) (b : Bool) :
    ControlString.kroneckerVec (Fin.snoc (α := fun _ ↦ ControlSymbol) c s)
      (Fin.snoc (α := fun _ ↦ Bool) x b) = c.kroneckerVec x * s.kroneckerVec b := by
  unfold ControlString.kroneckerVec
  rw [Fin.prod_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Matrix Kronecker product identity: as a column vector in `Matrix _ Unit (ZMod 2)`,
`Fin.snoc c s` is literally the Kronecker product `⊗ₖ` of `c.kroneckerVec` and `s.kroneckerVec`. -/
theorem ControlString.kroneckerVec_snoc_eq_kronecker {n : ℕ} (c : ControlString n)
    (s : ControlSymbol) (p : (Fin n → Bool) × Bool) :
    ControlString.kroneckerVec (Fin.snoc (α := fun _ ↦ ControlSymbol) c s)
      (Fin.snoc (α := fun _ ↦ Bool) p.1 p.2) =
      ((Matrix.of fun x (_ : Unit) ↦ c.kroneckerVec x) ⊗ₖ
        (Matrix.of fun b (_ : Unit) ↦ s.kroneckerVec b)) p ((), ()) := by
  rw [ControlString.kroneckerVec_snoc]
  simp [Matrix.kroneckerMap_apply]

/-- Number of identity ($\mathrm{I}$) symbols $\#_{\mathrm{I}}(\mathbf{c})$ (`main.tex:646`). -/
def ControlString.idCount {n : ℕ} (c : ControlString n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ c i = .id).card

/-- Card formula for `ControlString.idCount`. -/
theorem ControlString.idCount_eq {n : ℕ} (c : ControlString n) :
    c.idCount = (Finset.univ.filter fun i : Fin n ↦ c i = .id).card := by
  rfl

/-- Number of active control bits ($0$ or $1$) in `c`. -/
def ControlString.controlCount {n : ℕ} (c : ControlString n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ c i ≠ .id).card

/-- Card formula for `ControlString.controlCount`. -/
theorem ControlString.controlCount_eq {n : ℕ} (c : ControlString n) :
    c.controlCount = (Finset.univ.filter fun i : Fin n ↦ c i ≠ .id).card := by
  rfl

/-- Active controls plus identity symbols equal `n`. -/
theorem ControlString.controlCount_add_idCount {n : ℕ} (c : ControlString n) :
    c.controlCount + c.idCount = n := by
  unfold controlCount idCount
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ c i ≠ .id)
      (Finset.univ.filter fun i : Fin n ↦ c i = .id) := by
    rw [Finset.disjoint_filter]
    intro i _ hne heq
    exact hne heq
  have hunion : (Finset.univ.filter fun i : Fin n ↦ c i ≠ .id) ∪
      (Finset.univ.filter fun i : Fin n ↦ c i = .id) = Finset.univ := by
    ext i
    simp [em']
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- Hamming weight $\#_1(\mathbf{b})$ of a binary vector $\mathbf{b} \in \mathbb{F}_2^{2^n}$. -/
def hammingWeight {n : ℕ} (b : (Fin n → Bool) → ZMod 2) : ℕ :=
  (Finset.univ.filter fun x : Fin n → Bool ↦ b x ≠ 0).card

/-- Card formula for `hammingWeight`. -/
theorem hammingWeight_eq {n : ℕ} (b : (Fin n → Bool) → ZMod 2) :
    hammingWeight b = (Finset.univ.filter fun x : Fin n → Bool ↦ b x ≠ 0).card := by
  rfl

/-- The Hamming weight of `c.kroneckerVec` is `2 ^ c.idCount`. -/
theorem hammingWeight_kroneckerVec {n : ℕ} (c : ControlString n) :
    hammingWeight c.kroneckerVec = 2 ^ c.idCount := by
  unfold hammingWeight
  have hfilt : (Finset.univ.filter fun x : Fin n → Bool ↦ c.kroneckerVec x ≠ 0) =
      Finset.univ.filter fun x : Fin n → Bool ↦ ∀ i : Fin n, (c i).matches (x i) = true := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ControlString.kroneckerVec_eq_ite]
    unfold ControlString.matches
    split_ifs with h
    · simp only [decide_eq_true_iff] at h
      exact ⟨fun _ ↦ h, fun _ ↦ one_ne_zero⟩
    · simp only [decide_eq_true_iff] at h
      exact ⟨fun h0 ↦ absurd rfl h0, fun h' ↦ absurd h' h⟩
  rw [hfilt]
  let Iset : Finset (Fin n) := Finset.univ.filter fun i ↦ c i = .id
  let toFun : {x : Fin n → Bool // ∀ i, (c i).matches (x i) = true} → (Iset → Bool) :=
    fun x i ↦ x.1 i.1
  let invFun : (Iset → Bool) → {x : Fin n → Bool // ∀ i, (c i).matches (x i) = true} :=
    fun f ↦ ⟨fun i ↦
      if hi : i ∈ Iset then f ⟨i, hi⟩
      else match c i with
        | .zero => false
        | .one  => true
        | .id   => false,
      fun i ↦ by
        by_cases hi : i ∈ Iset
        · have hcid : c i = .id := (Finset.mem_filter.mp hi).2
          simp [hcid, ControlSymbol.matches]
        · have hcid : c i ≠ .id := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          cases hc : c i with
          | zero => simp [hi, hc, ControlSymbol.matches]
          | one  => simp [hi, hc, ControlSymbol.matches]
          | id   => exact absurd hc hcid⟩
  have hbij : {x : Fin n → Bool // ∀ i, (c i).matches (x i) = true} ≃ (Iset → Bool) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        funext i
        simp only [invFun, toFun]
        by_cases hi : i ∈ Iset
        · simp [hi]
        · have hcid : c i ≠ .id := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          have hxi := hx i
          cases hc : c i with
          | zero =>
            simp only [hc, ControlSymbol.matches, Bool.not_eq_true'] at hxi
            simp [hi, hxi]
          | one =>
            simp only [hc, ControlSymbol.matches] at hxi
            simp [hi, hxi]
          | id => exact absurd hc hcid
      right_inv := fun f ↦ by
        funext ⟨i, hi⟩
        simp [toFun, invFun, hi] }
  have hcard : (Finset.univ.filter fun x : Fin n → Bool ↦
        ∀ i : Fin n, (c i).matches (x i) = true).card =
      Fintype.card {x : Fin n → Bool // ∀ i : Fin n, (c i).matches (x i) = true} := by
    rw [Fintype.card_subtype]
  rw [hcard, Fintype.card_congr hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rfl

/-! ### Counting control strings (Section 4.1, Eqs. 651 and 656) -/

/-- Exact number of control strings of length `n` with `m` active control bits ($0$ or $1$) is
`2^m * C(n, m)`. -/
theorem card_controlStrings_withControlCount (n m : ℕ) :
    (Finset.univ.filter fun c : ControlString n ↦ c.controlCount = m).card =
      2 ^ m * Nat.choose n m := by
  let P := (Finset.univ : Finset (Fin n)).powersetCard m
  have hdisj : (P : Set (Finset (Fin n))).PairwiseDisjoint fun A ↦
      Finset.univ.filter fun c : ControlString n ↦
        (Finset.univ.filter fun i ↦ c i ≠ .id) = A := by
    intro A _ B _ hAB
    change Disjoint _ _
    rw [Finset.disjoint_filter]
    intro c _ hA hB
    exact hAB (hA.symm.trans hB)
  have hunion : (Finset.univ.filter fun c : ControlString n ↦ c.controlCount = m) =
      P.biUnion fun A ↦
        Finset.univ.filter fun c : ControlString n ↦
          (Finset.univ.filter fun i ↦ c i ≠ .id) = A := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, P,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hc
      exact ⟨Finset.univ.filter fun i ↦ c i ≠ .id, hc, rfl⟩
    · rintro ⟨A, hA, hEq⟩
      unfold ControlString.controlCount
      rw [hEq, hA]
  rw [hunion, Finset.card_biUnion hdisj]
  have hfiber (A : Finset (Fin n)) (hA : A ∈ P) :
      (Finset.univ.filter fun c : ControlString n ↦
        (Finset.univ.filter fun i ↦ c i ≠ .id) = A).card = 2 ^ m := by
    have hAcard : A.card = m := (Finset.mem_powersetCard.mp hA).2
    let e : {c : ControlString n // (Finset.univ.filter fun i ↦ c i ≠ .id) = A} ≃ (A → Bool) :=
      { toFun := fun ⟨c, _⟩ i ↦ decide (c i.1 = .one)
        invFun := fun f ↦
          ⟨fun i ↦ if hi : i ∈ A then (if f ⟨i, hi⟩ then .one else .zero) else .id, by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hi : i ∈ A
            · simp only [hi, ↓reduceDIte, iff_true]
              cases f ⟨i, hi⟩ <;> decide
            · simp [hi]⟩
        left_inv := fun ⟨c, hc⟩ ↦ by
          apply Subtype.ext
          funext i
          by_cases hi : i ∈ A
          · simp only [hi, ↓reduceDIte]
            have hne : c i ≠ .id := by
              have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ c j ≠ .id) := hc.symm ▸ hi
              exact (Finset.mem_filter.mp hmem).2
            have hsym : ∀ s : ControlSymbol, s ≠ .id →
                (if decide (s = .one) = true then ControlSymbol.one else .zero) = s := by
              intro s hs; cases s <;> simp_all
            exact hsym (c i) hne
          · simp only [hi, ↓reduceDIte]
            have hnot : i ∉ Finset.univ.filter (fun j : Fin n ↦ c j ≠ .id) := hc.symm ▸ hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
            exact hnot.symm
        right_inv := fun f ↦ by
          funext ⟨i, hi⟩
          simp only [hi, ↓reduceDIte]
          cases f ⟨i, hi⟩ <;> simp }
    have hsub : (Finset.univ.filter fun c : ControlString n ↦
        (Finset.univ.filter fun i ↦ c i ≠ .id) = A).card =
        Fintype.card {c : ControlString n // (Finset.univ.filter fun i ↦ c i ≠ .id) = A} := by
      rw [Fintype.card_subtype]
    rw [hsub, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hAcard]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
  simp [P, Finset.card_powersetCard]

/-- Exact number of control strings of length `n` with `m` identity symbols ($\mathrm{I}$) is
`2^(n - m) * C(n, m)` for `m ≤ n`. -/
theorem card_controlStrings_withIdCount {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun c : ControlString n ↦ c.idCount = m).card =
      2 ^ (n - m) * Nat.choose n m := by
  have hfilt : (Finset.univ.filter fun c : ControlString n ↦ c.idCount = m) =
      Finset.univ.filter fun c : ControlString n ↦ c.controlCount = n - m := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum := c.controlCount_add_idCount
    omega
  rw [hfilt, card_controlStrings_withControlCount, Nat.choose_symm hm]

/-- Binomial sum identity $\sum_{m=0}^n 2^{n-m} \binom{n}{m} = 3^n$ (`main.tex:656`). -/
theorem sum_two_pow_mul_choose (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), 2 ^ (n - m) * Nat.choose n m = 3 ^ n := by
  have h := add_pow (1 : ℕ) 2 n
  norm_num at h
  rw [← h]

/-- Counterexample to the literal wording of `main.tex:651-653` stating that there are
`2^(n - m) * C(n, m)` ways to choose `m` control bits on `n` bits: for `n = 1` and `m = 0`,
there is only `1` control string with `0` control bits (namely `I`), whereas
`2^(1 - 0) * C(1, 0) = 2 ≠ 1`. -/
theorem source_note_eq_651_counterexample :
    (Finset.univ.filter fun c : ControlString 1 ↦ c.controlCount = 0).card = 1 ∧
      (Finset.univ.filter fun c : ControlString 1 ↦ c.controlCount = 0).card ≠
        2 ^ (1 - 0) * Nat.choose 1 0 := by
  rw [card_controlStrings_withControlCount]
  norm_num

/-! ### Subspace projectors, MCX gates, and $\mathcal{W}_{\mathbf{b}}$ operators -/

/-- Single-qubit control projector $P(0) = |0\rangle\langle 0|$, $P(1) = |1\rangle\langle 1|$,
$P(\mathrm{I}) = \mathbb{1}$ (`main.tex:630-632`). -/
def ControlSymbol.projector (s : ControlSymbol) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b ↦ if s.matches b then 1 else 0

/-- Subspace projector $\mathbb{P}_{\mathbf{c}, S}$ on the $n$-qubit SYSTEM register
(`main.tex:627-633`). -/
def subspaceProjector {n : ℕ} (c : ControlString n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun x ↦ if c.matches x then 1 else 0

/-- `subspaceProjector c` is idempotent:
$\mathbb{P}_{\mathbf{c},S}^2 = \mathbb{P}_{\mathbf{c},S}$. -/
theorem subspaceProjector_mul_self {n : ℕ} (c : ControlString n) :
    subspaceProjector c * subspaceProjector c = subspaceProjector c := by
  unfold subspaceProjector
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  cases c.matches x <;> simp

/-- `subspaceProjector c` is Hermitian. -/
theorem subspaceProjector_isHermitian {n : ℕ} (c : ControlString n) :
    Matrix.IsHermitian (subspaceProjector c) := by
  ext y x
  simp only [Matrix.conjTranspose_apply, subspaceProjector, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h
    cases c.matches x <;> simp
  · simp [h, Ne.symm h]

/-- Tensor-product factorization of $\mathbb{P}_{\mathbf{c},S}$ into single-qubit projectors
(`main.tex:630-632`). -/
theorem subspaceProjector_apply_eq_prod {n : ℕ} (c : ControlString n) (y x : Fin n → Bool) :
    subspaceProjector c y x = ∏ i : Fin n, (c i).projector (y i) (x i) := by
  unfold subspaceProjector ControlSymbol.projector
  by_cases hxy : y = x
  · subst hxy
    simp only [Matrix.diagonal_apply_eq]
    unfold ControlString.matches
    by_cases hm : ∀ i : Fin n, (c i).matches (y i) = true
    · rw [decide_eq_true hm, ite_eq_left rfl]
      refine (Finset.prod_eq_one fun i _ ↦ ?_).symm
      simp [hm i]
    · rw [decide_eq_false hm, ite_eq_right Bool.false_ne_true]
      push Not at hm
      obtain ⟨i, hi⟩ := hm
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
  · simp only [Matrix.diagonal_apply_ne _ hxy]
    have hne : ∃ i : Fin n, y i ≠ x i := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    obtain ⟨i, hi⟩ := hne
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Matrix.diagonal_apply_ne _ hi])).symm

/-- Worked example from `main.tex:632`: for $n = 3$,
$\mathbb{P}_{00\mathrm{I}, S} = |000\rangle\langle 000| + |001\rangle\langle 001|$. -/
theorem example_projector_00I :
    subspaceProjector (![ControlSymbol.zero, .zero, .id] : ControlString 3) =
      Matrix.diagonal fun x : Fin 3 → Bool ↦
        if x = ![false, false, false] ∨ x = ![false, false, true] then 1 else 0 := by
  unfold subspaceProjector
  congr 1
  funext x
  let c0 : ControlString 3 := ![ControlSymbol.zero, .zero, .id]
  have hiff : c0.matches x = true ↔
      (x = ![false, false, false] ∨ x = ![false, false, true]) := by
    unfold ControlString.matches
    rw [decide_eq_true_iff]
    constructor
    · intro hx
      have h0 : x 0 = false := by
        have := hx 0
        simpa [c0, ControlSymbol.matches] using this
      have h1 : x 1 = false := by
        have := hx 1
        simpa [c0, ControlSymbol.matches] using this
      cases h2 : x 2
      · left; funext i; fin_cases i <;> assumption
      · right; funext i; fin_cases i <;> assumption
    · rintro (rfl | rfl) <;> intro i <;> fin_cases i <;> decide
  by_cases h : x = ![false, false, false] ∨ x = ![false, false, true]
  · change (if c0.matches x = true then (1 : ℂ) else 0) = _
    rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · change (if c0.matches x = true then (1 : ℂ) else 0) = _
    rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- The explicit MCX matrix $\mathbb{P}_{\mathbf{c}, S} \otimes X_T +
(\mathbb{1}_S - \mathbb{P}_{\mathbf{c}, S}) \otimes \mathbb{1}_T$ on
`(Fin n → Bool) × Bool` (`main.tex:627`, Eq. `eq:MCX_projector`). -/
noncomputable def mcxMatrix {n : ℕ} (c : ControlString n) :
    Matrix ((Fin n → Bool) × Bool) ((Fin n → Bool) × Bool) ℂ :=
  subspaceProjector c ⊗ₖ Cslib.Quantum.pauliX + (1 - subspaceProjector c) ⊗ₖ 1

/-- Entry formula for `mcxMatrix c`. -/
theorem mcxMatrix_apply {n : ℕ} (c : ControlString n) (y x : (Fin n → Bool) × Bool) :
    mcxMatrix c y x =
      if y.1 = x.1 ∧ y.2 = xor x.2 (c.matches x.1) then 1 else 0 := by
  rcases y with ⟨y₁, y₂⟩
  rcases x with ⟨x₁, x₂⟩
  unfold mcxMatrix subspaceProjector
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.diagonal_apply, Cslib.Quantum.pauliX_apply]
  by_cases h1 : y₁ = x₁
  · subst h1
    cases c.matches y₁ <;> cases y₂ <;> cases x₂ <;> simp
  · simp [h1]

/-- `mcxMatrix c` is Hermitian. -/
theorem mcxMatrix_isHermitian {n : ℕ} (c : ControlString n) :
    Matrix.IsHermitian (mcxMatrix c) := by
  ext ⟨y₁, y₂⟩ ⟨x₁, x₂⟩
  simp only [Matrix.conjTranspose_apply, mcxMatrix_apply]
  by_cases h1 : x₁ = y₁
  · subst h1
    cases c.matches x₁ <;> cases x₂ <;> cases y₂ <;> simp
  · simp [h1, Ne.symm h1]

/-- `mcxMatrix c` is involutive: $\mathrm{MCX}(\mathbf{c})^2 = \mathbb{1}$. -/
theorem mcxMatrix_mul_self {n : ℕ} (c : ControlString n) :
    mcxMatrix c * mcxMatrix c = 1 := by
  unfold mcxMatrix
  have hP := subspaceProjector_mul_self c
  have hX := Cslib.Quantum.pauliX_mul_self
  have hP1 : subspaceProjector c * (1 - subspaceProjector c) = 0 := by
    rw [mul_sub, mul_one, hP, sub_self]
  have h1P : (1 - subspaceProjector c) * subspaceProjector c = 0 := by
    rw [sub_mul, one_mul, hP, sub_self]
  have h11 : (1 - subspaceProjector c) * (1 - subspaceProjector c) = 1 - subspaceProjector c := by
    rw [sub_mul, one_mul, hP1, sub_zero]
  rw [add_mul, mul_add, mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hP, hX, hP1, h1P, h11, mul_one,
    Matrix.zero_kronecker, Matrix.zero_kronecker, add_zero, zero_add,
    one_mul, ← Matrix.add_kronecker, add_sub_cancel, Matrix.one_kronecker_one]

/-- `mcxMatrix c` is unitary. -/
theorem mcxMatrix_mem_unitaryGroup {n : ℕ} (c : ControlString n) :
    mcxMatrix c ∈ Matrix.unitaryGroup ((Fin n → Bool) × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    mcxMatrix_isHermitian c, mcxMatrix_mul_self c]

/-- Equivalence between `Fin (n + 1) → Bool` and `(Fin n → Bool) × Bool` separating the
$n$-qubit SYSTEM register from the 1-qubit TARGET register. -/
def sysTargetEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool where
  toFun z := (fun i ↦ z i.castSucc, z (Fin.last n))
  invFun p := Fin.snoc (α := fun _ ↦ Bool) p.1 p.2
  left_inv z := by
    funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc]
  right_inv p := by
    rcases p with ⟨x, t⟩
    ext i
    · simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_last]

/-- The multi-controlled NOT gate $\mathrm{MCX}(\mathbf{c})$ as a `Cslib.Quantum.Gate (n + 1)`
defined directly from the projector decomposition `mcxMatrix c` (`eq:MCX_projector`). -/
noncomputable def mcxGate {n : ℕ} (c : ControlString n) : Cslib.Quantum.Gate (n + 1) :=
  ⟨(mcxMatrix c).submatrix (sysTargetEquiv n) (sysTargetEquiv n),
    Matrix.submatrix_equiv_mem_unitary.mpr (mcxMatrix_mem_unitaryGroup c)⟩

/-- Entry evaluation of `mcxGate c`. -/
theorem mcxGate_apply {n : ℕ} (c : ControlString n) (y x : Fin (n + 1) → Bool) :
    (mcxGate c : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) y x =
      if (fun i : Fin n ↦ y i.castSucc) = (fun i : Fin n ↦ x i.castSucc) ∧
          y (Fin.last n) = xor (x (Fin.last n)) (c.matches (fun i : Fin n ↦ x i.castSucc)) then
        1
      else 0 := by
  change mcxMatrix c (sysTargetEquiv n y) (sysTargetEquiv n x) = _
  rw [mcxMatrix_apply]
  rfl

/-- Classical reversible involution on `(S, T)` flipping TARGET iff `b_S = 1`. -/
def shiftPerm {n : ℕ} (b : (Fin n → Bool) → ZMod 2) (z : Fin (n + 1) → Bool) :
    Fin (n + 1) → Bool :=
  Function.update z (Fin.last n) (xor (z (Fin.last n)) (decide (b (fun i ↦ z i.castSucc) ≠ 0)))

/-- `shiftPerm b` leaves every SYSTEM coordinate unchanged. -/
@[simp] theorem shiftPerm_castSucc {n : ℕ} (b : (Fin n → Bool) → ZMod 2)
    (z : Fin (n + 1) → Bool) (i : Fin n) :
    shiftPerm b z i.castSucc = z i.castSucc := by
  simp [shiftPerm]

/-- `shiftPerm b` XORs the TARGET coordinate with `b_S ≠ 0`. -/
@[simp] theorem shiftPerm_last {n : ℕ} (b : (Fin n → Bool) → ZMod 2)
    (z : Fin (n + 1) → Bool) :
    shiftPerm b z (Fin.last n) =
      xor (z (Fin.last n)) (decide (b (fun i ↦ z i.castSucc) ≠ 0)) := by
  simp [shiftPerm]

/-- `shiftPerm b` is an involution. -/
theorem shiftPerm_involutive {n : ℕ} (b : (Fin n → Bool) → ZMod 2) :
    Function.Involutive (shiftPerm b) := by
  intro z
  funext j
  unfold shiftPerm
  have hsys : (fun i : Fin n ↦
      Function.update z (Fin.last n)
        (xor (z (Fin.last n)) (decide (b (fun i ↦ z i.castSucc) ≠ 0))) i.castSucc) =
      fun i : Fin n ↦ z i.castSucc := by
    funext i
    exact Function.update_of_ne (Fin.castSucc_ne_last i) _ _
  rw [hsys]
  by_cases hj : j = Fin.last n
  · subst hj
    simp only [Function.update_self]
    cases z (Fin.last n) <;> cases decide (b (fun i ↦ z i.castSucc) ≠ 0) <;> rfl
  · simp [Function.update_of_ne hj]

/-- The shift operator $\mathcal{W}_{\mathbf{b}}$ on SYSTEM+TARGET (`main.tex:392,403`)
as a `Cslib.Quantum.Gate (n + 1)`. -/
noncomputable def shiftGate {n : ℕ} (b : (Fin n → Bool) → ZMod 2) : Cslib.Quantum.Gate (n + 1) :=
  Cslib.Quantum.Gate.ofInvolutive (shiftPerm b) (shiftPerm_involutive b)

/-- Entry evaluation of `shiftGate b`. -/
theorem shiftGate_apply {n : ℕ} (b : (Fin n → Bool) → ZMod 2) (y x : Fin (n + 1) → Bool) :
    (shiftGate b : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) y x =
      if y = shiftPerm b x then 1 else 0 := by
  change (Gate.ofPerm ((shiftPerm_involutive b).toPerm (shiftPerm b)) :
      Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) y x = _
  rw [Gate.ofPerm_apply]
  rfl

/-- Composition of `shiftPerm` corresponds to binary addition (XOR) in $\mathbb{F}_2^{2^n}$. -/
theorem shiftPerm_comp {n : ℕ} (b₁ b₂ : (Fin n → Bool) → ZMod 2) (z : Fin (n + 1) → Bool) :
    shiftPerm b₁ (shiftPerm b₂ z) = shiftPerm (b₁ + b₂) z := by
  funext j
  unfold shiftPerm
  have hsys : (fun i : Fin n ↦
      Function.update z (Fin.last n)
        (xor (z (Fin.last n)) (decide (b₂ (fun i ↦ z i.castSucc) ≠ 0))) i.castSucc) =
      fun i : Fin n ↦ z i.castSucc := by
    funext i
    exact Function.update_of_ne (Fin.castSucc_ne_last i) _ _
  rw [hsys]
  by_cases hj : j = Fin.last n
  · subst hj
    simp only [Function.update_self, Pi.add_apply]
    rw [Bool.xor_assoc, zmod2_xor_decide]
  · simp [Function.update_of_ne hj]

/-- Identity law: $\mathcal{W}_{\mathbf{0}} = \mathbb{1}$. -/
@[simp] theorem shiftGate_zero (n : ℕ) :
    shiftGate (0 : (Fin n → Bool) → ZMod 2) = 1 := by
  apply Subtype.ext
  ext y x
  rw [shiftGate_apply]
  have hp : shiftPerm (0 : (Fin n → Bool) → ZMod 2) x = x := by
    funext j
    unfold shiftPerm
    by_cases hj : j = Fin.last n
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  rw [hp]
  simp [Matrix.one_apply]

/-- Homomorphism law: $\mathcal{W}_{\mathbf{b}} \mathcal{W}_{\mathbf{b}'} =
\mathcal{W}_{\mathbf{b} \oplus \mathbf{b}'}$ (`main.tex:676`). -/
theorem shiftGate_mul {n : ℕ} (b₁ b₂ : (Fin n → Bool) → ZMod 2) :
    shiftGate b₁ * shiftGate b₂ = shiftGate (b₁ + b₂) := by
  apply Subtype.ext
  ext y x
  change ∑ z : Fin (n + 1) → Bool,
      (shiftGate b₁ : Matrix _ _ ℂ) y z * (shiftGate b₂ : Matrix _ _ ℂ) z x =
    (shiftGate (b₁ + b₂) : Matrix _ _ ℂ) y x
  simp only [shiftGate_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (shiftPerm b₂ x)]
  · simp [shiftPerm_comp]
  · intro z _ hz
    simp [hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Commutativity law: $[\mathcal{W}_{\mathbf{b}}, \mathcal{W}_{\mathbf{b}'}] = 0$
(`main.tex:675`). -/
theorem shiftGate_comm {n : ℕ} (b₁ b₂ : (Fin n → Bool) → ZMod 2) :
    shiftGate b₁ * shiftGate b₂ = shiftGate b₂ * shiftGate b₁ := by
  rw [shiftGate_mul, shiftGate_mul]
  congr 1
  exact add_comm b₁ b₂

/-- Involution law: $\mathcal{W}_{\mathbf{b}}^2 = \mathbb{1}$, so
$\mathcal{W}_{\mathbf{b}}^{-1} = \mathcal{W}_{\mathbf{b}}$ (`main.tex:674`). -/
@[simp] theorem shiftGate_mul_self {n : ℕ} (b : (Fin n → Bool) → ZMod 2) :
    shiftGate b * shiftGate b = 1 := by
  rw [shiftGate_mul]
  have hadd : b + b = 0 := funext fun x ↦ zmod2_add_self (b x)
  rw [hadd, shiftGate_zero]

/-- Hermiticity law: $\mathcal{W}_{\mathbf{b}}^\dagger = \mathcal{W}_{\mathbf{b}}$
(`main.tex:674`). -/
theorem star_shiftGate {n : ℕ} (b : (Fin n → Bool) → ZMod 2) :
    star (shiftGate b : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) = shiftGate b := by
  ext y x
  simp only [Matrix.star_apply, shiftGate_apply]
  have hiff : (x = shiftPerm b y) ↔ (y = shiftPerm b x) := by
    constructor
    · intro h; rw [h, shiftPerm_involutive b]
    · intro h; rw [h, shiftPerm_involutive b]
  by_cases h1 : x = shiftPerm b y
  · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1), star_one]
  · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1), star_zero]

/-- Injectivity of $\mathbf{b} \mapsto \mathcal{W}_{\mathbf{b}}$: distinct binary vectors define
distinct shift operators. -/
theorem shiftGate_injective (n : ℕ) :
    Function.Injective (shiftGate (n := n)) := by
  intro b₁ b₂ h
  funext x
  let z0 : Fin (n + 1) → Bool := Fin.snoc (α := fun _ ↦ Bool) x false
  have hmat := congrArg (fun U : Gate (n + 1) ↦
    (U : Matrix _ _ ℂ) (shiftPerm b₁ z0) z0) h
  simp only [shiftGate_apply, ↓reduceIte] at hmat
  have heq : shiftPerm b₁ z0 = shiftPerm b₂ z0 := by
    by_contra hne
    simp [hne] at hmat
  have hlast := congrFun heq (Fin.last n)
  simp only [shiftPerm, Function.update_self, z0, Fin.snoc_last, Fin.snoc_castSucc,
    Bool.false_xor] at hlast
  exact zmod2_eq_of_decide_ne_zero hlast

/-- Fundamental bridge (Eq. 804, `main.tex:804`):
$\mathcal{W}_{\mathbf{b}_{\mathbf{c}}} = \mathrm{MCX}(\mathbf{c})$. -/
theorem shiftGate_kroneckerVec {n : ℕ} (c : ControlString n) :
    shiftGate c.kroneckerVec = mcxGate c := by
  apply Subtype.ext
  ext y x
  rw [shiftGate_apply, mcxGate_apply]
  have hdec : decide (c.kroneckerVec (fun i : Fin n ↦ x i.castSucc) ≠ 0) =
      c.matches (fun i : Fin n ↦ x i.castSucc) := by
    rw [ControlString.kroneckerVec_eq_ite]
    cases c.matches (fun i : Fin n ↦ x i.castSucc) <;> decide
  have hiff : (y = shiftPerm c.kroneckerVec x) ↔
      ((fun i : Fin n ↦ y i.castSucc) = (fun i : Fin n ↦ x i.castSucc) ∧
        y (Fin.last n) = xor (x (Fin.last n)) (c.matches (fun i : Fin n ↦ x i.castSucc))) := by
    constructor
    · intro hy
      subst hy
      refine ⟨?_, ?_⟩
      · funext i
        simp [shiftPerm]
      · simp [shiftPerm, hdec]
    · rintro ⟨hsys, hlast⟩
      funext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [shiftPerm, hlast, hdec]
      · simp only [shiftPerm, Function.update_of_ne (Fin.castSucc_ne_last i)]
        exact congrFun hsys i
  by_cases h : y = shiftPerm c.kroneckerVec x
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

/-- Involution of MCX gates: $\mathrm{MCX}(\mathbf{c})^2 = \mathbb{1}$ (`main.tex:660`). -/
@[simp] theorem mcxGate_mul_self {n : ℕ} (c : ControlString n) :
    mcxGate c * mcxGate c = 1 := by
  rw [← shiftGate_kroneckerVec, shiftGate_mul_self]

/-- Commutativity of MCX gates with the same target (`main.tex:659`). -/
theorem mcxGate_comm {n : ℕ} (c₁ c₂ : ControlString n) :
    mcxGate c₁ * mcxGate c₂ = mcxGate c₂ * mcxGate c₁ := by
  rw [← shiftGate_kroneckerVec, ← shiftGate_kroneckerVec, shiftGate_comm]

/-! ### Joining and splitting laws (`eq:MCX_join`, `main.tex:662-668,814`) -/

/-- Kronecker joining law: $\mathbf{b}_{\mathbf{c}[k \mapsto 0]} \oplus
\mathbf{b}_{\mathbf{c}[k \mapsto 1]} = \mathbf{b}_{\mathbf{c}[k \mapsto \mathrm{I}]}$
(`main.tex:814`). -/
theorem kroneckerVec_join_zero_one {n : ℕ} (c : ControlString n) (k : Fin n) :
    ControlString.kroneckerVec (Function.update c k .zero) +
      ControlString.kroneckerVec (Function.update c k .one) =
      ControlString.kroneckerVec (Function.update c k .id) := by
  funext x
  simp only [Pi.add_apply, ControlString.kroneckerVec]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have hrest (s : ControlSymbol) :
      ∏ i ∈ Finset.univ.erase k, (Function.update c k s i).kroneckerVec (x i) =
      ∏ i ∈ Finset.univ.erase k, (c i).kroneckerVec (x i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest .zero, hrest .one, hrest .id, Function.update_self, Function.update_self,
    Function.update_self, ← add_mul, ControlSymbol.kroneckerVec_zero_add_one]

/-- Kronecker splitting law: $\mathbf{b}_{\mathbf{c}[k \mapsto 0]} \oplus
\mathbf{b}_{\mathbf{c}[k \mapsto \mathrm{I}]} = \mathbf{b}_{\mathbf{c}[k \mapsto 1]}$. -/
theorem kroneckerVec_join_zero_id {n : ℕ} (c : ControlString n) (k : Fin n) :
    ControlString.kroneckerVec (Function.update c k .zero) +
      ControlString.kroneckerVec (Function.update c k .id) =
      ControlString.kroneckerVec (Function.update c k .one) := by
  rw [← kroneckerVec_join_zero_one c k, ← add_assoc]
  have hself : ControlString.kroneckerVec (Function.update c k .zero) +
      ControlString.kroneckerVec (Function.update c k .zero) = 0 :=
    funext fun x ↦ zmod2_add_self _
  rw [hself, zero_add]

/-- Kronecker splitting law: $\mathbf{b}_{\mathbf{c}[k \mapsto 1]} \oplus
\mathbf{b}_{\mathbf{c}[k \mapsto \mathrm{I}]} = \mathbf{b}_{\mathbf{c}[k \mapsto 0]}$. -/
theorem kroneckerVec_join_one_id {n : ℕ} (c : ControlString n) (k : Fin n) :
    ControlString.kroneckerVec (Function.update c k .one) +
      ControlString.kroneckerVec (Function.update c k .id) =
      ControlString.kroneckerVec (Function.update c k .zero) := by
  rw [← kroneckerVec_join_zero_one c k,
    add_comm (ControlString.kroneckerVec (Function.update c k .zero)), ← add_assoc]
  have hself : ControlString.kroneckerVec (Function.update c k .one) +
      ControlString.kroneckerVec (Function.update c k .one) = 0 :=
    funext fun x ↦ zmod2_add_self _
  rw [hself, zero_add]

/-- MCX joining law (Eq. `eq:MCX_join_01_to_I`, `main.tex:664`):
$\mathrm{MCX}(\dots 0 \dots)\,\mathrm{MCX}(\dots 1 \dots) =
\mathrm{MCX}(\dots \mathrm{I} \dots)$. -/
theorem mcxGate_join_zero_one {n : ℕ} (c : ControlString n) (k : Fin n) :
    mcxGate (Function.update c k .zero) * mcxGate (Function.update c k .one) =
      mcxGate (Function.update c k .id) := by
  rw [← shiftGate_kroneckerVec, ← shiftGate_kroneckerVec, ← shiftGate_kroneckerVec,
    shiftGate_mul, kroneckerVec_join_zero_one]

/-- MCX joining law (`main.tex:665`):
$\mathrm{MCX}(\dots 0 \dots)\,\mathrm{MCX}(\dots \mathrm{I} \dots) =
\mathrm{MCX}(\dots 1 \dots)$. -/
theorem mcxGate_join_zero_id {n : ℕ} (c : ControlString n) (k : Fin n) :
    mcxGate (Function.update c k .zero) * mcxGate (Function.update c k .id) =
      mcxGate (Function.update c k .one) := by
  rw [← shiftGate_kroneckerVec, ← shiftGate_kroneckerVec, ← shiftGate_kroneckerVec,
    shiftGate_mul, kroneckerVec_join_zero_id]

/-- MCX joining law (`main.tex:666`):
$\mathrm{MCX}(\dots 1 \dots)\,\mathrm{MCX}(\dots \mathrm{I} \dots) =
\mathrm{MCX}(\dots 0 \dots)$. -/
theorem mcxGate_join_one_id {n : ℕ} (c : ControlString n) (k : Fin n) :
    mcxGate (Function.update c k .one) * mcxGate (Function.update c k .id) =
      mcxGate (Function.update c k .zero) := by
  rw [← shiftGate_kroneckerVec, ← shiftGate_kroneckerVec, ← shiftGate_kroneckerVec,
    shiftGate_mul, kroneckerVec_join_one_id]

/-! ### Equivalence between MCX decomposition and Kronecker decomposition -/

/-- Product of `mcxGate` over a list equals `shiftGate` of the XOR sum of their Kronecker
vectors. -/
theorem listProd_mcxGate_eq_shiftGate {n : ℕ} (cs : List (ControlString n)) :
    (cs.map mcxGate).prod = shiftGate (cs.map ControlString.kroneckerVec).sum := by
  induction cs with
  | nil => simp
  | cons c t ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, ← shiftGate_kroneckerVec,
      shiftGate_mul]

/-- Exact equivalence (`eq:MCX_decomposition` ↔ `kronecker_decomposition`, `main.tex:809-811`):
a list of MCX gates implements $\mathcal{W}_{\mathbf{b}}$ if and only if the corresponding
Kronecker vectors XOR-sum to $\mathbf{b}$. -/
theorem listProd_mcxGate_eq_shiftGate_iff {n : ℕ} (cs : List (ControlString n))
    (b : (Fin n → Bool) → ZMod 2) :
    (cs.map mcxGate).prod = shiftGate b ↔
      (cs.map ControlString.kroneckerVec).sum = b := by
  rw [listProd_mcxGate_eq_shiftGate]
  exact (shiftGate_injective n).eq_iff

/-- Unordered product of MCX gates over a `Finset` (well-defined by pairwise commutativity,
`main.tex:659`). -/
noncomputable def mcxFinsetProd {n : ℕ} (S : Finset (ControlString n)) :
    Cslib.Quantum.Gate (n + 1) :=
  S.noncommProd mcxGate (show (S : Set (ControlString n)).Pairwise
    (Function.onFun Commute mcxGate) from fun a _ b _ _ ↦ mcxGate_comm a b)

/-- `Finset` form of the MCX–Kronecker equivalence (`main.tex:809-811`). -/
theorem finsetProd_mcxGate_eq_shiftGate_iff {n : ℕ} (S : Finset (ControlString n))
    (b : (Fin n → Bool) → ZMod 2) :
    mcxFinsetProd S = shiftGate b ↔ ∑ c ∈ S, c.kroneckerVec = b := by
  have hprod : mcxFinsetProd S = shiftGate (∑ c ∈ S, c.kroneckerVec) := by
    induction S using Finset.cons_induction with
    | empty =>
      unfold mcxFinsetProd
      rw [Finset.noncommProd_empty, Finset.sum_empty, shiftGate_zero]
    | cons a s ha ih =>
      unfold mcxFinsetProd at ih ⊢
      rw [Finset.noncommProd_cons, Finset.sum_cons, ih, ← shiftGate_kroneckerVec, shiftGate_mul]
  rw [hprod]
  exact (shiftGate_injective n).eq_iff

/-! ### Direct decomposition, minimum MCX cost, and uniqueness in optimal decompositions -/

/-- Fully-controlled string corresponding to a single basis vector `x : Fin n → Bool`. -/
def ControlString.ofBits {n : ℕ} (x : Fin n → Bool) : ControlString n :=
  fun i ↦ if x i then .one else .zero

/-- `ofBits x` matches `y` if and only if `y = x`. -/
theorem ControlString.kroneckerVec_ofBits {n : ℕ} (x y : Fin n → Bool) :
    (ControlString.ofBits x).kroneckerVec y = if y = x then 1 else 0 := by
  rw [ControlString.kroneckerVec_eq_ite]
  have hiff : (ControlString.ofBits x).matches y = true ↔ y = x := by
    unfold ControlString.matches ControlString.ofBits
    simp only [decide_eq_true_iff, funext_iff]
    refine forall_congr' fun i ↦ ?_
    cases hx : x i <;> cases hy : y i <;> simp [ControlSymbol.matches]
  by_cases h : y = x
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- `ControlString.ofBits` is injective. -/
theorem ControlString.ofBits_injective (n : ℕ) :
    Function.Injective (ControlString.ofBits (n := n)) := by
  intro x y h
  funext i
  have hi := congrFun h i
  simp only [ControlString.ofBits] at hi
  cases hx : x i <;> cases hy : y i <;> simp_all

/-- Naive/direct fully-controlled decomposition (`main.tex:634-635`): one fully-controlled MCX gate
for each basis vector `x` with `b x = 1`. -/
def directDecomposition {n : ℕ} (b : (Fin n → Bool) → ZMod 2) : Finset (ControlString n) :=
  (Finset.univ.filter fun x : Fin n → Bool ↦ b x ≠ 0).image ControlString.ofBits

/-- The direct decomposition has cardinality equal to the Hamming weight `#_1(b)`. -/
theorem card_directDecomposition {n : ℕ} (b : (Fin n → Bool) → ZMod 2) :
    (directDecomposition b).card = hammingWeight b := by
  unfold directDecomposition hammingWeight
  exact Finset.card_image_of_injective _ (ControlString.ofBits_injective n)

/-- The direct decomposition always implements `b` (`main.tex:634-635`). -/
theorem sum_kroneckerVec_directDecomposition {n : ℕ} (b : (Fin n → Bool) → ZMod 2) :
    ∑ c ∈ directDecomposition b, c.kroneckerVec = b := by
  funext y
  rw [Finset.sum_apply, directDecomposition,
    Finset.sum_image (fun x₁ _ x₂ _ h ↦ ControlString.ofBits_injective n h)]
  simp only [ControlString.kroneckerVec_ofBits]
  by_cases hy : b y ≠ 0
  · rw [Finset.sum_eq_single y]
    · rw [ite_eq_left rfl, zmod2_eq_one_of_ne_zero hy]
    · intro x _ hxy
      rw [ite_eq_right (Ne.symm hxy)]
    · intro h
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩) h
  · push Not at hy
    rw [hy]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxy : y ≠ x := by
      rintro rfl
      exact (Finset.mem_filter.mp hx).2 hy
    rw [ite_eq_right hxy]

private theorem list_sum_map_toList {α M : Type*} [AddCommMonoid M] (S : Finset α) (f : α → M) :
    (S.toList.map f).sum = ∑ a ∈ S, f a := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- Every binary vector admits an MCX decomposition of size at most `hammingWeight b`. -/
theorem exists_mcxDecomposition {n : ℕ} (b : (Fin n → Bool) → ZMod 2) :
    ∃ M : ℕ, ∃ cs : List (ControlString n),
      cs.length = M ∧ (cs.map mcxGate).prod = shiftGate b := by
  let S := directDecomposition b
  refine ⟨S.toList.length, S.toList, rfl, ?_⟩
  rw [listProd_mcxGate_eq_shiftGate_iff, list_sum_map_toList]
  exact sum_kroneckerVec_directDecomposition b

/-- Minimum number of MCX gates $|\mathcal{W}_{\mathbf{b}}|$ needed to implement
$\mathcal{W}_{\mathbf{b}}$ (`main.tex:457-458,648`). -/
noncomputable def mcxCost {n : ℕ} (b : (Fin n → Bool) → ZMod 2) : ℕ :=
  sInf {M : ℕ | ∃ cs : List (ControlString n),
    cs.length = M ∧ (cs.map mcxGate).prod = shiftGate b}

/-- Any valid MCX decomposition bounds `mcxCost b` from above. -/
theorem mcxCost_le_of_decomp {n : ℕ} {b : (Fin n → Bool) → ZMod 2}
    (cs : List (ControlString n)) (h : (cs.map mcxGate).prod = shiftGate b) :
    mcxCost b ≤ cs.length :=
  Nat.sInf_le ⟨cs, rfl, h⟩

/-- `mcxCost b` is achieved by some MCX decomposition list. -/
theorem exists_minimal_mcxDecomposition {n : ℕ} (b : (Fin n → Bool) → ZMod 2) :
    ∃ cs : List (ControlString n),
      cs.length = mcxCost b ∧ (cs.map mcxGate).prod = shiftGate b := by
  have hne : Set.Nonempty {M : ℕ | ∃ cs : List (ControlString n),
      cs.length = M ∧ (cs.map mcxGate).prod = shiftGate b} :=
    exists_mcxDecomposition b
  exact Nat.sInf_mem hne

/-- `mcxCost 0 = 0`. -/
@[simp] theorem mcxCost_zero (n : ℕ) :
    mcxCost (0 : (Fin n → Bool) → ZMod 2) = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact mcxCost_le_of_decomp [] (by simp)

/-- `mcxCost b ≤ hammingWeight b`. -/
theorem mcxCost_le_hammingWeight {n : ℕ} (b : (Fin n → Bool) → ZMod 2) :
    mcxCost b ≤ hammingWeight b := by
  let S := directDecomposition b
  have hdec : (S.toList.map mcxGate).prod = shiftGate b := by
    rw [listProd_mcxGate_eq_shiftGate_iff, list_sum_map_toList]
    exact sum_kroneckerVec_directDecomposition b
  have h := mcxCost_le_of_decomp S.toList hdec
  simpa [S, Finset.length_toList, card_directDecomposition] using h

/-- Triangle inequality for the optimal MCX cost:
$|\mathcal{W}_{\mathbf{b}_1 \oplus \mathbf{b}_2}| \le
|\mathcal{W}_{\mathbf{b}_1}| + |\mathcal{W}_{\mathbf{b}_2}|$. -/
theorem mcxCost_add_le {n : ℕ} (b₁ b₂ : (Fin n → Bool) → ZMod 2) :
    mcxCost (b₁ + b₂) ≤ mcxCost b₁ + mcxCost b₂ := by
  obtain ⟨cs₁, hlen₁, h₁⟩ := exists_minimal_mcxDecomposition b₁
  obtain ⟨cs₂, hlen₂, h₂⟩ := exists_minimal_mcxDecomposition b₂
  have hcat : ((cs₁ ++ cs₂).map mcxGate).prod = shiftGate (b₁ + b₂) := by
    rw [List.map_append, List.prod_append, h₁, h₂, shiftGate_mul]
  have hle := mcxCost_le_of_decomp (cs₁ ++ cs₂) hcat
  simpa [List.length_append, hlen₁, hlen₂] using hle

/-- Every optimal MCX decomposition consists of pairwise distinct control strings (`main.tex:660`):
duplicate strings cancel via $\mathrm{MCX}(\mathbf{c})^2 = \mathbb{1}$. -/
theorem nodup_of_minimal_mcxList {n : ℕ} {b : (Fin n → Bool) → ZMod 2}
    {cs : List (ControlString n)} (hdec : (cs.map mcxGate).prod = shiftGate b)
    (hmin : cs.length = mcxCost b) : cs.Nodup := by
  by_contra hdup
  rw [List.nodup_iff_count_le_one] at hdup
  push Not at hdup
  obtain ⟨c, hc⟩ := hdup
  let cs' := (cs.erase c).erase c
  have hmem1 : c ∈ cs := List.count_pos_iff.mp (by omega)
  have hmem2 : c ∈ cs.erase c := by
    rw [← List.count_pos_iff, List.count_erase_self]
    omega
  have hlen1 : (cs.erase c).length + 1 = cs.length := by
    rw [List.length_erase_of_mem hmem1]
    have := List.length_pos_of_mem hmem1
    omega
  have hlen2 : cs'.length + 1 = (cs.erase c).length := by
    rw [List.length_erase_of_mem hmem2]
    have := List.length_pos_of_mem hmem2
    omega
  have hsum_erase : ∀ (l : List (ControlString n)) (a : ControlString n), a ∈ l →
      (l.map ControlString.kroneckerVec).sum =
        a.kroneckerVec + ((l.erase a).map ControlString.kroneckerVec).sum := by
    intro l a ha
    induction l with
    | nil => cases ha
    | cons x t ih =>
      by_cases hxa : x = a
      · subst hxa
        simp [List.erase_cons_head]
      · have hat : a ∈ t := by
          rcases List.mem_cons.mp ha with rfl | h
          · exact absurd rfl hxa
          · exact h
        have hbeq : ¬((x == a) = true) := by simp [hxa]
        rw [List.erase_cons_tail hbeq, List.map_cons, List.sum_cons, List.map_cons,
          List.sum_cons, ih hat]
        abel_nf
  have hsum_eq : (cs'.map ControlString.kroneckerVec).sum =
      (cs.map ControlString.kroneckerVec).sum := by
    rw [hsum_erase cs c hmem1, hsum_erase (cs.erase c) c hmem2, ← add_assoc]
    have h2 : c.kroneckerVec + c.kroneckerVec = 0 := funext fun x ↦ zmod2_add_self _
    rw [h2, zero_add]
  have hdec' : (cs'.map mcxGate).prod = shiftGate b := by
    rw [listProd_mcxGate_eq_shiftGate_iff] at hdec ⊢
    rw [hsum_eq, hdec]
  have hle := mcxCost_le_of_decomp cs' hdec'
  omega

/-! ### Worked example from Fig. 5 (`main.tex:639-641`) -/

/-- Binary vector $\mathbf{b} = (1, 1, 0, 0, 1, 1, 0, 0)$ for $n = 3$ from Fig. 5
(`main.tex:639-641`). -/
def fig5Vec : (Fin 3 → Bool) → ZMod 2 :=
  fun x ↦ if x 1 = false then 1 else 0

/-- Direct decomposition of `fig5Vec` uses 4 fully-controlled MCX gates (`main.tex:640`). -/
theorem fig5_direct_card : (directDecomposition fig5Vec).card = 4 := by
  rw [card_directDecomposition]
  decide

/-- Efficient single-gate implementation of `fig5Vec` using `I0I` (`main.tex:641`). -/
theorem fig5_efficient_I0I :
    mcxGate ![ControlSymbol.id, .zero, .id] = shiftGate fig5Vec := by
  rw [← shiftGate_kroneckerVec]
  congr 1
  funext x
  rw [ControlString.kroneckerVec_eq_ite]
  let c : ControlString 3 := ![ControlSymbol.id, .zero, .id]
  have hiff : c.matches x = true ↔ x 1 = false := by
    unfold ControlString.matches
    rw [decide_eq_true_iff]
    constructor
    · intro hx
      have h1 := hx 1
      simpa [c, ControlSymbol.matches] using h1
    · intro h1 i
      fin_cases i
      · rfl
      · simpa [c, ControlSymbol.matches] using h1
      · rfl
  unfold fig5Vec
  by_cases hx : x 1 = false
  · change (if c.matches x = true then (1 : ZMod 2) else 0) = _
    rw [ite_eq_left (hiff.mpr hx), ite_eq_left hx]
  · change (if c.matches x = true then (1 : ZMod 2) else 0) = _
    rw [ite_eq_right (mt hiff.mp hx), ite_eq_right hx]

/-- The optimal MCX cost of `fig5Vec` is `1`. -/
theorem fig5_mcxCost_eq_one : mcxCost fig5Vec = 1 := by
  apply le_antisymm
  · exact mcxCost_le_of_decomp [![ControlSymbol.id, .zero, .id]] (by simp [fig5_efficient_I0I])
  · by_contra hlt
    have h0 : mcxCost fig5Vec = 0 := by omega
    obtain ⟨cs, hlen, hdec⟩ := exists_minimal_mcxDecomposition fig5Vec
    rw [h0, List.length_eq_zero_iff] at hlen
    subst hlen
    simp only [List.map_nil, List.prod_nil, ← shiftGate_zero] at hdec
    have hzero := shiftGate_injective 3 hdec
    have h000 := congrFun hzero (fun _ ↦ false)
    simp [fig5Vec] at h000

end Papers.arxiv_2505_06054
