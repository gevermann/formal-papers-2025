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

public import Papers.arxiv_2505_06054.EncoderCircuit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tree Algorithm for Efficient $\mathcal{W}_{\mathbf{b}}$ Construction (Subroutines 1 and 2)

This module formalizes Section 5 (`s:tree_algorithm`, Subroutines `al_sub:W_implementation` and
`al_sub:find_valid_nodes`, `main.tex:818-908`) of `arXiv:2505.06054`: fullness ratios, valid-node
classes (full, semi-full, complementary cut), big-endian coordinate-stride characterization of
complementary cuts, greedy independent set selection, Subroutine 2 (`findNextControlStrings`), and
the cycle-guarded terminating Subroutine 1 (`constructW`).

## Main definitions

* `Papers.arxiv_2505_06054.matchCount`, `Papers.arxiv_2505_06054.fullness`:
  the fullness ratio $F_{\mathbf{b}, \mathbf{c}} = \#_1(\mathbf{b}_{\mathbf{c}} \mathbin{\&}
  \mathbf{b}) / \#_1(\mathbf{b}_{\mathbf{c}}) \in [0, 1]$ (`main.tex:897`).
* `Papers.arxiv_2505_06054.IsFullNode`, `Papers.arxiv_2505_06054.IsSemiFullNode`,
  `Papers.arxiv_2505_06054.IsComplementaryCut`: the three valid-node classes (`main.tex:893-905`).
* `Papers.arxiv_2505_06054.AreDisjointStrings`, `Papers.arxiv_2505_06054.IsIndependentStrings`,
  `Papers.arxiv_2505_06054.greedyIndependentSet`: disjointness and greedy independent set
  selection (`main.tex:863`).
* `Papers.arxiv_2505_06054.findNextControlStrings`: Subroutine 2 (`al_sub:find_valid_nodes`,
  `main.tex:867-892`).
* `Papers.arxiv_2505_06054.constructW`: cycle-guarded terminating Subroutine 1
  (`al_sub:W_implementation`, `main.tex:823-852`).

## Main results

* `Papers.arxiv_2505_06054.fullness_mem_Icc`: $F_{\mathbf{b}, \mathbf{c}} \in [0, 1]$.
* `Papers.arxiv_2505_06054.hammingWeight_add_independent_semiFull_lt`: XORing with any nonempty
  independent set of full or semi-full control strings strictly decreases the Hamming weight
  $\#_1(\mathbf{b})$.
* `Papers.arxiv_2505_06054.xor_complementaryCut_invariant`: XORing with the $0$-half of a
  complementary cut renders $\mathbf{b}$ invariant along the cut coordinate on the parent subcube.
* `Papers.arxiv_2505_06054.isComplementaryCut_iff_strideShift` and
  `Papers.arxiv_2505_06054.source_note_line_905_counterexample`: exact big-endian index stride
  characterization $2^{n - 1 - k}$ for complementary cuts, paired with a counterexample showing
  that the literal layer shift $\ll l$ in `main.tex:905` fails on Fig. 7(b) (`b = 10010110`).
* `Papers.arxiv_2505_06054.findNextControlStrings_spec`: Subroutine 2 terminates and returns
  a nonempty valid candidate list for every $n \ge 1$ and $\mathbf{b} \ne \mathbf{0}$.
* `Papers.arxiv_2505_06054.constructW_sound`, `Papers.arxiv_2505_06054.constructW_nodup`:
  unconditional termination, soundness, and duplicate-freeness of the cycle-guarded `constructW`.
-/

public section

namespace Papers.arxiv_2505_06054

open Cslib.Quantum Finset

private theorem zmod2_add_self'' (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private theorem zmod2_add_one_ne_zero {a : ZMod 2} : a + 1 ≠ 0 ↔ a = 0 := by
  fin_cases a
  · exact ⟨fun _ ↦ rfl, fun _ ↦ one_ne_zero⟩
  · exact ⟨fun h ↦ absurd (by decide) h, fun h ↦ absurd h one_ne_zero⟩

private theorem zmod2_eq_one_of_ne_zero'' {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

/-! ### Fullness, valid-node classes, and complementary cuts (`main.tex:893-905`) -/

/-- Number of 1-entries of `b` inside the sub-hypercube matched by `c`:
$\#_1(\mathbf{b}_{\mathbf{c}} \mathbin{\&} \mathbf{b})$. -/
def matchCount {n : ℕ} (b : (Fin n → Bool) → ZMod 2) (c : ControlString n) : ℕ :=
  (Finset.univ.filter fun x : Fin n → Bool ↦ c.matches x = true ∧ b x ≠ 0).card

/-- Definitional formula for `matchCount`. -/
theorem matchCount_eq {n : ℕ} (b : (Fin n → Bool) → ZMod 2) (c : ControlString n) :
    matchCount b c =
      (Finset.univ.filter fun x : Fin n → Bool ↦ c.matches x = true ∧ b x ≠ 0).card := by
  rfl

/-- Fullness $F_{\mathbf{b}, \mathbf{c}} = \#_1(\mathbf{b}_{\mathbf{c}} \mathbin{\&} \mathbf{b}) /
\#_1(\mathbf{b}_{\mathbf{c}})$ (`main.tex:897`). -/
noncomputable def fullness {n : ℕ} (b : (Fin n → Bool) → ZMod 2) (c : ControlString n) : ℝ :=
  (matchCount b c : ℝ) / (2 ^ c.idCount : ℝ)

/-- `matchCount b c ≤ 2 ^ c.idCount`. -/
theorem matchCount_le {n : ℕ} (b : (Fin n → Bool) → ZMod 2) (c : ControlString n) :
    matchCount b c ≤ 2 ^ c.idCount := by
  rw [← hammingWeight_kroneckerVec, hammingWeight_eq]
  unfold matchCount
  refine Finset.card_le_card fun x hx ↦ ?_
  have h := (Finset.mem_filter.mp hx).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
  rw [ControlString.kroneckerVec_eq_ite, ite_eq_left h.1]
  exact one_ne_zero

/-- Every fullness value lies in `[0, 1]` (`main.tex:897`). -/
theorem fullness_mem_Icc {n : ℕ} (b : (Fin n → Bool) → ZMod 2) (c : ControlString n) :
    fullness b c ∈ Set.Icc (0 : ℝ) 1 := by
  unfold fullness
  have hpos : (0 : ℝ) < (2 ^ c.idCount : ℝ) := by positivity
  refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hpos), ?_⟩
  rw [div_le_one hpos]
  exact_mod_cast matchCount_le b c

/-- A control string `c` is *full* for `b` if $F_{\mathbf{b}, \mathbf{c}} = 1$
(`main.tex:901`). -/
def IsFullNode {n : ℕ} (b : (Fin n → Bool) → ZMod 2) (c : ControlString n) : Prop :=
  fullness b c = 1

/-- A control string `c` is *semi-full* for `b` if $F_{\mathbf{b}, \mathbf{c}} \ge 3/4$
(`main.tex:901`). -/
def IsSemiFullNode {n : ℕ} (b : (Fin n → Bool) → ZMod 2) (c : ControlString n) : Prop :=
  (3 / 4 : ℝ) ≤ fullness b c

/-- Integer characterization of `IsFullNode`. -/
theorem isFullNode_iff_matchCount {n : ℕ} (b : (Fin n → Bool) → ZMod 2) (c : ControlString n) :
    IsFullNode b c ↔ matchCount b c = 2 ^ c.idCount := by
  unfold IsFullNode fullness
  have hpos : (2 ^ c.idCount : ℝ) ≠ 0 := by positivity
  rw [div_eq_one_iff_eq hpos]
  exact_mod_cast Iff.rfl

/-- Pointwise characterization of `IsFullNode`: `b x ≠ 0` on every matched vertex. -/
theorem isFullNode_iff_forall {n : ℕ} (b : (Fin n → Bool) → ZMod 2) (c : ControlString n) :
    IsFullNode b c ↔ ∀ x : Fin n → Bool, c.matches x = true → b x ≠ 0 := by
  rw [isFullNode_iff_matchCount, ← hammingWeight_kroneckerVec, hammingWeight_eq]
  let A := Finset.univ.filter fun x : Fin n → Bool ↦ c.matches x = true ∧ b x ≠ 0
  let B := Finset.univ.filter fun x : Fin n → Bool ↦ c.kroneckerVec x ≠ 0
  have hsub : A ⊆ B := by
    intro x hx
    have h := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
    rw [ControlString.kroneckerVec_eq_ite, ite_eq_left h.1]
    exact one_ne_zero
  change A.card = B.card ↔ _
  constructor
  · intro hcard x hx
    have heq : A = B := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have hxB : x ∈ B := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
      rw [ControlString.kroneckerVec_eq_ite, ite_eq_left hx]
      exact one_ne_zero
    rw [← heq] at hxB
    exact (Finset.mem_filter.mp hxB).2.2
  · intro hall
    have heq : A = B := by
      ext x
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and,
        ControlString.kroneckerVec_eq_ite]
      constructor
      · rintro ⟨hm, _⟩
        rw [ite_eq_left hm]
        exact one_ne_zero
      · intro hnz
        have hm : c.matches x = true := by
          cases h : c.matches x
          · simp [h] at hnz
          · rfl
        exact ⟨hm, hall x hm⟩
    rw [heq]

/-- Integer characterization of `IsSemiFullNode`: `3 * 2^#_I(c) ≤ 4 * matchCount b c`. -/
theorem isSemiFullNode_iff_matchCount {n : ℕ} (b : (Fin n → Bool) → ZMod 2) (c : ControlString n) :
    IsSemiFullNode b c ↔ 3 * 2 ^ c.idCount ≤ 4 * matchCount b c := by
  unfold IsSemiFullNode fullness
  have hpos : (0 : ℝ) < (2 ^ c.idCount : ℝ) := by positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hpos, mul_comm (matchCount b c : ℝ) 4]
  exact_mod_cast Iff.rfl

/-- Every full node is also semi-full. -/
theorem IsFullNode.isSemiFullNode {n : ℕ} {b : (Fin n → Bool) → ZMod 2} {c : ControlString n}
    (h : IsFullNode b c) : IsSemiFullNode b c := by
  unfold IsFullNode at h
  unfold IsSemiFullNode
  linarith

/-- A bi-partition `(c[k ↦ 0], c[k ↦ 1])` of `c` along coordinate `k` (with `c k = I`) is a
*complementary cut* of `b` if the 1-positions of `b` in the two halves are bitwise complementary
(`main.tex:901-902`). -/
def IsComplementaryCut {n : ℕ} (b : (Fin n → Bool) → ZMod 2) (c : ControlString n) (k : Fin n) :
    Prop :=
  c k = .id ∧
    ∀ x : Fin n → Bool, ControlString.matches (Function.update c k .zero) x = true →
      b x + b (Function.update x k true) = 1

/-- Characterization of `IsComplementaryCut`. -/
theorem isComplementaryCut_iff {n : ℕ} (b : (Fin n → Bool) → ZMod 2) (c : ControlString n)
    (k : Fin n) :
    IsComplementaryCut b c k ↔
      c k = .id ∧
        ∀ x : Fin n → Bool, ControlString.matches (Function.update c k .zero) x = true →
          b x + b (Function.update x k true) = 1 := by
  rfl

/-- XORing `b` with the $0$-half `c[k ↦ 0]` of a complementary cut renders `b` invariant along
coordinate `k` on the entire parent sub-hypercube `c` (`main.tex:906-907`). -/
theorem xor_complementaryCut_invariant {n : ℕ} {b : (Fin n → Bool) → ZMod 2}
    {c : ControlString n} {k : Fin n} (hcomp : IsComplementaryCut b c k)
    (x : Fin n → Bool) (hx : c.matches x = true) :
    let b' := b + ControlString.kroneckerVec (Function.update c k .zero)
    b' x = b' (Function.update x k (!x k)) := by
  intro b'
  have hx0 : ControlString.matches (Function.update c k .zero) (Function.update x k false) = true :=
    by
    rw [ControlString.matches_iff]
    intro i
    by_cases hi : i = k
    · subst hi; simp
    · simp only [Function.update_of_ne hi]
      exact (ControlString.matches_iff c x).mp hx i
  have h1 := hcomp.2 (Function.update x k false) hx0
  have hupd_true :
      Function.update (Function.update x k false) k true = Function.update x k true := by
    funext i; by_cases hi : i = k <;> simp [hi]
  rw [hupd_true] at h1
  have hmatch0 : ControlString.kroneckerVec (Function.update c k .zero)
      (Function.update x k false) = 1 := by
    rw [ControlString.kroneckerVec_eq_ite, ite_eq_left hx0]
  have hmatch1 : ControlString.kroneckerVec (Function.update c k .zero)
      (Function.update x k true) = 0 := by
    rw [ControlString.kroneckerVec_eq_ite]
    refine ite_eq_right fun hm ↦ ?_
    have hk := (ControlString.matches_iff _ _).mp hm k
    simp at hk
  have hpair : b' (Function.update x k false) = b' (Function.update x k true) := by
    simp only [b', Pi.add_apply, hmatch0, hmatch1, add_zero]
    rw [← h1]
    have hadd : b (Function.update x k false) +
        (b (Function.update x k false) + b (Function.update x k true)) =
        b (Function.update x k true) := by
      rw [← add_assoc, zmod2_add_self'', zero_add]
    exact hadd
  cases hxk : x k
  · have hf : Function.update x k false = x := by
      funext i; by_cases hi : i = k <;> simp [hi, hxk]
    rw [← hf]
    simpa [hxk] using hpair
  · have ht : Function.update x k true = x := by
      funext i; by_cases hi : i = k <;> simp [hi, hxk]
    rw [← ht]
    simpa [hxk] using hpair.symm

/-! ### Big-endian bit-index stride characterization (`main.tex:905`) -/

/-- Big-endian integer index $\sum_{i=0}^{n-1} x_i \cdot 2^{n - 1 - i} \in \{0, \dots, 2^n - 1\}$
of a bit string `x : Fin n → Bool`. -/
def bitsToNat {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ (n - 1 - i.val) else 0

/-- Explicit formula for `bitsToNat`. -/
theorem bitsToNat_eq {n : ℕ} (x : Fin n → Bool) :
    bitsToNat x = ∑ i : Fin n, if x i then 2 ^ (n - 1 - i.val) else 0 := by
  rfl

/-- Flipping coordinate `k` from `false` to `true` increases `bitsToNat` by the exact coordinate
stride `2 ^ (n - 1 - k.val)`. -/
theorem bitsToNat_update_true {n : ℕ} (x : Fin n → Bool) (k : Fin n) (hxk : x k = false) :
    bitsToNat (Function.update x k true) = bitsToNat x + 2 ^ (n - 1 - k.val) := by
  unfold bitsToNat
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hrest : ∑ i ∈ Finset.univ.erase k,
      (if Function.update x k true i then 2 ^ (n - 1 - i.val) else 0) =
      ∑ i ∈ Finset.univ.erase k, (if x i then 2 ^ (n - 1 - i.val) else 0) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest, Function.update_self, hxk]
  simp [add_comm]

/-- `bitsToNat` is strictly less than `2 ^ n`. -/
theorem bitsToNat_lt {n : ℕ} (x : Fin n → Bool) : bitsToNat x < 2 ^ n := by
  unfold bitsToNat
  have hle : (∑ i : Fin n, if x i then 2 ^ (n - 1 - i.val) else 0) ≤
      ∑ i : Fin n, 2 ^ (n - 1 - i.val) :=
    Finset.sum_le_sum fun i _ ↦ by
      split_ifs
      · exact le_rfl
      · exact Nat.zero_le _
  have hrev : ∑ i : Fin n, 2 ^ (n - 1 - i.val) = ∑ r : Fin n, 2 ^ r.val := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    congr 1
    omega
  have hgeom : ∀ m : ℕ, ∑ r : Fin m, 2 ^ r.val + 1 = 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [pow_succ]
      omega
  have hlt := hgeom n
  omega

/-- Exact big-endian stride characterization of complementary cuts (repaired `main.tex:905`):
for a cut `(c[k ↦ 0], c[k ↦ 1])` with `c k = I`, `IsComplementaryCut b c k` holds iff for every
bit string `x`, `(b_{c_0} & ~b)(x)` equals `(b_{c_1} & b)(y)` at the index `y` shifted by the
coordinate stride `2 ^ (n - 1 - k.val)` (specifically `bitsToNat y = bitsToNat x + 2^(n-1-k)`). -/
theorem isComplementaryCut_iff_strideShift {n : ℕ} (b : (Fin n → Bool) → ZMod 2)
    (c : ControlString n) (k : Fin n) (hk : c k = .id) :
    IsComplementaryCut b c k ↔
      ∀ x : Fin n → Bool,
        (ControlString.kroneckerVec (Function.update c k .zero) x * (1 + b x)) =
          (if x k = false then
            ControlString.kroneckerVec (Function.update c k .one) (Function.update x k true) *
              b (Function.update x k true)
          else 0) := by
  constructor
  · intro hcomp x
    by_cases hxk : x k = false
    · rw [ite_eq_left hxk]
      by_cases hm0 : ControlString.matches (Function.update c k .zero) x = true
      · have hm1 : ControlString.matches (Function.update c k .one)
            (Function.update x k true) = true := by
          rw [ControlString.matches_iff]
          intro i
          by_cases hi : i = k
          · subst hi; simp
          · simp only [Function.update_of_ne hi]
            have := (ControlString.matches_iff _ _).mp hm0 i
            simpa [Function.update_of_ne hi] using this
        rw [ControlString.kroneckerVec_eq_ite, ite_eq_left hm0, one_mul,
          ControlString.kroneckerVec_eq_ite, ite_eq_left hm1, one_mul]
        have h1 := hcomp.2 x hm0
        rw [← h1]
        rw [add_comm (b x), add_assoc, zmod2_add_self'', add_zero]
      · have hm1 : ControlString.matches (Function.update c k .one)
            (Function.update x k true) ≠ true := by
          intro hm1
          apply hm0
          rw [ControlString.matches_iff]
          intro i
          by_cases hi : i = k
          · subst hi; simp [hxk]
          · have := (ControlString.matches_iff _ _).mp hm1 i
            simpa [Function.update_of_ne hi] using this
        rw [ControlString.kroneckerVec_eq_ite, ite_eq_right hm0, zero_mul,
          ControlString.kroneckerVec_eq_ite, ite_eq_right hm1, zero_mul]
    · rw [ite_eq_right hxk]
      have hxt : x k = true := Bool.eq_true_of_not_eq_false hxk
      have hm0 : ControlString.matches (Function.update c k .zero) x ≠ true := by
        intro hm
        have := (ControlString.matches_iff _ _).mp hm k
        simp [hxt] at this
      rw [ControlString.kroneckerVec_eq_ite, ite_eq_right hm0, zero_mul]
  · intro hall
    refine ⟨hk, fun x hm0 ↦ ?_⟩
    have hxk : x k = false := by
      have := (ControlString.matches_iff _ _).mp hm0 k
      simpa using this
    have hx := hall x
    have hm1 : ControlString.matches (Function.update c k .one)
        (Function.update x k true) = true := by
      rw [ControlString.matches_iff]
      intro i
      by_cases hi : i = k
      · subst hi; simp
      · have := (ControlString.matches_iff _ _).mp hm0 i
        simpa [Function.update_of_ne hi] using this
    rw [ite_eq_left hxk, ControlString.kroneckerVec_eq_ite, ite_eq_left hm0, one_mul,
      ControlString.kroneckerVec_eq_ite, ite_eq_left hm1, one_mul] at hx
    rw [← hx, ← add_assoc, add_comm (b x) 1, add_assoc, zmod2_add_self'', add_zero]

/-- The Fig. 7(b) parity vector `10010110` for $n = 3$ (`main.tex:777`). -/
def fig7bVec : (Fin 3 → Bool) → ZMod 2 :=
  fun x ↦ if xor (xor (x 0) (x 1)) (x 2) = false then 1 else 0

/-- Evaluation formula for `fig7bVec`. -/
theorem fig7bVec_apply (x : Fin 3 → Bool) :
    fig7bVec x = if xor (xor (x 0) (x 1)) (x 2) = false then 1 else 0 := by
  rfl

/-- Counterexample to the literal layer shift `≪ l` in `main.tex:905`: for `n = 3`,
`b = fig7bVec` (`10010110`), layer `l = 1`, and cut `(0II, 1II)` along coordinate `k = 0`,
`IsComplementaryCut fig7bVec III 0` holds with coordinate stride `2^(3 - 1 - 0) = 4`, whereas
shifting by the layer number `l = 1` disagrees at `x = 001` (index `1`, shifted by `1` to `010`,
index `2`, where `b_{1II}(010) = 0` while `(b_{0II} & ~b)(001) = 1`). -/
theorem source_note_line_905_counterexample :
    let cRoot : ControlString 3 := fun _ ↦ .id
    let c0 : ControlString 3 := Function.update cRoot 0 .zero
    let c1 : ControlString 3 := Function.update cRoot 0 .one
    let x : Fin 3 → Bool := ![false, false, true]
    let yLayerShift : Fin 3 → Bool := ![false, true, false]
    IsComplementaryCut fig7bVec cRoot 0 ∧
      bitsToNat yLayerShift = bitsToNat x + 1 ∧
      c0.kroneckerVec x * (1 + fig7bVec x) ≠ c1.kroneckerVec yLayerShift * fig7bVec yLayerShift :=
  by
  intro cRoot c0 c1 x yLayerShift
  have hcomp : IsComplementaryCut fig7bVec cRoot 0 := by
    refine ⟨rfl, fun z hz ↦ ?_⟩
    have hz0 : z 0 = false := by
      have := (ControlString.matches_iff c0 z).mp hz 0
      simpa [c0] using this
    unfold fig7bVec
    have h1 : Function.update z 0 true 0 = true := by simp
    have h2 : Function.update z 0 true 1 = z 1 := by simp
    have h3 : Function.update z 0 true 2 = z 2 := by simp
    rw [hz0, h1, h2, h3]
    cases z 1 <;> cases z 2 <;> decide
  have hbits : bitsToNat yLayerShift = bitsToNat x + 1 := by decide
  refine ⟨hcomp, hbits, ?_⟩
  have hm0 : c0.matches x = true := by
    rw [ControlString.matches_iff]
    intro i; fin_cases i <;> simp [c0, cRoot, x]
  have hm1 : c1.matches yLayerShift ≠ true := by
    intro hm
    have := (ControlString.matches_iff c1 yLayerShift).mp hm 0
    simp [c1, yLayerShift] at this
  rw [ControlString.kroneckerVec_eq_ite, ite_eq_left hm0, ControlString.kroneckerVec_eq_ite,
    ite_eq_right hm1]
  have hfx : fig7bVec x = 0 := by decide
  rw [hfx]
  decide

/-! ### Independent sets and Hamming-weight decrease (`main.tex:863,900`) -/

/-- Two control strings are *independent* (disjoint) if their matched sub-hypercubes do not
intersect (`main.tex:863`: $\mathbf{b}_{\mathbf{c}} \mathbin{\&} \mathbf{b}_{\mathbf{c}'} =
\mathbf{0}$). -/
def AreDisjointStrings {n : ℕ} (c₁ c₂ : ControlString n) : Prop :=
  ∀ x : Fin n → Bool, ¬(c₁.matches x = true ∧ c₂.matches x = true)

/-- Decidable check for `AreDisjointStrings`. -/
def areDisjointStringsBool {n : ℕ} (c₁ c₂ : ControlString n) : Bool :=
  decide (∀ x : Fin n → Bool, ¬(c₁.matches x = true ∧ c₂.matches x = true))

/-- Characterization of `areDisjointStringsBool`. -/
theorem areDisjointStringsBool_eq_true {n : ℕ} (c₁ c₂ : ControlString n) :
    areDisjointStringsBool c₁ c₂ = true ↔ AreDisjointStrings c₁ c₂ := by
  unfold areDisjointStringsBool AreDisjointStrings
  exact decide_eq_true_iff

/-- A list of control strings is an *independent set* if its elements are pairwise disjoint
(`main.tex:863`). -/
def IsIndependentStrings {n : ℕ} (cs : List (ControlString n)) : Prop :=
  cs.Pairwise AreDisjointStrings

/-- Exact Hamming-weight update law when XORing `b` with a single Kronecker vector
`c.kroneckerVec`:
`#_1(b ⊕ b_c) + matchCount b c = #_1(b) + (2^#_I(c) - matchCount b c)`. -/
theorem hammingWeight_add_kroneckerVec {n : ℕ} (b : (Fin n → Bool) → ZMod 2)
    (c : ControlString n) :
    hammingWeight (b + c.kroneckerVec) + matchCount b c =
      hammingWeight b + (2 ^ c.idCount - matchCount b c) := by
  rw [hammingWeight_eq, hammingWeight_eq]
  let S := Finset.univ.filter fun x : Fin n → Bool ↦ c.matches x = true
  let A := Finset.univ.filter fun x : Fin n → Bool ↦ b x ≠ 0
  let A' := Finset.univ.filter fun x : Fin n → Bool ↦ (b + c.kroneckerVec) x ≠ 0
  have hScard : S.card = 2 ^ c.idCount := by
    rw [← hammingWeight_kroneckerVec, hammingWeight_eq]
    congr 1; ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ControlString.kroneckerVec_eq_ite]
    cases c.matches x <;> simp
  have hM : matchCount b c = (A ∩ S).card := by
    unfold matchCount
    congr 1; ext x
    simp only [A, S, Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and, and_comm]
  have hA_split : A.card = (A ∩ S).card + (A \ S).card :=
    (Finset.card_inter_add_card_sdiff A S).symm
  have hS_split : S.card = (A ∩ S).card + (S \ A).card := by
    rw [Finset.inter_comm]
    exact (Finset.card_inter_add_card_sdiff S A).symm
  have hA'_eq : A' = (A \ S) ∪ (S \ A) := by
    ext x
    simp only [A', A, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff, Pi.add_apply, ControlString.kroneckerVec_eq_ite]
    by_cases hm : c.matches x = true
    · rw [ite_eq_left hm, zmod2_add_one_ne_zero]
      simp [hm]
    · rw [ite_eq_right hm, add_zero]
      simp [hm]
  have hdisj : Disjoint (A \ S) (S \ A) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  have hA'_card : A'.card = (A \ S).card + (S \ A).card := by
    rw [hA'_eq, Finset.card_union_of_disjoint hdisj]
  change A'.card + matchCount b c = A.card + (2 ^ c.idCount - matchCount b c)
  rw [hM, hA'_card, hA_split, ← hScard, hS_split]
  omega

/-- XORing `b` with a single semi-full (in particular, full) control string strictly decreases
`hammingWeight b`. -/
theorem hammingWeight_add_semiFull_lt {n : ℕ} {b : (Fin n → Bool) → ZMod 2}
    {c : ControlString n} (hc : IsSemiFullNode b c) :
    hammingWeight (b + c.kroneckerVec) < hammingWeight b := by
  have hupd := hammingWeight_add_kroneckerVec b c
  have hle := matchCount_le b c
  have hsemi := (isSemiFullNode_iff_matchCount b c).mp hc
  have hpos : 0 < 2 ^ c.idCount := Nat.two_pow_pos _
  omega

/-- XORing `b` with any nonempty independent list of semi-full (or full) control strings strictly
decreases `hammingWeight b` (`main.tex:863,900`). -/
theorem hammingWeight_add_independent_semiFull_lt {n : ℕ} {b : (Fin n → Bool) → ZMod 2}
    {cs : List (ControlString n)} (hne : cs ≠ []) (hind : IsIndependentStrings cs)
    (hsemi : ∀ c ∈ cs, IsSemiFullNode b c) :
    hammingWeight (b + (cs.map ControlString.kroneckerVec).sum) < hammingWeight b := by
  induction cs generalizing b with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ← add_assoc]
    have ha : IsSemiFullNode b a := hsemi a List.mem_cons_self
    have hstep1 : hammingWeight (b + a.kroneckerVec) < hammingWeight b :=
      hammingWeight_add_semiFull_lt ha
    cases t with
    | nil =>
      simpa using hstep1
    | cons a₂ t₂ =>
      have hpair := List.pairwise_cons.mp hind
      have hsemi_t : ∀ c ∈ a₂ :: t₂, IsSemiFullNode (b + a.kroneckerVec) c := by
        intro c hc
        have hdisj : AreDisjointStrings a c := hpair.1 c hc
        have hmc : matchCount (b + a.kroneckerVec) c = matchCount b c := by
          unfold matchCount
          congr 1; ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
          refine and_congr_right fun hcx ↦ ?_
          have hna : a.matches x ≠ true := fun hax ↦ hdisj x ⟨hax, hcx⟩
          rw [ControlString.kroneckerVec_eq_ite, ite_eq_right hna, add_zero]
        have hc0 := (isSemiFullNode_iff_matchCount b c).mp
          (hsemi c (List.mem_cons_of_mem a hc))
        rw [isSemiFullNode_iff_matchCount, hmc]
        exact hc0
      have hstep2 := ih (List.cons_ne_nil a₂ t₂) hpair.2 hsemi_t
      exact lt_trans hstep2 hstep1

/-! ### Computable enumeration, Subroutine 2, and greedy independent set -/

/-- Lexicographic list of all control strings in `{0, 1, I}^n` (in order `zero < one < id`). -/
def allControlStringsList : (n : ℕ) → List (ControlString n)
  | 0 => [fun i ↦ i.elim0]
  | n + 1 =>
    ([ControlSymbol.zero, .one, .id]).flatMap fun s ↦
      (allControlStringsList n).map fun c ↦ Fin.cons (α := fun _ ↦ ControlSymbol) s c

/-- Every control string `c : ControlString n` belongs to `allControlStringsList n`. -/
theorem mem_allControlStringsList {n : ℕ} (c : ControlString n) :
    c ∈ allControlStringsList n := by
  induction n with
  | zero =>
    simp only [allControlStringsList, List.mem_singleton]
    funext i; exact i.elim0
  | succ n ih =>
    simp only [allControlStringsList, List.mem_flatMap, List.mem_map]
    refine ⟨c 0, by cases c 0 <;> simp, fun i ↦ c i.succ, ih _, ?_⟩
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · simp

/-- Tree layer `l`: all control strings of length `n` with exactly `l` active control bits
(`main.tex:855`). -/
def layerStrings (n l : ℕ) : List (ControlString n) :=
  (allControlStringsList n).filter fun c ↦ c.controlCount == l

/-- Candidate category returned by Subroutine 2 (`main.tex:893`). -/
inductive CandidateKind : Type
  | full
  | semiFull
  | compl
  deriving DecidableEq, Repr

/-- Decidable check for `IsComplementaryCut b c k`. -/
def isComplementaryCutBool {n : ℕ} (b : (Fin n → Bool) → ZMod 2)
    (c : ControlString n) (k : Fin n) : Bool :=
  decide (c k = .id ∧
    ∀ x : Fin n → Bool, ControlString.matches (Function.update c k .zero) x = true →
      b x + b (Function.update x k true) = 1)

/-- Characterization of `isComplementaryCutBool`. -/
theorem isComplementaryCutBool_eq_true {n : ℕ} (b : (Fin n → Bool) → ZMod 2)
    (c : ControlString n) (k : Fin n) :
    isComplementaryCutBool b c k = true ↔ IsComplementaryCut b c k := by
  unfold isComplementaryCutBool IsComplementaryCut
  exact decide_eq_true_iff

/-- All `c_0 = c[k ↦ 0]` halves arising from complementary cuts producing layer `l`
(`main.tex:887`). -/
def layerComplCandidates {n : ℕ} (b : (Fin n → Bool) → ZMod 2) (l : ℕ) :
    List (ControlString n) :=
  (layerStrings n (l - 1)).flatMap fun c ↦
    ((List.finRange n).filter fun k ↦ isComplementaryCutBool b c k).map fun k ↦
      Function.update c k .zero

/-- Subroutine 2 (`al_sub:find_valid_nodes`, `main.tex:867-892`): searches layers `l = 1, …, n`
for the lowest layer having full nodes, semi-full nodes, or complementary cuts. -/
def findNextControlStrings {n : ℕ} (b : (Fin n → Bool) → ZMod 2) :
    CandidateKind × List (ControlString n) :=
  let rec go (l : ℕ) : CandidateKind × List (ControlString n) :=
    if l > n then (.full, [])
    else
      let layer := layerStrings n l
      let fulls := layer.filter fun c ↦ matchCount b c == 2 ^ c.idCount
      if !fulls.isEmpty then (.full, fulls)
      else
        let semis := layer.filter fun c ↦ decide (3 * 2 ^ c.idCount ≤ 4 * matchCount b c)
        if !semis.isEmpty then (.semiFull, semis)
        else
          let compls := layerComplCandidates b l
          if !compls.isEmpty then (.compl, compls)
          else go (l + 1)
  termination_by n + 1 - l
  go 1

/-- Full/semi-full-only variant of Subroutine 2 used as fallback after exhausting the
complementary-cut cycle guard. -/
def findNextFullOrSemiFull {n : ℕ} (b : (Fin n → Bool) → ZMod 2) :
    List (ControlString n) :=
  let rec go (l : ℕ) : List (ControlString n) :=
    if l > n then []
    else
      let layer := layerStrings n l
      let fulls := layer.filter fun c ↦ matchCount b c == 2 ^ c.idCount
      if !fulls.isEmpty then fulls
      else
        let semis := layer.filter fun c ↦ decide (3 * 2 ^ c.idCount ≤ 4 * matchCount b c)
        if !semis.isEmpty then semis
        else go (l + 1)
  termination_by n + 1 - l
  go 1

private theorem exists_full_at_layer_n {n : ℕ} {b : (Fin n → Bool) → ZMod 2} (hb : b ≠ 0) :
    ∃ c ∈ layerStrings n n, matchCount b c = 2 ^ c.idCount := by
  have hx : ∃ x : Fin n → Bool, b x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hb (funext hall)
  obtain ⟨x, hbx⟩ := hx
  let c : ControlString n := fun i ↦ if x i then .one else .zero
  refine ⟨c, ?_, ?_⟩
  · unfold layerStrings
    rw [List.mem_filter]
    refine ⟨mem_allControlStringsList _, ?_⟩
    rw [beq_iff_eq, ControlString.controlCount_eq]
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ c i ≠ .id) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, c]
      cases x i <;> decide
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  · rw [← isFullNode_iff_matchCount, isFullNode_iff_forall]
    intro y hy
    have hyx : y = x := by
      funext i
      have hi := (ControlString.matches_iff c y).mp hy i
      simp only [c] at hi
      cases hxi : x i
      · simpa [hxi] using hi
      · simpa [hxi] using hi
    rw [hyx]
    exact hbx

/-- Termination and non-emptiness of Subroutine 2 (`al_sub:find_valid_nodes`, `main.tex:867-892`):
for every `n ≥ 1` and every nonzero binary vector `b`, `findNextControlStrings b` returns a
nonempty candidate list whose elements satisfy the corresponding validity predicate. -/
theorem findNextControlStrings_spec {n : ℕ} (hn : 1 ≤ n) {b : (Fin n → Bool) → ZMod 2}
    (hb : b ≠ 0) :
    let res := findNextControlStrings b
    res.2 ≠ [] ∧
      (res.1 = .full → ∀ c ∈ res.2, IsFullNode b c) ∧
      (res.1 = .semiFull → ∀ c ∈ res.2, IsSemiFullNode b c) ∧
      (res.1 = .compl → ∀ c₀ ∈ res.2,
        ∃ c : ControlString n, ∃ k : Fin n,
          IsComplementaryCut b c k ∧ c₀ = Function.update c k .zero) := by
  have hgo : ∀ l : ℕ, 1 ≤ l → l ≤ n →
      let res := findNextControlStrings.go b l
      res.2 ≠ [] ∧
        (res.1 = .full → ∀ c ∈ res.2, IsFullNode b c) ∧
        (res.1 = .semiFull → ∀ c ∈ res.2, IsSemiFullNode b c) ∧
        (res.1 = .compl → ∀ c₀ ∈ res.2,
          ∃ c : ControlString n, ∃ k : Fin n,
            IsComplementaryCut b c k ∧ c₀ = Function.update c k .zero) := by
    intro l hl1 hln
    induction hrem : n - l generalizing l with
    | zero =>
      have hleq : l = n := by omega
      subst l
      rw [findNextControlStrings.go]
      have hnotgt : ¬(n > n) := Nat.lt_irrefl n
      rw [ite_eq_right hnotgt]
      obtain ⟨c0, hc0mem, hc0full⟩ := exists_full_at_layer_n hb
      let fulls := (layerStrings n n).filter fun c ↦ matchCount b c == 2 ^ c.idCount
      have hc0in : c0 ∈ fulls := by
        rw [List.mem_filter]; exact ⟨hc0mem, beq_iff_eq.mpr hc0full⟩
      have hne : fulls ≠ [] := List.ne_nil_of_mem hc0in
      have hnotempty : (!fulls.isEmpty) = true := by
        cases h : fulls with
        | nil => exact absurd h hne
        | cons _ _ => rfl
      change (if (!fulls.isEmpty) = true then (CandidateKind.full, fulls) else _).2 ≠ [] ∧ _
      rw [ite_eq_left hnotempty]
      refine ⟨hne, fun _ c hc ↦ ?_, (fun h ↦ by cases h), (fun h ↦ by cases h)⟩
      rw [List.mem_filter] at hc
      exact (isFullNode_iff_matchCount b c).mpr (beq_iff_eq.mp hc.2)
    | succ d ih =>
      rw [findNextControlStrings.go]
      have hnotgt : ¬(l > n) := by omega
      rw [ite_eq_right hnotgt]
      let fulls := (layerStrings n l).filter fun c ↦ matchCount b c == 2 ^ c.idCount
      by_cases hf : (!fulls.isEmpty) = true
      · change (if (!fulls.isEmpty) = true then (CandidateKind.full, fulls) else _).2 ≠ [] ∧ _
        rw [ite_eq_left hf]
        refine ⟨?_, fun _ c hc ↦ ?_, (fun h ↦ by cases h), (fun h ↦ by cases h)⟩
        · cases h : fulls with
          | nil => simp [h] at hf
          | cons _ _ => exact List.cons_ne_nil _ _
        · rw [List.mem_filter] at hc
          exact (isFullNode_iff_matchCount b c).mpr (beq_iff_eq.mp hc.2)
      · let semis := (layerStrings n l).filter fun c ↦
          decide (3 * 2 ^ c.idCount ≤ 4 * matchCount b c)
        by_cases hs : (!semis.isEmpty) = true
        · change (if (!fulls.isEmpty) = true then _ else
            if (!semis.isEmpty) = true then (CandidateKind.semiFull, semis) else _).2 ≠ [] ∧ _
          rw [ite_eq_right hf, ite_eq_left hs]
          refine ⟨?_, (fun h ↦ by cases h), fun _ c hc ↦ ?_, (fun h ↦ by cases h)⟩
          · cases h : semis with
            | nil => simp [h] at hs
            | cons _ _ => exact List.cons_ne_nil _ _
          · rw [List.mem_filter] at hc
            exact (isSemiFullNode_iff_matchCount b c).mpr (decide_eq_true_iff.mp hc.2)
        · let compls := layerComplCandidates b l
          by_cases hc : (!compls.isEmpty) = true
          · change (if (!fulls.isEmpty) = true then _ else
              if (!semis.isEmpty) = true then _ else
              if (!compls.isEmpty) = true then (CandidateKind.compl, compls) else _).2 ≠ [] ∧ _
            rw [ite_eq_right hf, ite_eq_right hs, ite_eq_left hc]
            refine ⟨?_, (fun h ↦ by cases h), (fun h ↦ by cases h), fun _ c₀ hc₀ ↦ ?_⟩
            · cases h : compls with
              | nil => simp [h] at hc
              | cons _ _ => exact List.cons_ne_nil _ _
            · dsimp only [compls] at hc₀
              unfold layerComplCandidates at hc₀
              rw [List.mem_flatMap] at hc₀
              obtain ⟨c, _, hinner⟩ := hc₀
              rw [List.mem_map] at hinner
              obtain ⟨k, hk, heq⟩ := hinner
              rw [List.mem_filter] at hk
              exact ⟨c, k, (isComplementaryCutBool_eq_true b c k).mp hk.2, heq.symm⟩
          · change (if (!fulls.isEmpty) = true then _ else
              if (!semis.isEmpty) = true then _ else
              if (!compls.isEmpty) = true then _ else
              findNextControlStrings.go b (l + 1)).2 ≠ [] ∧ _
            rw [ite_eq_right hf, ite_eq_right hs, ite_eq_right hc]
            exact ih (l + 1) (by omega) (by omega) (by omega)
  exact hgo 1 le_rfl hn

/-- Specification of `findNextFullOrSemiFull`: always returns a nonempty list of semi-full
(or full) control strings for `n ≥ 1` and `b ≠ 0`. -/
theorem findNextFullOrSemiFull_spec {n : ℕ} (hn : 1 ≤ n) {b : (Fin n → Bool) → ZMod 2}
    (hb : b ≠ 0) :
    findNextFullOrSemiFull b ≠ [] ∧ ∀ c ∈ findNextFullOrSemiFull b, IsSemiFullNode b c := by
  have hgo : ∀ l : ℕ, 1 ≤ l → l ≤ n →
      findNextFullOrSemiFull.go b l ≠ [] ∧
        ∀ c ∈ findNextFullOrSemiFull.go b l, IsSemiFullNode b c := by
    intro l hl1 hln
    induction hrem : n - l generalizing l with
    | zero =>
      have hleq : l = n := by omega
      subst l
      rw [findNextFullOrSemiFull.go]
      rw [ite_eq_right (Nat.lt_irrefl n)]
      obtain ⟨c0, hc0mem, hc0full⟩ := exists_full_at_layer_n hb
      let fulls := (layerStrings n n).filter fun c ↦ matchCount b c == 2 ^ c.idCount
      have hc0in : c0 ∈ fulls := by
        rw [List.mem_filter]; exact ⟨hc0mem, beq_iff_eq.mpr hc0full⟩
      have hne : fulls ≠ [] := List.ne_nil_of_mem hc0in
      have hnotempty : (!fulls.isEmpty) = true := by
        cases h : fulls with
        | nil => exact absurd h hne
        | cons _ _ => rfl
      change (if (!fulls.isEmpty) = true then fulls else _) ≠ [] ∧ _
      rw [ite_eq_left hnotempty]
      refine ⟨hne, fun c hc ↦ ?_⟩
      rw [List.mem_filter] at hc
      exact ((isFullNode_iff_matchCount b c).mpr (beq_iff_eq.mp hc.2)).isSemiFullNode
    | succ d ih =>
      rw [findNextFullOrSemiFull.go]
      rw [ite_eq_right (by omega : ¬(l > n))]
      let fulls := (layerStrings n l).filter fun c ↦ matchCount b c == 2 ^ c.idCount
      by_cases hf : (!fulls.isEmpty) = true
      · change (if (!fulls.isEmpty) = true then fulls else _) ≠ [] ∧ _
        rw [ite_eq_left hf]
        refine ⟨?_, fun c hc ↦ ?_⟩
        · cases h : fulls with
          | nil => simp [h] at hf
          | cons _ _ => exact List.cons_ne_nil _ _
        · rw [List.mem_filter] at hc
          exact ((isFullNode_iff_matchCount b c).mpr (beq_iff_eq.mp hc.2)).isSemiFullNode
      · let semis := (layerStrings n l).filter fun c ↦
          decide (3 * 2 ^ c.idCount ≤ 4 * matchCount b c)
        by_cases hs : (!semis.isEmpty) = true
        · change (if (!fulls.isEmpty) = true then _ else
            if (!semis.isEmpty) = true then semis else _) ≠ [] ∧ _
          rw [ite_eq_right hf, ite_eq_left hs]
          refine ⟨?_, fun c hc ↦ ?_⟩
          · cases h : semis with
            | nil => simp [h] at hs
            | cons _ _ => exact List.cons_ne_nil _ _
          · rw [List.mem_filter] at hc
            exact (isSemiFullNode_iff_matchCount b c).mpr (decide_eq_true_iff.mp hc.2)
        · change (if (!fulls.isEmpty) = true then _ else
            if (!semis.isEmpty) = true then _ else
            findNextFullOrSemiFull.go b (l + 1)) ≠ [] ∧ _
          rw [ite_eq_right hf, ite_eq_right hs]
          exact ih (l + 1) (by omega) (by omega) (by omega)
  exact hgo 1 le_rfl hn

/-- Greedy independent set selection (`main.tex:863`): scans candidates in order and keeps each
control string disjoint from all previously selected strings. -/
def greedyIndependentSet {n : ℕ} (cands : List (ControlString n)) : List (ControlString n) :=
  cands.foldl (fun acc c ↦ if acc.all (fun a ↦ areDisjointStringsBool a c) then acc ++ [c] else acc)
    []

private theorem greedyIndependentSet_foldl_props {n : ℕ} (cands acc : List (ControlString n))
    (hacc : IsIndependentStrings acc) :
    let res := cands.foldl
      (fun a c ↦ if a.all (fun x ↦ areDisjointStringsBool x c) then a ++ [c] else a) acc
    IsIndependentStrings res ∧
      (∀ c ∈ res, c ∈ acc ∨ c ∈ cands) ∧
      (acc ≠ [] → res ≠ []) ∧
      (acc = [] → cands ≠ [] → res ≠ []) := by
  induction cands generalizing acc with
  | nil =>
    exact ⟨hacc, fun c hc ↦ Or.inl hc, id, fun _ hne ↦ absurd rfl hne⟩
  | cons a t ih =>
    simp only [List.foldl_cons]
    by_cases hok : acc.all (fun x ↦ areDisjointStringsBool x a) = true
    · rw [ite_eq_left hok]
      have hacc' : IsIndependentStrings (acc ++ [a]) := by
        unfold IsIndependentStrings at hacc ⊢
        rw [List.pairwise_append]
        refine ⟨hacc, List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
        rw [List.mem_singleton] at hy
        subst y
        have hx' := List.all_eq_true.mp hok x hx
        exact (areDisjointStringsBool_eq_true x a).mp hx'
      have ⟨h1, h2, h3, _⟩ := ih (acc ++ [a]) hacc'
      have hne' : acc ++ [a] ≠ [] := by simp
      refine ⟨h1, fun c hc ↦ ?_, fun _ ↦ h3 hne', fun _ _ ↦ h3 hne'⟩
      rcases h2 c hc with hca | hct
      · rcases List.mem_append.mp hca with hx | hx
        · exact Or.inl hx
        · rw [List.mem_singleton] at hx
          exact Or.inr (hx ▸ List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem a hct)
    · rw [ite_eq_right hok]
      have ⟨h1, h2, h3, _⟩ := ih acc hacc
      refine ⟨h1, fun c hc ↦ ?_, h3, fun hnil _ ↦ ?_⟩
      · rcases h2 c hc with hca | hct
        · exact Or.inl hca
        · exact Or.inr (List.mem_cons_of_mem a hct)
      · subst hnil
        simp at hok

/-- `greedyIndependentSet cands` is a nonempty independent subset of `cands` whenever
`cands ≠ []`. -/
theorem greedyIndependentSet_spec {n : ℕ} {cands : List (ControlString n)} (hne : cands ≠ []) :
    greedyIndependentSet cands ≠ [] ∧
      IsIndependentStrings (greedyIndependentSet cands) ∧
      ∀ c ∈ greedyIndependentSet cands, c ∈ cands := by
  have ⟨h1, h2, _, h4⟩ := greedyIndependentSet_foldl_props cands [] List.Pairwise.nil
  refine ⟨h4 rfl hne, h1, fun c hc ↦ ?_⟩
  rcases h2 c hc with hnil | hmem
  · simp at hnil
  · exact hmem

/-! ### Cycle-guarded terminating Subroutine 1 (`constructW`) and soundness -/

/-- Toggle a control string in a duplicate-free list (symmetric difference mod 2, using
$\mathrm{MCX}(\mathbf{c})^2 = \mathbb{1}$). -/
def toggleString {n : ℕ} (cs : List (ControlString n)) (c : ControlString n) :
    List (ControlString n) :=
  if c ∈ cs then cs.erase c else c :: cs

private theorem toggleString_nodup {n : ℕ} {cs : List (ControlString n)} (h : cs.Nodup)
    (c : ControlString n) : (toggleString cs c).Nodup := by
  unfold toggleString
  split_ifs with hmem
  · exact h.erase c
  · exact List.nodup_cons.mpr ⟨hmem, h⟩

private theorem sum_kroneckerVec_toggleString {n : ℕ} (cs : List (ControlString n))
    (c : ControlString n) :
    ((toggleString cs c).map ControlString.kroneckerVec).sum =
      (cs.map ControlString.kroneckerVec).sum + c.kroneckerVec := by
  unfold toggleString
  split_ifs with hmem
  · have herase : ∀ (l : List (ControlString n)), c ∈ l →
        (l.map ControlString.kroneckerVec).sum =
          c.kroneckerVec + ((l.erase c).map ControlString.kroneckerVec).sum := by
      intro l hl
      induction l with
      | nil => cases hl
      | cons a t ih =>
        by_cases hac : a = c
        · subst hac; simp [List.erase_cons_head]
        · have hct : c ∈ t := by
            rcases List.mem_cons.mp hl with rfl | ht
            · exact absurd rfl hac
            · exact ht
          have hbeq : ¬((a == c) = true) := by simp [hac]
          rw [List.erase_cons_tail hbeq, List.map_cons, List.sum_cons, List.map_cons,
            List.sum_cons, ih hct]
          abel_nf
    rw [herase cs hmem, add_comm c.kroneckerVec, add_assoc]
    have h2 : c.kroneckerVec + c.kroneckerVec = 0 := funext fun x ↦ zmod2_add_self'' _
    rw [h2, add_zero]
  · simp [add_comm]

/-- Symmetric difference (mod-2 union) of a list of control strings into an accumulator. -/
def toggleList {n : ℕ} (acc sel : List (ControlString n)) : List (ControlString n) :=
  sel.foldl toggleString acc

private theorem toggleList_props {n : ℕ} (acc sel : List (ControlString n)) (hacc : acc.Nodup) :
    (toggleList acc sel).Nodup ∧
      ((toggleList acc sel).map ControlString.kroneckerVec).sum =
        (acc.map ControlString.kroneckerVec).sum + (sel.map ControlString.kroneckerVec).sum := by
  induction sel generalizing acc with
  | nil => simp [toggleList, hacc]
  | cons a t ih =>
    have hstep : toggleList acc (a :: t) = toggleList (toggleString acc a) t := by
      simp [toggleList]
    rw [hstep]
    have ⟨hn, hs⟩ := ih (toggleString acc a) (toggleString_nodup hacc a)
    refine ⟨hn, ?_⟩
    rw [hs, sum_kroneckerVec_toggleString, List.map_cons, List.sum_cons, add_assoc]

private theorem hammingWeight_eq_zero_iff {n : ℕ} (b : (Fin n → Bool) → ZMod 2) :
    hammingWeight b = 0 ↔ b = 0 := by
  rw [hammingWeight_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext x
    have hx := h (Finset.mem_univ x)
    push Not at hx
    exact hx
  · intro h x _
    subst h
    simp

/-- Cycle-guarded Subroutine 1 loop (`al_sub:W_implementation`, `main.tex:823-852`):
tracks a finite complementary-cut budget `budget` so lexicographic termination on
`(budget, hammingWeight b)` holds unconditionally for all `n ≥ 1`. -/
def constructWLoop {n : ℕ} (hn : 1 ≤ n) (budget : ℕ)
    (b : (Fin n → Bool) → ZMod 2) (acc : List (ControlString n)) :
    List (ControlString n) :=
  if hb : b = 0 then acc
  else
    let res := findNextControlStrings b
    match hres : res.1 with
    | .compl =>
      if hbud : 0 < budget then
        let sel := greedyIndependentSet res.2
        constructWLoop hn (budget - 1) (b + (sel.map ControlString.kroneckerVec).sum)
          (toggleList acc sel)
      else
        let cands := findNextFullOrSemiFull b
        let sel := greedyIndependentSet cands
        have hlt : hammingWeight (b + (sel.map ControlString.kroneckerVec).sum) <
            hammingWeight b := by
          have ⟨hne, hsemi⟩ := findNextFullOrSemiFull_spec hn hb
          have ⟨hsne, hsind, hssub⟩ := greedyIndependentSet_spec hne
          exact hammingWeight_add_independent_semiFull_lt hsne hsind fun c hc ↦
            hsemi c (hssub c hc)
        constructWLoop hn budget (b + (sel.map ControlString.kroneckerVec).sum)
          (toggleList acc sel)
    | .full =>
      let sel := greedyIndependentSet res.2
      have hlt : hammingWeight (b + (sel.map ControlString.kroneckerVec).sum) <
          hammingWeight b := by
        have ⟨hne, hfull, _, _⟩ := findNextControlStrings_spec hn hb
        have ⟨hsne, hsind, hssub⟩ := greedyIndependentSet_spec hne
        exact hammingWeight_add_independent_semiFull_lt hsne hsind fun c hc ↦
          (hfull hres c (hssub c hc)).isSemiFullNode
      constructWLoop hn budget (b + (sel.map ControlString.kroneckerVec).sum)
        (toggleList acc sel)
    | .semiFull =>
      let sel := greedyIndependentSet res.2
      have hlt : hammingWeight (b + (sel.map ControlString.kroneckerVec).sum) <
          hammingWeight b := by
        have ⟨hne, _, hsemi, _⟩ := findNextControlStrings_spec hn hb
        have ⟨hsne, hsind, hssub⟩ := greedyIndependentSet_spec hne
        exact hammingWeight_add_independent_semiFull_lt hsne hsind fun c hc ↦
          hsemi hres c (hssub c hc)
      constructWLoop hn budget (b + (sel.map ControlString.kroneckerVec).sum)
        (toggleList acc sel)
termination_by (budget, hammingWeight b)

/-- Cycle-guarded terminating Subroutine 1 (`al_sub:W_implementation`, `main.tex:823-852`):
returns a duplicate-free list of control strings implementing `shiftGate b` for any `n ≥ 1` and
any `b : (Fin n → Bool) → ZMod 2`. -/
def constructW {n : ℕ} (hn : 1 ≤ n) (b : (Fin n → Bool) → ZMod 2) :
    List (ControlString n) :=
  constructWLoop hn n b []

private theorem zmod2_add_cancel {n : ℕ} (a s b : (Fin n → Bool) → ZMod 2) :
    a + s + (b + s) = a + b := by
  funext x
  simp only [Pi.add_apply]
  have h2 := zmod2_add_self'' (s x)
  calc a x + s x + (b x + s x) = a x + b x + (s x + s x) := by abel
    _ = a x + b x := by rw [h2, add_zero]

private theorem constructWLoop_sound {n : ℕ} (hn : 1 ≤ n) (budget : ℕ)
    (b : (Fin n → Bool) → ZMod 2) (acc : List (ControlString n)) (hacc : acc.Nodup) :
    (constructWLoop hn budget b acc).Nodup ∧
      ((constructWLoop hn budget b acc).map ControlString.kroneckerVec).sum =
        (acc.map ControlString.kroneckerVec).sum + b := by
  induction budget generalizing b acc with
  | zero =>
    have hmain : ∀ w : ℕ, ∀ b : (Fin n → Bool) → ZMod 2, hammingWeight b = w →
        ∀ acc : List (ControlString n), acc.Nodup →
          (constructWLoop hn 0 b acc).Nodup ∧
            ((constructWLoop hn 0 b acc).map ControlString.kroneckerVec).sum =
              (acc.map ControlString.kroneckerVec).sum + b := by
      intro w
      induction w using Nat.strongRecOn with
      | ind w ihw =>
        intro b hw acc hacc
        rw [constructWLoop]
        by_cases hb : b = 0
        · rw [dite_eq_left hb]; simp [hacc, hb]
        · rw [dite_eq_right hb]
          dsimp only
          split
          · rename_i hres
            have hnotpos : ¬(0 < (0 : ℕ)) := Nat.lt_irrefl 0
            rw [dite_eq_right hnotpos]
            let sel := greedyIndependentSet (findNextFullOrSemiFull b)
            have ⟨hnod, hsum⟩ := toggleList_props acc sel hacc
            have hlt : hammingWeight (b + (sel.map ControlString.kroneckerVec).sum) < w := by
              rw [← hw]
              have ⟨hne, hsemi⟩ := findNextFullOrSemiFull_spec hn hb
              have ⟨hsne, hsind, hssub⟩ := greedyIndependentSet_spec hne
              exact hammingWeight_add_independent_semiFull_lt hsne hsind fun c hc ↦
                hsemi c (hssub c hc)
            have ⟨hn', hs'⟩ := ihw _ hlt _ rfl (toggleList acc sel) hnod
            exact ⟨hn', by rw [hs', hsum, zmod2_add_cancel]⟩
          · rename_i hres
            let sel := greedyIndependentSet (findNextControlStrings b).2
            have ⟨hnod, hsum⟩ := toggleList_props acc sel hacc
            have hlt : hammingWeight (b + (sel.map ControlString.kroneckerVec).sum) < w := by
              rw [← hw]
              have ⟨hne, hfull, _, _⟩ := findNextControlStrings_spec hn hb
              have ⟨hsne, hsind, hssub⟩ := greedyIndependentSet_spec hne
              exact hammingWeight_add_independent_semiFull_lt hsne hsind fun c hc ↦
                (hfull hres c (hssub c hc)).isSemiFullNode
            have ⟨hn', hs'⟩ := ihw _ hlt _ rfl (toggleList acc sel) hnod
            exact ⟨hn', by rw [hs', hsum, zmod2_add_cancel]⟩
          · rename_i hres
            let sel := greedyIndependentSet (findNextControlStrings b).2
            have ⟨hnod, hsum⟩ := toggleList_props acc sel hacc
            have hlt : hammingWeight (b + (sel.map ControlString.kroneckerVec).sum) < w := by
              rw [← hw]
              have ⟨hne, _, hsemi, _⟩ := findNextControlStrings_spec hn hb
              have ⟨hsne, hsind, hssub⟩ := greedyIndependentSet_spec hne
              exact hammingWeight_add_independent_semiFull_lt hsne hsind fun c hc ↦
                hsemi hres c (hssub c hc)
            have ⟨hn', hs'⟩ := ihw _ hlt _ rfl (toggleList acc sel) hnod
            exact ⟨hn', by rw [hs', hsum, zmod2_add_cancel]⟩
    exact hmain (hammingWeight b) b rfl acc hacc
  | succ k ihk =>
    have hmain : ∀ w : ℕ, ∀ b : (Fin n → Bool) → ZMod 2, hammingWeight b = w →
        ∀ acc : List (ControlString n), acc.Nodup →
          (constructWLoop hn (k + 1) b acc).Nodup ∧
            ((constructWLoop hn (k + 1) b acc).map ControlString.kroneckerVec).sum =
              (acc.map ControlString.kroneckerVec).sum + b := by
      intro w
      induction w using Nat.strongRecOn with
      | ind w ihw =>
        intro b hw acc hacc
        rw [constructWLoop]
        by_cases hb : b = 0
        · rw [dite_eq_left hb]; simp [hacc, hb]
        · rw [dite_eq_right hb]
          dsimp only
          split
          · rename_i hres
            have hpos : 0 < k + 1 := Nat.succ_pos k
            rw [dite_eq_left hpos]
            let sel := greedyIndependentSet (findNextControlStrings b).2
            have ⟨hnod, hsum⟩ := toggleList_props acc sel hacc
            have ⟨hn', hs'⟩ := ihk (b + (sel.map ControlString.kroneckerVec).sum)
              (toggleList acc sel) hnod
            simp only [Nat.add_sub_cancel]
            exact ⟨hn', by rw [hs', hsum, zmod2_add_cancel]⟩
          · rename_i hres
            let sel := greedyIndependentSet (findNextControlStrings b).2
            have ⟨hnod, hsum⟩ := toggleList_props acc sel hacc
            have hlt : hammingWeight (b + (sel.map ControlString.kroneckerVec).sum) < w := by
              rw [← hw]
              have ⟨hne, hfull, _, _⟩ := findNextControlStrings_spec hn hb
              have ⟨hsne, hsind, hssub⟩ := greedyIndependentSet_spec hne
              exact hammingWeight_add_independent_semiFull_lt hsne hsind fun c hc ↦
                (hfull hres c (hssub c hc)).isSemiFullNode
            have ⟨hn', hs'⟩ := ihw _ hlt _ rfl (toggleList acc sel) hnod
            exact ⟨hn', by rw [hs', hsum, zmod2_add_cancel]⟩
          · rename_i hres
            let sel := greedyIndependentSet (findNextControlStrings b).2
            have ⟨hnod, hsum⟩ := toggleList_props acc sel hacc
            have hlt : hammingWeight (b + (sel.map ControlString.kroneckerVec).sum) < w := by
              rw [← hw]
              have ⟨hne, _, hsemi, _⟩ := findNextControlStrings_spec hn hb
              have ⟨hsne, hsind, hssub⟩ := greedyIndependentSet_spec hne
              exact hammingWeight_add_independent_semiFull_lt hsne hsind fun c hc ↦
                hsemi hres c (hssub c hc)
            have ⟨hn', hs'⟩ := ihw _ hlt _ rfl (toggleList acc sel) hnod
            exact ⟨hn', by rw [hs', hsum, zmod2_add_cancel]⟩
    exact hmain (hammingWeight b) b rfl acc hacc

/-- Soundness of `constructW`: for every `n ≥ 1` and `b : (Fin n → Bool) → ZMod 2`, the returned
control strings XOR-sum to `b` and their MCX product equals `shiftGate b`
(`al_sub:W_implementation`, `main.tex:823-852`). -/
theorem constructW_sound {n : ℕ} (hn : 1 ≤ n) (b : (Fin n → Bool) → ZMod 2) :
    ((constructW hn b).map ControlString.kroneckerVec).sum = b ∧
      ((constructW hn b).map mcxGate).prod = shiftGate b := by
  have ⟨_, hsum⟩ := constructWLoop_sound hn n b [] List.nodup_nil
  simp only [List.map_nil, List.sum_nil, zero_add] at hsum
  exact ⟨hsum, (listProd_mcxGate_eq_shiftGate_iff _ b).mpr hsum⟩

/-- Every list returned by `constructW` consists of pairwise distinct control strings. -/
theorem constructW_nodup {n : ℕ} (hn : 1 ≤ n) (b : (Fin n → Bool) → ZMod 2) :
    (constructW hn b).Nodup :=
  (constructWLoop_sound hn n b [] List.nodup_nil).1

end Papers.arxiv_2505_06054
