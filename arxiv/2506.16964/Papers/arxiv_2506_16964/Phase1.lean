module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingquan Luo, Guanzhong Li, Lvzhou Li,
   "Space-time tradeoff for sparse quantum state preparation", arXiv:2506.16964,
   https://arxiv.org/abs/2506.16964. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16964.EncodeUnary
public import Papers.arxiv_2506_16964.U2NR
public import Papers.arxiv_2506_16964.UnaryToBinary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 1: `(n, r)`-Unary Encoding Transformation (Algorithm 1 & Lemma 5)

This module formalizes **Algorithm 1** (`alg:nr-encoding`, `main.tex:374-388`) and **Lemma 5**
(`lemma:phase1`, `main.tex:314-316`): transforming `∑_{i=0}^{d-1} α_i |i⟩_{⌈log d⌉} |0⟩` into
`∑_{i=0}^{d-1} α_i |0⟩ |nr(q_i)⟩` in depth `O(d log(nk) / k)` and size `O(nd / r + d log d / k)`.

The wire-parametric construction `phase1BlocksOn` supports arbitrary block widths `sz : Fin B → ℕ`
(covering both `r ∣ n` and `r ∤ n`), using a single shared `k`-qubit working register `workK`
across the binary-to-unary step (`Lemma 4`), `encodeUnaryOn` (`Lemma 6`), and `u2nrBlocksOn`
(`Lemma 7`). Instantiating it on `Nat.clog 2 d + 4 * k + (n / r) * k + (n / r) * 2 ^ r` qubits
yields the exact statement of **Lemma 5** (`phase1_exists`).

## Main definitions

* `Papers.arxiv_2506_16964.phase1BlocksOn`: wire-parametric **Algorithm 1** circuit across `B`
  unary blocks.

## Main results

* `Papers.arxiv_2506_16964.phase1BlocksOn_props`: elementarity, wire support, size, and depth
  bounds for `phase1BlocksOn`.
* `Papers.arxiv_2506_16964.eval_phase1BlocksOn`: exact basis-state evaluation of Algorithm 1.
* `Papers.arxiv_2506_16964.phase1_exists`: **Lemma 5** (`lemma:phase1`, `main.tex:314-316`).
-/

public section

namespace Papers.arxiv_2506_16964

open Cslib.Quantum

private theorem blockEmb_val_p1 {k N : ℕ} (offset : ℕ) (h : offset + k ≤ N) (i : Fin k) :
    (blockEmb offset h i).val = i.val + offset :=
  rfl

private theorem fin_mul_add_lt_p1 {a b : ℕ} (i : Fin a) (j : Fin b) :
    i.val * b + j.val < a * b := by
  have hi : i.val + 1 ≤ a := i.isLt
  have h1 : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi
  rw [Nat.add_mul, one_mul] at h1
  omega

private theorem circuitSize_flatten_map_p1 {N : ℕ} {α : Type*} (L : List α)
    (f : α → Circuit N) (B : ℕ) (hB : ∀ a ∈ L, circuitSize (f a) ≤ B) :
    circuitSize (L.map f).flatten ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.flatten_cons, circuitSize_append, List.length_cons,
      Nat.add_mul, one_mul]
    have h1 := hB a (by simp)
    have h2 := ih fun x hx => hB x (by simp [hx])
    omega

private theorem circuitDepth_flatten_map_p1 {N : ℕ} {α : Type*} (L : List α)
    (f : α → Circuit N) (B : ℕ) (hB : ∀ a ∈ L, circuitDepth (f a) ≤ B) :
    circuitDepth (L.map f).flatten ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_cons, Nat.add_mul, one_mul]
    have h1 := hB a (by simp)
    have h2 := ih fun x hx => hB x (by simp [hx])
    have h3 := circuitDepth_append_le (f a) (l.map f).flatten
    omega

private theorem natToBitString_split_hi {p ℓ_k i : ℕ} (t : Fin p) :
    natToBitString (p + ℓ_k) i ⟨t.val, by omega⟩ = natToBitString p (i / 2 ^ ℓ_k) t := by
  rw [natToBitString_testBit, natToBitString_testBit]
  have heq : p + ℓ_k - 1 - t.val = ℓ_k + (p - 1 - t.val) := by omega
  rw [heq, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    pow_add, Nat.div_div_eq_div_mul]

private theorem natToBitString_split_lo {p ℓ_k i : ℕ} (l : Fin ℓ_k) :
    natToBitString (p + ℓ_k) i ⟨p + l.val, by omega⟩ = natToBitString ℓ_k (i % 2 ^ ℓ_k) l := by
  rw [natToBitString_testBit, natToBitString_testBit]
  have heq : p + ℓ_k - 1 - (p + l.val) = ℓ_k - 1 - l.val := by omega
  have hlt : ℓ_k - 1 - l.val < ℓ_k := by omega
  rw [heq, Nat.testBit_mod_two_pow]
  simp [hlt]

private theorem eval_dagger_unaryToBinaryOn {N n : ℕ}
    (u : Fin (2 ^ n) ↪ Fin N) (b : Fin n ↪ Fin N) (a : Fin (2 ^ n) ↪ Fin N)
    (hub : ∀ i j, u i ≠ b j) (hua : ∀ i j, u i ≠ a j) (hba : ∀ i j, b i ≠ a j)
    (x : Fin N → Bool) (idx : ℕ) (hidx : idx < 2 ^ n)
    (hu : ∀ k : Fin (2 ^ n), x (u k) = false)
    (hb : ∀ i : Fin n, x (b i) = natToBitString n idx i)
    (ha : ∀ k : Fin (2 ^ n), x (a k) = false) :
    Circuit.eval (dagger (unaryToBinaryOn u b a hua hba)) (ket x) =
      ket (fun w =>
        if ∃ i : Fin n, b i = w then false
        else if h : ∃ k : Fin (2 ^ n), u k = w then decide ((Classical.choose h).val = idx)
        else x w) := by
  let y : Fin N → Bool := fun w =>
    if ∃ i : Fin n, b i = w then false
    else if h : ∃ k : Fin (2 ^ n), u k = w then decide ((Classical.choose h).val = idx)
    else x w
  have hy_u : ∀ k : Fin (2 ^ n), y (u k) = decide (k.val = idx) := fun k => by
    have hnb : ¬∃ i : Fin n, b i = u k := fun ⟨i, hi⟩ => hub k i hi.symm
    have hex : ∃ k' : Fin (2 ^ n), u k' = u k := ⟨k, rfl⟩
    have hch : Classical.choose hex = k := u.injective (Classical.choose_spec hex)
    dsimp only [y]; simp only [hnb, ↓reduceIte, hex, ↓reduceDIte, hch]
  have hy_b : ∀ i : Fin n, y (b i) = false := fun i => by
    have hex : ∃ i' : Fin n, b i' = b i := ⟨i, rfl⟩
    dsimp only [y]; simp only [hex, ↓reduceIte]
  have hy_a : ∀ k : Fin (2 ^ n), y (a k) = false := fun k => by
    have hnb : ¬∃ i : Fin n, b i = a k := fun ⟨i, hi⟩ => hba i k hi
    have hnu : ¬∃ k' : Fin (2 ^ n), u k' = a k := fun ⟨k', hk'⟩ => hua k' k hk'
    dsimp only [y]; simp only [hnb, ↓reduceIte, hnu, ↓reduceDIte, ha k]
  have hrev : Circuit.eval (unaryToBinaryOn u b a hua hba) (ket y) = ket x := by
    rw [eval_unaryToBinaryOn u b a hub hua hba y idx hidx hy_u hy_b hy_a]
    congr 1; funext w
    by_cases hwb : ∃ i : Fin n, b i = w
    · obtain ⟨i, rfl⟩ := hwb
      have hex : ∃ i' : Fin n, b i' = b i := ⟨i, rfl⟩
      have hch : Classical.choose hex = i := b.injective (Classical.choose_spec hex)
      simp only [hex, ↓reduceDIte, hch, hb i]
    · simp only [hwb, ↓reduceDIte]
      by_cases hwu : ∃ k : Fin (2 ^ n), u k = w
      · obtain ⟨k, rfl⟩ := hwu
        have hex : ∃ k' : Fin (2 ^ n), u k' = u k := ⟨k, rfl⟩
        simp only [hex, ↓reduceIte, hu k]
      · dsimp only [y]; simp only [hwb, hwu, ↓reduceIte, ↓reduceDIte]
  rw [← hrev, eval_dagger_eval]

/-! ### Wire-parametric Algorithm 1 (`phase1BlocksOn`) -/

/-- Chunk size `|S_s|` in iteration `s` of Algorithm 1 (`Eqs. (equ:sj1)–(equ:sj2)`). -/
def phase1ChunkSize (d k s : ℕ) : ℕ :=
  min k (d - s * k)

private def phase1ChunkCode {B d k : ℕ} (sz : Fin B → ℕ)
    (codeAll : Fin d → (j : Fin B) → Fin (sz j)) (s : ℕ) :
    Fin (phase1ChunkSize d k s) → (j : Fin B) → Fin (sz j) :=
  fun i j =>
    have hi : i.val < min k (d - s * k) := i.isLt
    codeAll ⟨s * k + i.val, by omega⟩ j

private theorem phase1ChunkCode_inj {B d k : ℕ} (sz : Fin B → ℕ)
    (codeAll : Fin d → (j : Fin B) → Fin (sz j)) (hcodeAll_inj : Function.Injective codeAll)
    (s : ℕ) : Function.Injective (phase1ChunkCode (k := k) sz codeAll s) := by
  intro i1 i2 h
  have h1 := hcodeAll_inj h
  have hval := congrArg Fin.val h1
  dsimp at hval
  exact Fin.ext (by omega)

/-- Single iteration `j` of the `for` loop in **Algorithm 1** (`C_j^1` followed by `C_j^2`). -/
noncomputable def phase1Iter {N B d ℓ_k : ℕ} (sz : Fin B → ℕ)
    (codeAll : Fin d → (j : Fin B) → Fin (sz j))
    (idxTop : Fin (Nat.clog 2 d - ℓ_k) ↪ Fin N)
    (uSrc uDst workK : Fin (2 ^ ℓ_k) ↪ Fin N)
    (copyAnc : Fin B → Fin (2 ^ ℓ_k) ↪ Fin N)
    (regB : (j : Fin B) → Fin (sz j) ↪ Fin N)
    (hC_disj : ∀ j1 j2 r1 r2, copyAnc j1 r1 = copyAnc j2 r2 → j1 = j2)
    (h_pt : ∀ i r, idxTop i ≠ workK r)
    (h_pd : ∀ i r, idxTop i ≠ uDst r)
    (h_st : ∀ r1 r2, uSrc r1 ≠ workK r2)
    (h_sd : ∀ r1 r2, uSrc r1 ≠ uDst r2)
    (h_td : ∀ r1 r2, workK r1 ≠ uDst r2)
    (h_dc : ∀ r1 j r2, uDst r1 ≠ copyAnc j r2)
    (h_bc : ∀ j1 l j2 r, regB j1 l ≠ copyAnc j2 r)
    (h_ct : ∀ j r1 r2, copyAnc j r1 ≠ workK r2) (s : ℕ) : Circuit N :=
  have hk : 1 ≤ 2 ^ ℓ_k := Nat.one_le_pow _ _ (by omega)
  have hm : phase1ChunkSize d (2 ^ ℓ_k) s ≤ 2 ^ ℓ_k := Nat.min_le_left _ _
  let c1 := encodeUnaryOn hk idxTop uSrc workK uDst h_pt h_pd h_st h_sd h_td s
  let c2 := u2nrBlocksOn hm sz (phase1ChunkCode (k := 2 ^ ℓ_k) sz codeAll s)
    uDst regB copyAnc workK hC_disj h_dc (fun r1 r2 => (h_td r2 r1).symm) h_bc h_ct
  c1 ++ c2

/-- Wire-parametric **Algorithm 1** (`alg:nr-encoding`, `main.tex:374-388`) across `B` unary blocks
of widths `sz : Fin B → ℕ`. Uses `Nat.clog 2 d + 3 * k + B * k + ∑ sz` qubits (`idxTop`, `idxLow`,
`uSrc`, `uDst`, `workK`, `copyAnc`, `regB`). -/
noncomputable def phase1BlocksOn {N B d ℓ_k : ℕ} (sz : Fin B → ℕ)
    (codeAll : Fin d → (j : Fin B) → Fin (sz j))
    (idxTop : Fin (Nat.clog 2 d - ℓ_k) ↪ Fin N)
    (idxLow : Fin ℓ_k ↪ Fin N)
    (uSrc uDst workK : Fin (2 ^ ℓ_k) ↪ Fin N)
    (copyAnc : Fin B → Fin (2 ^ ℓ_k) ↪ Fin N)
    (regB : (j : Fin B) → Fin (sz j) ↪ Fin N)
    (hC_disj : ∀ j1 j2 r1 r2, copyAnc j1 r1 = copyAnc j2 r2 → j1 = j2)
    (h_lt : ∀ i r, idxLow i ≠ workK r)
    (h_pt : ∀ i r, idxTop i ≠ workK r)
    (h_pd : ∀ i r, idxTop i ≠ uDst r)
    (h_st : ∀ r1 r2, uSrc r1 ≠ workK r2)
    (h_sd : ∀ r1 r2, uSrc r1 ≠ uDst r2)
    (h_td : ∀ r1 r2, workK r1 ≠ uDst r2)
    (h_dc : ∀ r1 j r2, uDst r1 ≠ copyAnc j r2)
    (h_bc : ∀ j1 l j2 r, regB j1 l ≠ copyAnc j2 r)
    (h_ct : ∀ j r1 r2, copyAnc j r1 ≠ workK r2) : Circuit N :=
  let k := 2 ^ ℓ_k
  let numChunks := (d + k - 1) / k
  let step0 := dagger (unaryToBinaryOn uSrc idxLow workK h_st (fun i r => h_lt i r))
  let loop := ((List.range numChunks).map fun s =>
    phase1Iter sz codeAll idxTop uSrc uDst workK copyAnc regB
      hC_disj h_pt h_pd h_st h_sd h_td h_dc h_bc h_ct s).flatten
  step0 ++ loop

/-! ### Resource bounds and wire support of `phase1BlocksOn` -/

theorem phase1BlocksOn_props {N B d ℓ_k : ℕ} (hB : 1 ≤ B) (hk_le : 2 ^ ℓ_k ≤ d)
    (sz : Fin B → ℕ) (codeAll : Fin d → (j : Fin B) → Fin (sz j))
    (idxTop : Fin (Nat.clog 2 d - ℓ_k) ↪ Fin N)
    (idxLow : Fin ℓ_k ↪ Fin N)
    (uSrc uDst workK : Fin (2 ^ ℓ_k) ↪ Fin N)
    (copyAnc : Fin B → Fin (2 ^ ℓ_k) ↪ Fin N)
    (regB : (j : Fin B) → Fin (sz j) ↪ Fin N)
    (hB_disj : ∀ j1 j2 l1 l2, regB j1 l1 = regB j2 l2 → j1 = j2)
    (hC_disj : ∀ j1 j2 r1 r2, copyAnc j1 r1 = copyAnc j2 r2 → j1 = j2)
    (h_lt : ∀ i r, idxLow i ≠ workK r)
    (h_pt : ∀ i r, idxTop i ≠ workK r)
    (h_pd : ∀ i r, idxTop i ≠ uDst r)
    (h_st : ∀ r1 r2, uSrc r1 ≠ workK r2)
    (h_sd : ∀ r1 r2, uSrc r1 ≠ uDst r2)
    (h_td : ∀ r1 r2, workK r1 ≠ uDst r2)
    (h_dc : ∀ r1 j r2, uDst r1 ≠ copyAnc j r2)
    (h_bc : ∀ j1 l j2 r, regB j1 l ≠ copyAnc j2 r)
    (h_ct : ∀ j r1 r2, copyAnc j r1 ≠ workK r2) :
    let k := 2 ^ ℓ_k
    let ℓ_n := Nat.clog 2 d
    let p := ℓ_n - ℓ_k
    let C := phase1BlocksOn sz codeAll idxTop idxLow uSrc uDst workK copyAnc regB
      hC_disj h_lt h_pt h_pd h_st h_sd h_td h_dc h_bc h_ct
    IsElementary C ∧
    (∀ w, CircuitTouches C w →
      (∃ i, idxTop i = w) ∨ (∃ i, idxLow i = w) ∨ (∃ r, uSrc r = w) ∨ (∃ r, uDst r = w) ∨
      (∃ r, workK r = w) ∨ (∃ j r, copyAnc j r = w) ∨ (∃ j l, regB j l = w)) ∧
    circuitSize C ≤ 20034 * B * d + 10008 * d * ℓ_n / k ∧
    circuitDepth C ≤ 100 * ℓ_k + 4 + ((d + k - 1) / k) *
      (5402 * Nat.clog 2 (p + 1) + 5404 * Nat.clog 2 (B + 1) + 12 * ℓ_k + 5698) := by
  intro k ℓ_n p C
  have hk_pos : 1 ≤ k := Nat.one_le_pow _ _ (by omega)
  have hclog_k : Nat.clog 2 k = ℓ_k := Nat.clog_pow 2 ℓ_k (by omega)
  set numChunks := (d + k - 1) / k
  have hchunks_mul : numChunks * k ≤ 2 * d := by
    have h1 : numChunks * k ≤ d + k - 1 := Nat.div_mul_le_self (d + k - 1) k
    omega
  set step0 := dagger (unaryToBinaryOn uSrc idxLow workK h_st (fun i r => h_lt i r))
  set iter := fun s => phase1Iter sz codeAll idxTop uSrc uDst workK copyAnc regB
    hC_disj h_pt h_pd h_st h_sd h_td h_dc h_bc h_ct s
  set loop := ((List.range numChunks).map iter).flatten
  have hCdef : C = step0 ++ loop := rfl
  have h0 := unaryToBinaryOn_props uSrc idxLow workK h_st (fun i r => h_lt i r)
  have hiter_props : ∀ s,
      IsElementary (iter s) ∧
      (∀ w, CircuitTouches (iter s) w →
        (∃ i, idxTop i = w) ∨ (∃ r, uSrc r = w) ∨ (∃ r, uDst r = w) ∨
        (∃ r, workK r = w) ∨ (∃ j r, copyAnc j r = w) ∨ (∃ j l, regB j l = w)) ∧
      circuitSize (iter s) ≤ 5004 * p + 9967 * B * k ∧
      circuitDepth (iter s) ≤
        5402 * Nat.clog 2 (p + 1) + 5404 * Nat.clog 2 (B + 1) + 12 * ℓ_k + 5698 := by
    intro s
    have h1 := encodeUnaryOn_props hk_pos idxTop uSrc workK uDst h_pt h_pd h_st h_sd h_td s
    have h2 := u2nrBlocksOn_props hB (Nat.min_le_left (2 ^ ℓ_k) (d - s * 2 ^ ℓ_k)) sz
      (phase1ChunkCode (k := 2 ^ ℓ_k) sz codeAll s) uDst regB copyAnc workK
      hB_disj hC_disj h_dc (fun r1 r2 => (h_td r2 r1).symm) h_bc h_ct
    refine ⟨isElementary_append.mpr ⟨h1.1, h2.1⟩, ?_, ?_, ?_⟩
    · intro w hw
      rcases (circuitTouches_append _ _ w).mp hw with hw1 | hw2
      · rcases h1.2.1 w hw1 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases h2.2.1 w hw2 with h | h | h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · have h1sz := h1.2.2.1
      have h2sz := h2.2.2.1
      have hBk : 0 < B * k := Nat.mul_pos hB hk_pos
      have hkBk : k ≤ B * k := Nat.le_mul_of_pos_left k hB
      have h9967 : 97 * k + 2430 + 7440 * B * k ≤ 9967 * B * k := by
        have h2430 : 2430 ≤ 2430 * (B * k) := by omega
        have h97 : 97 * k ≤ 97 * (B * k) := Nat.mul_le_mul_left 97 hkBk
        have hmul : 97 * (B * k) + 2430 * (B * k) + 7440 * B * k = 9967 * B * k := by ring
        omega
      dsimp only [iter, phase1Iter]
      rw [circuitSize_append]
      exact le_trans (Nat.add_le_add h1sz h2sz) (by dsimp only [k, p, ℓ_n] at h9967 ⊢; omega)
    · have h1dp := h1.2.2.2
      have h2dp := h2.2.2.2
      rw [hclog_k] at h1dp h2dp
      dsimp only [iter, phase1Iter]
      exact le_trans (circuitDepth_append_le _ _)
        (le_trans (Nat.add_le_add h1dp h2dp) (by dsimp only [k, p, ℓ_n] at *; omega))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hCdef]
    refine isElementary_append.mpr ⟨isElementary_dagger h0.1, ?_⟩
    refine isElementary_flatten.mpr fun D hD => ?_
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hD
    exact (hiter_props s).1
  · intro w hw
    rw [hCdef] at hw
    rcases (circuitTouches_append _ _ w).mp hw with hw0 | hwl
    · rw [circuitTouches_dagger] at hw0
      rcases h0.2.1 w hw0 with h | h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · obtain ⟨D, hD, hwD⟩ := (circuitTouches_flatten _ w).mp hwl
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hD
      rcases (hiter_props s).2.1 w hwD with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · rw [hCdef, circuitSize_append, circuitSize_dagger]
    have hloop_sz := circuitSize_flatten_map_p1 (List.range numChunks) iter
      (5004 * p + 9967 * B * k) (fun s _ => (hiter_props s).2.2.1)
    rw [List.length_range] at hloop_sz
    have hmul_p : numChunks * (5004 * p) ≤ 10008 * d * ℓ_n / k := by
      rw [Nat.le_div_iff_mul_le hk_pos]
      have h1 : numChunks * (5004 * p) * k = (numChunks * k) * (5004 * p) := by ring
      have h2 : (numChunks * k) * (5004 * p) ≤ (2 * d) * (5004 * ℓ_n) :=
        Nat.mul_le_mul hchunks_mul (Nat.mul_le_mul_left 5004 (Nat.sub_le _ _))
      have h3 : (2 * d) * (5004 * ℓ_n) = 10008 * d * ℓ_n := by ring
      omega
    have hmul_B : numChunks * (9967 * B * k) ≤ 19934 * B * d := by
      have h1 : numChunks * (9967 * B * k) = 9967 * B * (numChunks * k) := by ring
      have h2 : 9967 * B * (numChunks * k) ≤ 9967 * B * (2 * d) :=
        Nat.mul_le_mul_left _ hchunks_mul
      have h3 : 9967 * B * (2 * d) = 19934 * B * d := by ring
      omega
    have h0_sz : circuitSize (unaryToBinaryOn uSrc idxLow workK h_st (fun i r => h_lt i r)) ≤
        100 * B * d := by
      have h1 := h0.2.2.1
      have h2 : 100 * k ≤ 100 * d := Nat.mul_le_mul_left 100 hk_le
      have h3 : 100 * d ≤ 100 * B * d := by
        have := Nat.mul_le_mul_right d hB; nlinarith
      omega
    have hdist : numChunks * (5004 * p + 9967 * B * k) =
        numChunks * (5004 * p) + numChunks * (9967 * B * k) := by ring
    have hadd : 100 * B * d + 19934 * B * d = 20034 * B * d := by ring
    dsimp only [step0, loop]; omega
  · rw [hCdef]
    have hd_app := circuitDepth_append_le step0 loop
    have hd0 : circuitDepth step0 ≤ 100 * ℓ_k + 4 := by
      dsimp only [step0]; rw [circuitDepth_dagger]; exact h0.2.2.2
    have hloop_dp := circuitDepth_flatten_map_p1 (List.range numChunks) iter
      (5402 * Nat.clog 2 (p + 1) + 5404 * Nat.clog 2 (B + 1) + 12 * ℓ_k + 5698)
      (fun s _ => (hiter_props s).2.2.2)
    rw [List.length_range] at hloop_dp
    have hd_loop : circuitDepth loop ≤ numChunks *
        (5402 * Nat.clog 2 (p + 1) + 5404 * Nat.clog 2 (B + 1) + 12 * ℓ_k + 5698) := hloop_dp
    omega

/-! ### Exact basis-state evaluation of `phase1BlocksOn` -/

theorem eval_phase1BlocksOn {N B d ℓ_k : ℕ} (hB : 1 ≤ B) (hd : 1 ≤ d) (hk_le : 2 ^ ℓ_k ≤ d)
    (sz : Fin B → ℕ) (codeAll : Fin d → (j : Fin B) → Fin (sz j))
    (hcodeAll_inj : Function.Injective codeAll)
    (idxTop : Fin (Nat.clog 2 d - ℓ_k) ↪ Fin N)
    (idxLow : Fin ℓ_k ↪ Fin N)
    (uSrc uDst workK : Fin (2 ^ ℓ_k) ↪ Fin N)
    (copyAnc : Fin B → Fin (2 ^ ℓ_k) ↪ Fin N)
    (regB : (j : Fin B) → Fin (sz j) ↪ Fin N)
    (hB_disj : ∀ j1 j2 l1 l2, regB j1 l1 = regB j2 l2 → j1 = j2)
    (hC_disj : ∀ j1 j2 r1 r2, copyAnc j1 r1 = copyAnc j2 r2 → j1 = j2)
    (h_pl : ∀ i1 i2, idxTop i1 ≠ idxLow i2)
    (h_ps : ∀ i r, idxTop i ≠ uSrc r)
    (h_pd : ∀ i r, idxTop i ≠ uDst r)
    (h_pt : ∀ i r, idxTop i ≠ workK r)
    (h_pc : ∀ i j r, idxTop i ≠ copyAnc j r)
    (h_pb : ∀ i j l, idxTop i ≠ regB j l)
    (h_ls : ∀ i r, idxLow i ≠ uSrc r)
    (h_ld : ∀ i r, idxLow i ≠ uDst r)
    (h_lt : ∀ i r, idxLow i ≠ workK r)
    (h_lc : ∀ i j r, idxLow i ≠ copyAnc j r)
    (h_lb : ∀ i j l, idxLow i ≠ regB j l)
    (h_sd : ∀ r1 r2, uSrc r1 ≠ uDst r2)
    (h_st : ∀ r1 r2, uSrc r1 ≠ workK r2)
    (h_sc : ∀ r1 j r2, uSrc r1 ≠ copyAnc j r2)
    (h_sb : ∀ r j l, uSrc r ≠ regB j l)
    (h_td : ∀ r1 r2, workK r1 ≠ uDst r2)
    (h_dc : ∀ r1 j r2, uDst r1 ≠ copyAnc j r2)
    (h_db : ∀ r j l, uDst r ≠ regB j l)
    (h_ct : ∀ j r1 r2, copyAnc j r1 ≠ workK r2)
    (h_bt : ∀ j l r, regB j l ≠ workK r)
    (h_bc : ∀ j1 l j2 r, regB j1 l ≠ copyAnc j2 r)
    (x : Fin N → Bool) (i : Fin d)
    (hTop : ∀ t, x (idxTop t) = natToBitString (Nat.clog 2 d - ℓ_k) (i.val / 2 ^ ℓ_k) t)
    (hLow : ∀ l, x (idxLow l) = natToBitString ℓ_k (i.val % 2 ^ ℓ_k) l)
    (hSrc : ∀ r, x (uSrc r) = false)
    (hDst : ∀ r, x (uDst r) = false)
    (hWork : ∀ r, x (workK r) = false)
    (hCopy : ∀ j r, x (copyAnc j r) = false)
    (hRegB : ∀ j l, x (regB j l) = false) :
    Circuit.eval (phase1BlocksOn sz codeAll idxTop idxLow uSrc uDst workK copyAnc regB
        hC_disj h_lt h_pt h_pd h_st h_sd h_td h_dc h_bc h_ct) (ket x) =
      ket (fun w =>
        if ∃ t, idxTop t = w then false
        else if ∃ l, idxLow l = w then false
        else if h : ∃ j : Fin B, ∃ l : Fin (sz j), regB j l = w then
          decide (codeAll i (Classical.choose h) = Classical.choose (Classical.choose_spec h))
        else x w) := by
  let k := 2 ^ ℓ_k
  let ℓ_n := Nat.clog 2 d
  let p := ℓ_n - ℓ_k
  have hk_pos : 1 ≤ k := Nat.one_le_pow _ _ (by omega)
  have hℓk_le : ℓ_k ≤ ℓ_n := by
    have h1 : 2 ^ ℓ_k ≤ 2 ^ ℓ_n := le_trans hk_le (Nat.le_pow_clog (by omega) d)
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h1
  have hpow_split : 2 ^ p * k = 2 ^ ℓ_n := by
    dsimp only [k, p]; rw [← pow_add, Nat.sub_add_cancel hℓk_le]
  have hd_le_pow : d ≤ 2 ^ ℓ_n := Nat.le_pow_clog (by omega) d
  let numChunks := (d + k - 1) / k
  have hnum_le_pow : numChunks ≤ 2 ^ p := by
    have h1 : d + k - 1 < (2 ^ p + 1) * k := by rw [Nat.add_mul, one_mul, hpow_split]; omega
    have h2 : numChunks < 2 ^ p + 1 := Nat.div_lt_of_lt_mul (mul_comm k (2 ^ p + 1) ▸ h1)
    omega
  have hi_div_lt_num : i.val / k < numChunks := by
    have h1 : i.val / k < (d + k - 1) / k := by
      have hmul : (i.val / k + 1) * k ≤ d + k - 1 := by
        have hdm := Nat.div_add_mod i.val k
        have : i.val / k * k ≤ i.val := by rw [mul_comm]; exact Nat.mul_div_le i.val k
        rw [Nat.add_mul, one_mul]; omega
      exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hk_pos).mpr hmul)
    exact h1
  have hi_div_lt_pow : i.val / k < 2 ^ p := lt_of_lt_of_le hi_div_lt_num hnum_le_pow
  -- Target pre-processing state (after Step 0) and post-processing state (after chunk `i/k`)
  let stPre : Fin N → Bool := fun w =>
    if ∃ l, idxLow l = w then false
    else if h : ∃ r : Fin (2 ^ ℓ_k), uSrc r = w then decide ((Classical.choose h).val = i.val % k)
    else x w
  let stPost : Fin N → Bool := fun w =>
    if ∃ t, idxTop t = w then false
    else if ∃ l, idxLow l = w then false
    else if h : ∃ j : Fin B, ∃ l : Fin (sz j), regB j l = w then
      decide (codeAll i (Classical.choose h) = Classical.choose (Classical.choose_spec h))
    else x w
  let iter := fun s => phase1Iter sz codeAll idxTop uSrc uDst workK copyAnc regB
    hC_disj h_pt h_pd h_st h_sd h_td h_dc h_bc h_ct s
  -- Step 0 evaluation
  have hstep0 : Circuit.eval
      (dagger (unaryToBinaryOn uSrc idxLow workK h_st (fun a r => h_lt a r))) (ket x) =
      ket stPre :=
    eval_dagger_unaryToBinaryOn uSrc idxLow workK (fun r l => (h_ls l r).symm) h_st
      (fun a r => h_lt a r) x (i.val % k) (Nat.mod_lt _ hk_pos) hSrc hLow hWork
  -- Helper values of `stPre` and `stPost`
  have hPre_top : ∀ t, stPre (idxTop t) = natToBitString p (i.val / k) t := fun t => by
    have hnl : ¬∃ l, idxLow l = idxTop t := fun ⟨l, h⟩ => h_pl t l h.symm
    have hns : ¬∃ r, uSrc r = idxTop t := fun ⟨r, h⟩ => h_ps t r h.symm
    dsimp only [stPre]; simp only [hnl, ↓reduceIte, hns, ↓reduceDIte, hTop t]; rfl
  have hPre_src : ∀ r, stPre (uSrc r) = decide (r.val = i.val % k) := fun r => by
    have hnl : ¬∃ l, idxLow l = uSrc r := fun ⟨l, h⟩ => h_ls l r h
    have hex : ∃ r' : Fin (2 ^ ℓ_k), uSrc r' = uSrc r := ⟨r, rfl⟩
    have hch : Classical.choose hex = r := uSrc.injective (Classical.choose_spec hex)
    dsimp only [stPre]; simp only [hnl, ↓reduceIte, hex, ↓reduceDIte, hch]
  have hPre_dst : ∀ r, stPre (uDst r) = false := fun r => by
    have hnl : ¬∃ l, idxLow l = uDst r := fun ⟨l, h⟩ => h_ld l r h
    have hns : ¬∃ r', uSrc r' = uDst r := fun ⟨r', h⟩ => h_sd r' r h
    dsimp only [stPre]; simp only [hnl, ↓reduceIte, hns, ↓reduceDIte, hDst r]
  have hPre_work : ∀ r, stPre (workK r) = false := fun r => by
    have hnl : ¬∃ l, idxLow l = workK r := fun ⟨l, h⟩ => h_lt l r h
    have hns : ¬∃ r', uSrc r' = workK r := fun ⟨r', h⟩ => h_st r' r h
    dsimp only [stPre]; simp only [hnl, ↓reduceIte, hns, ↓reduceDIte, hWork r]
  have hPre_copy : ∀ j r, stPre (copyAnc j r) = false := fun j r => by
    have hnl : ¬∃ l, idxLow l = copyAnc j r := fun ⟨l, h⟩ => h_lc l j r h
    have hns : ¬∃ r', uSrc r' = copyAnc j r := fun ⟨r', h⟩ => h_sc r' j r h
    dsimp only [stPre]; simp only [hnl, ↓reduceIte, hns, ↓reduceDIte, hCopy j r]
  have hPre_regB : ∀ j l, stPre (regB j l) = false := fun j l => by
    have hnl : ¬∃ l', idxLow l' = regB j l := fun ⟨l', h⟩ => h_lb l' j l h
    have hns : ¬∃ r', uSrc r' = regB j l := fun ⟨r', h⟩ => h_sb r' j l h
    dsimp only [stPre]; simp only [hnl, ↓reduceIte, hns, ↓reduceDIte, hRegB j l]
  have hPost_top : ∀ t, stPost (idxTop t) = false := fun t => by
    have hex : ∃ t', idxTop t' = idxTop t := ⟨t, rfl⟩
    dsimp only [stPost]; simp only [hex, ↓reduceIte]
  have hPost_dst : ∀ r, stPost (uDst r) = false := fun r => by
    have hnt : ¬∃ t, idxTop t = uDst r := fun ⟨t, h⟩ => h_pd t r h
    have hnl : ¬∃ l, idxLow l = uDst r := fun ⟨l, h⟩ => h_ld l r h
    have hnb : ¬∃ j l, regB j l = uDst r := fun ⟨j, l, h⟩ => h_db r j l h.symm
    dsimp only [stPost]; simp only [hnt, hnl, ↓reduceIte, hnb, ↓reduceDIte, hDst r]
  have hPost_work : ∀ r, stPost (workK r) = false := fun r => by
    have hnt : ¬∃ t, idxTop t = workK r := fun ⟨t, h⟩ => h_pt t r h
    have hnl : ¬∃ l, idxLow l = workK r := fun ⟨l, h⟩ => h_lt l r h
    have hnb : ¬∃ j l, regB j l = workK r := fun ⟨j, l, h⟩ => h_bt j l r h
    dsimp only [stPost]; simp only [hnt, hnl, ↓reduceIte, hnb, ↓reduceDIte, hWork r]
  have hPost_copy : ∀ j r, stPost (copyAnc j r) = false := fun j r => by
    have hnt : ¬∃ t, idxTop t = copyAnc j r := fun ⟨t, h⟩ => h_pc t j r h
    have hnl : ¬∃ l, idxLow l = copyAnc j r := fun ⟨l, h⟩ => h_lc l j r h
    have hnb : ¬∃ j' l, regB j' l = copyAnc j r := fun ⟨j', l, h⟩ => h_bc j' l j r h
    dsimp only [stPost]; simp only [hnt, hnl, ↓reduceIte, hnb, ↓reduceDIte, hCopy j r]
  have hPost_regB : ∀ j l, stPost (regB j l) = decide (codeAll i j = l) := fun j l => by
    have hnt : ¬∃ t, idxTop t = regB j l := fun ⟨t, h⟩ => h_pb t j l h
    have hnl : ¬∃ l', idxLow l' = regB j l := fun ⟨l', h⟩ => h_lb l' j l h
    have hex : ∃ j' l', regB j' l' = regB j l := ⟨j, l, rfl⟩
    have hsig := regB_eq_sigma regB hB_disj (Classical.choose_spec (Classical.choose_spec hex))
    dsimp only [stPost]; simp only [hnt, hnl, ↓reduceIte, hex, ↓reduceDIte]
    exact congrArg (fun q : Σ j : Fin B, Fin (sz j) => decide (codeAll i q.1 = q.2)) hsig
  -- Effect of a single iteration `s < numChunks` on `stPre` and `stPost`
  have hiter_lt : ∀ s < numChunks, s < i.val / k →
    Circuit.eval (iter s) (ket stPre) = ket stPre := by
    intro s hs hlt
    have hs_pow : s < 2 ^ p := lt_of_lt_of_le hs hnum_le_pow
    dsimp only [iter, phase1Iter]
    rw [Circuit.eval_append]
    have hne : ¬∀ t : Fin p, stPre (idxTop t) = natToBitString p s t := by
      intro hall
      have hfun : natToBitString p (i.val / k) = natToBitString p s :=
        funext fun t => (hPre_top t).symm.trans (hall t)
      have heq : i.val / k = s := by
        rw [← bitStringToNat_natToBitString hi_div_lt_pow,
          ← bitStringToNat_natToBitString hs_pow, hfun]
      omega
    rw [eval_encodeUnaryOn_other hk_pos idxTop uSrc workK uDst h_pt h_pd h_st h_sd h_td s
      stPre hne hPre_work hPre_dst]
    exact eval_u2nrBlocksOn_fix (Nat.min_le_left k (d - s * k)) sz
      (phase1ChunkCode (k := k) sz codeAll s) uDst regB copyAnc workK
      hB_disj hC_disj h_dc (fun r1 r2 => (h_td r2 r1).symm) h_bc h_ct stPre
      hPre_dst hPre_copy hPre_work (fun _ => ⟨⟨0, hB⟩, hPre_regB _ _⟩)
  have hiter_eq : Circuit.eval (iter (i.val / k)) (ket stPre) = ket stPost := by
    set s := i.val / k
    dsimp only [iter, phase1Iter]
    rw [Circuit.eval_append]
    let iMod : Fin k := ⟨i.val % k, Nat.mod_lt _ hk_pos⟩
    have hPre_src' : ∀ r : Fin k, stPre (uSrc r) = decide (r = iMod) := fun r => by
      rw [hPre_src r]; simp [iMod, Fin.ext_iff]
    rw [eval_encodeUnaryOn_match hk_pos idxTop uSrc workK uDst h_ps h_pt h_pd h_st h_sd h_td s
      stPre iMod hPre_top hPre_src' hPre_work hPre_dst]
    have hi_chunk : i.val % k < phase1ChunkSize d k s := by
      dsimp only [phase1ChunkSize, s]
      have hdm := Nat.div_add_mod i.val k
      have h1 : i.val / k * k + i.val % k = i.val := by rw [mul_comm]; exact hdm
      exact lt_min (Nat.mod_lt _ hk_pos) (by omega)
    let iC : Fin (phase1ChunkSize d k s) := ⟨i.val % k, hi_chunk⟩
    let stMid : Fin N → Bool := fun w =>
      if ∃ t, idxTop t = w then false
      else if ∃ r, uSrc r = w then false
      else if h : ∃ r : Fin (2 ^ ℓ_k), uDst r = w then decide (Classical.choose h = iMod)
      else stPre w
    change Circuit.eval _ (ket stMid) = ket stPost
    have hMid_dst : ∀ r : Fin (2 ^ ℓ_k), stMid (uDst r) = decide (r.val = iC.val) := fun r => by
      have hnt : ¬∃ t, idxTop t = uDst r := fun ⟨t, h⟩ => h_pd t r h
      have hns : ¬∃ r', uSrc r' = uDst r := fun ⟨r', h⟩ => h_sd r' r h
      have hex : ∃ r', uDst r' = uDst r := ⟨r, rfl⟩
      have hch : Classical.choose hex = r := uDst.injective (Classical.choose_spec hex)
      dsimp only [stMid]; simp only [hnt, hns, ↓reduceIte, hex, ↓reduceDIte, hch]
      simp [iMod, iC, Fin.ext_iff]
    have hMid_regB : ∀ j l, stMid (regB j l) = false := fun j l => by
      have hnt : ¬∃ t, idxTop t = regB j l := fun ⟨t, h⟩ => h_pb t j l h
      have hns : ¬∃ r, uSrc r = regB j l := fun ⟨r, h⟩ => h_sb r j l h
      have hnd : ¬∃ r, uDst r = regB j l := fun ⟨r, h⟩ => h_db r j l h
      dsimp only [stMid]; simp only [hnt, hns, ↓reduceIte, hnd, ↓reduceDIte, hPre_regB j l]
    have hMid_copy : ∀ j r, stMid (copyAnc j r) = false := fun j r => by
      have hnt : ¬∃ t, idxTop t = copyAnc j r := fun ⟨t, h⟩ => h_pc t j r h
      have hns : ¬∃ r', uSrc r' = copyAnc j r := fun ⟨r', h⟩ => h_sc r' j r h
      have hnd : ¬∃ r', uDst r' = copyAnc j r := fun ⟨r', h⟩ => h_dc r' j r h
      dsimp only [stMid]; simp only [hnt, hns, ↓reduceIte, hnd, ↓reduceDIte, hPre_copy j r]
    have hMid_work : ∀ r, stMid (workK r) = false := fun r => by
      have hnt : ¬∃ t, idxTop t = workK r := fun ⟨t, h⟩ => h_pt t r h
      have hns : ¬∃ r', uSrc r' = workK r := fun ⟨r', h⟩ => h_st r' r h
      have hnd : ¬∃ r', uDst r' = workK r := fun ⟨r', h⟩ => h_td r r' h.symm
      dsimp only [stMid]; simp only [hnt, hns, ↓reduceIte, hnd, ↓reduceDIte, hPre_work r]
    have hu2 := eval_u2nrBlocksOn_match (Nat.min_le_left (2 ^ ℓ_k) (d - s * 2 ^ ℓ_k)) sz
      (phase1ChunkCode (k := 2 ^ ℓ_k) sz codeAll s) (phase1ChunkCode_inj sz codeAll hcodeAll_inj s)
      uDst regB copyAnc workK hB_disj hC_disj h_db h_dc (fun r1 r2 => (h_td r2 r1).symm)
      h_bc h_bt h_ct stMid iC hMid_dst hMid_regB hMid_copy hMid_work
    refine hu2.trans ?_
    have hcode_iC : phase1ChunkCode (k := k) sz codeAll s iC = codeAll i := by
      funext j; dsimp only [phase1ChunkCode, iC, s]
      have hdm : i.val / k * k + i.val % k = i.val := by
        rw [mul_comm]; exact Nat.div_add_mod i.val k
      congr 1; exact Fin.ext hdm
    congr 1; funext w
    by_cases hwD : ∃ r : Fin (2 ^ ℓ_k), uDst r = w
    · obtain ⟨r, rfl⟩ := hwD
      have hex : ∃ r', uDst r' = uDst r := ⟨r, rfl⟩
      simp only [hex, ↓reduceIte, hPost_dst r]
    · simp only [hwD, ↓reduceIte]
      by_cases hwB : ∃ j : Fin B, ∃ l : Fin (sz j), regB j l = w
      · obtain ⟨j, l, rfl⟩ := hwB
        have hex : ∃ j' l', regB j' l' = regB j l := ⟨j, l, rfl⟩
        have hsig := regB_eq_sigma regB hB_disj (Classical.choose_spec (Classical.choose_spec hex))
        simp only [hex, ↓reduceDIte, hPost_regB j l]
        rw [hcode_iC]
        exact congrArg (fun q : Σ j : Fin B, Fin (sz j) => decide (codeAll i q.1 = q.2)) hsig
      · simp only [hwB, ↓reduceDIte]
        dsimp only [stMid, stPost, stPre]
        by_cases hwT : ∃ t, idxTop t = w
        · simp only [hwT, ↓reduceIte]
        · simp only [hwT, ↓reduceIte]
          by_cases hwS : ∃ r : Fin (2 ^ ℓ_k), uSrc r = w
          · obtain ⟨r, rfl⟩ := hwS
            have hnl : ¬∃ l, idxLow l = uSrc r := fun ⟨l, h⟩ => h_ls l r h
            have hex : ∃ r', uSrc r' = uSrc r := ⟨r, rfl⟩
            simp only [hex, hnl, ↓reduceIte, hwB, ↓reduceDIte, hSrc r]
          · simp only [hwS, hwD, ↓reduceIte, ↓reduceDIte]
            by_cases hwL : ∃ l, idxLow l = w
            · simp only [hwL, ↓reduceIte]
            · simp only [hwL, ↓reduceIte, hwB, ↓reduceDIte]
  have hiter_gt : ∀ s < numChunks, i.val / k < s →
      Circuit.eval (iter s) (ket stPost) = ket stPost := by
    intro s hs hgt
    have hs_pow : s < 2 ^ p := lt_of_lt_of_le hs hnum_le_pow
    have h0_pow : 0 < 2 ^ p := Nat.one_le_pow _ _ (by omega)
    dsimp only [iter, phase1Iter]
    rw [Circuit.eval_append]
    have hne : ¬∀ t : Fin p, stPost (idxTop t) = natToBitString p s t := by
      intro hall
      have hfun : natToBitString p 0 = natToBitString p s :=
        funext fun t => by rw [natToBitString_zero, ← hPost_top t, hall t]
      have heq : 0 = s := by
        rw [← bitStringToNat_natToBitString h0_pow,
          ← bitStringToNat_natToBitString hs_pow, hfun]
      have hs_pos : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
      omega
    rw [eval_encodeUnaryOn_other hk_pos idxTop uSrc workK uDst h_pt h_pd h_st h_sd h_td s
      stPost hne hPost_work hPost_dst]
    refine eval_u2nrBlocksOn_fix (Nat.min_le_left (2 ^ ℓ_k) (d - s * 2 ^ ℓ_k)) sz
      (phase1ChunkCode (k := 2 ^ ℓ_k) sz codeAll s) uDst regB copyAnc workK
      hB_disj hC_disj h_dc (fun r1 r2 => (h_td r2 r1).symm) h_bc h_ct stPost
      hPost_dst hPost_copy hPost_work ?_
    intro t
    have ht_lt : t.val < min k (d - s * k) := t.isLt
    let idxT : Fin d := ⟨s * k + t.val, by omega⟩
    have hidx_ne : idxT ≠ i := by
      intro heq
      have hv : s * k + t.val = i.val := congrArg Fin.val heq
      have hlt_k : t.val < k := lt_of_lt_of_le t.isLt (Nat.min_le_left _ _)
      have hdiv : (s * k + t.val) / k = s := by
        have hcomm : s * k + t.val = k * s + t.val := by ring
        rw [hcomm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hlt_k, add_zero]
      rw [hv] at hdiv
      omega
    have hcode_ne : codeAll i ≠ codeAll idxT := fun h => hidx_ne (hcodeAll_inj h).symm
    have hex_j : ∃ j : Fin B, codeAll i j ≠ codeAll idxT j := by
      by_contra hall; push Not at hall; exact hcode_ne (funext hall)
    obtain ⟨j, hj⟩ := hex_j
    refine ⟨j, ?_⟩
    rw [hPost_regB j _]
    exact decide_eq_false hj
  -- Loop invariant by induction on `m ≤ numChunks`
  have hloop_inv : ∀ m ≤ numChunks,
      Circuit.eval (((List.range m).map iter).flatten) (ket stPre) =
        if i.val / k < m then ket stPost else ket stPre := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton, Circuit.eval_append, ih (by omega)]
      by_cases hlt : i.val / k < m
      · have hlt' : i.val / k < m + 1 := by omega
        simp only [hlt, hlt', ↓reduceIte]
        exact hiter_gt m (by omega) hlt
      · by_cases heq : i.val / k = m
        · have hlt' : i.val / k < m + 1 := by omega
          simp only [hlt, hlt', ↓reduceIte]
          rw [← heq]; exact hiter_eq
        · have hlt' : ¬i.val / k < m + 1 := by omega
          simp only [hlt, hlt', ↓reduceIte]
          exact hiter_lt m (by omega) (by omega)
  dsimp only [phase1BlocksOn]
  rw [Circuit.eval_append, hstep0, hloop_inv numChunks le_rfl]
  simp only [hi_div_lt_num, ↓reduceIte]
  rfl

/-! ### Standalone Lemma 5 (`lemma:phase1`, `main.tex:314-316`) -/

/-- **Lemma 5** (`lemma:phase1`, `main.tex:314-316`): given `r > 0` dividing `n > 0`, a power of
two `k = 2^{ℓ_k}` with `0 < k ≤ d`, and an `n`-qubit `d`-sparse state `ψ`, there exists an
elementary quantum circuit `C` on `⌈log₂ d⌉ + 4 k + n k / r + n 2^r / r` qubits of depth
`O(d log(nk) / k)` and size `O(nd / r + d log d / k)` implementing **Phase 1** (`Eq. (equ:workflow)`
and **Algorithm 1**):
`∑_{i=0}^{d-1} α_i |i⟩_{⌈log₂ d⌉} |0⟩_{rest} ↦ ∑_{i=0}^{d-1} α_i |0⟩_{prefix} |nr(q_i)⟩_{n2^r/r}`.
-/
theorem phase1_exists {n r d ℓ_k : ℕ} (hn : 0 < n) (hr : 0 < r) (hdvd : r ∣ n)
    (hk_le : 2 ^ ℓ_k ≤ d) (ψ : SparseState n d) :
    let ℓ_n := Nat.clog 2 d
    let k := 2 ^ ℓ_k
    let B := n / r
    let L := B * 2 ^ r
    let N := ℓ_n + 4 * k + B * k + L
    ∃ C : Circuit N,
      IsElementary C ∧
      circuitSize C ≤ 20034 * B * d + 10008 * d * ℓ_n / k ∧
      circuitDepth C ≤ 33240 * (d * (Nat.clog 2 (n * k) + 1)) / k ∧
      Circuit.eval C (∑ i : Fin d, ψ.amp i • ket (fun q : Fin N =>
          if h : q.val < ℓ_n then natToBitString ℓ_n i.val ⟨q.val, h⟩ else false)) =
        ∑ i : Fin d, ψ.amp i • ket (fun q : Fin N =>
          if h : ℓ_n + 4 * k + B * k ≤ q.val then
            nrUnaryEncode n r hr hdvd (ψ.basis i)
              ⟨q.val - (ℓ_n + 4 * k + B * k), by
                have hq := q.isLt
                dsimp only [N, L] at hq
                dsimp only [B] at h hq ⊢
                omega⟩
          else false) := by
  intro ℓ_n k B L N
  have hd : 1 ≤ d := ψ.pos_d
  have hB : 1 ≤ B := Nat.div_pos (Nat.le_of_dvd hn hdvd) hr
  have hk_pos : 1 ≤ k := Nat.one_le_pow _ _ (by omega)
  have hℓk_le : ℓ_k ≤ ℓ_n := by
    have h1 : 2 ^ ℓ_k ≤ 2 ^ ℓ_n := le_trans hk_le (Nat.le_pow_clog (by omega) d)
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h1
  let p := ℓ_n - ℓ_k
  have hp_add : p + ℓ_k = ℓ_n := Nat.sub_add_cancel hℓk_le
  let sz : Fin B → ℕ := fun _ => 2 ^ r
  have hj_bound : ∀ j : Fin B, (j.val + 1) * r ≤ n := fun j =>
    calc (j.val + 1) * r ≤ B * r := Nat.mul_le_mul_right r j.isLt
      _ = n := Nat.div_mul_cancel hdvd
  let codeAll : Fin d → (j : Fin B) → Fin (sz j) := fun i j =>
    ⟨bitStringToNat (bitSlice (ψ.basis i) (j.val * r) ((j.val + 1) * r) (hj_bound j)),
      by simpa [sz, Nat.add_mul, one_mul] using
        bitStringToNat_lt (bitSlice (ψ.basis i) (j.val * r) ((j.val + 1) * r) (hj_bound j))⟩
  have hcodeAll_inj : Function.Injective codeAll := by
    intro i1 i2 h
    apply ψ.basis.injective
    funext idx
    have hj_lt : idx.val / r < B := by
      have h1 : idx.val < r * B := by rw [mul_comm, Nat.div_mul_cancel hdvd]; exact idx.isLt
      exact Nat.div_lt_of_lt_mul h1
    let j : Fin B := ⟨idx.val / r, hj_lt⟩
    have hval := congrArg Fin.val (congrFun h j)
    dsimp only [codeAll] at hval
    have hslice := bitStringToNat_injective hval
    have hmod_lt : idx.val % r < (j.val + 1) * r - j.val * r := by
      have : (j.val + 1) * r - j.val * r = r := by rw [Nat.add_mul, one_mul]; omega
      rw [this]; exact Nat.mod_lt idx.val hr
    have hbit := congrFun hslice ⟨idx.val % r, hmod_lt⟩
    rw [bitSlice_get, bitSlice_get] at hbit
    have hdm : j.val * r + idx.val % r = idx.val := by
      dsimp only [j]; rw [mul_comm]; exact Nat.div_add_mod idx.val r
    have hidx_eq : (⟨j.val * r + idx.val % r, by omega⟩ : Fin n) = idx := Fin.ext hdm
    simpa [hidx_eq] using hbit
  -- Disjoint embeddings matching `ℓ_n + 4 * k + B * k + L`
  let idxTop : Fin p ↪ Fin N := blockEmb 0 (by dsimp only [N]; omega)
  let idxLow : Fin ℓ_k ↪ Fin N := blockEmb p (by dsimp only [N]; omega)
  let uSrc : Fin k ↪ Fin N := blockEmb ℓ_n (by dsimp only [N]; omega)
  let uDst : Fin k ↪ Fin N := blockEmb (ℓ_n + k) (by dsimp only [N]; omega)
  let workK : Fin k ↪ Fin N := blockEmb (ℓ_n + 2 * k) (by dsimp only [N]; omega)
  let copyAnc : Fin B → Fin k ↪ Fin N := fun j =>
    blockEmb (ℓ_n + 4 * k + j.val * k) (by
      have h1 : (j.val + 1) * k ≤ B * k := Nat.mul_le_mul_right _ j.isLt
      rw [Nat.add_mul, one_mul] at h1; dsimp only [N]; omega)
  let regB : (j : Fin B) → Fin (sz j) ↪ Fin N := fun j =>
    blockEmb (ℓ_n + 4 * k + B * k + j.val * 2 ^ r) (by
      have h1 : (j.val + 1) * 2 ^ r ≤ B * 2 ^ r := Nat.mul_le_mul_right _ j.isLt
      rw [Nat.add_mul, one_mul] at h1; dsimp only [sz, N, L]; omega)
  have hB_disj : ∀ j1 j2 l1 l2, regB j1 l1 = regB j2 l2 → j1 = j2 := fun j1 j2 l1 l2 h => by
    have hv := congrArg Fin.val h; rw [blockEmb_val_p1, blockEmb_val_p1] at hv
    have h1 := l1.isLt; have h2 := l2.isLt; dsimp only [sz] at h1 h2
    have hpos : 0 < 2 ^ r := by positivity
    set off := ℓ_n + 4 * k + B * k
    have hd1 : (l1.val + (off + j1.val * 2 ^ r) - off) / 2 ^ r = j1.val := by
      have : l1.val + (off + j1.val * 2 ^ r) - off = 2 ^ r * j1.val + l1.val := by ring_nf; omega
      rw [this, Nat.mul_add_div hpos, Nat.div_eq_of_lt h1, add_zero]
    have hd2 : (l2.val + (off + j2.val * 2 ^ r) - off) / 2 ^ r = j2.val := by
      have : l2.val + (off + j2.val * 2 ^ r) - off = 2 ^ r * j2.val + l2.val := by ring_nf; omega
      rw [this, Nat.mul_add_div hpos, Nat.div_eq_of_lt h2, add_zero]
    exact Fin.ext (by rw [← hd1, hv, hd2])
  have hC_disj : ∀ j1 j2 r1 r2, copyAnc j1 r1 = copyAnc j2 r2 → j1 = j2 := fun j1 j2 r1 r2 h => by
    have hv := congrArg Fin.val h; rw [blockEmb_val_p1, blockEmb_val_p1] at hv
    have h1 := r1.isLt; have h2 := r2.isLt
    set off := ℓ_n + 4 * k
    have hd1 : (r1.val + (off + j1.val * k) - off) / k = j1.val := by
      have : r1.val + (off + j1.val * k) - off = k * j1.val + r1.val := by ring_nf; omega
      rw [this, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt h1, add_zero]
    have hd2 : (r2.val + (off + j2.val * k) - off) / k = j2.val := by
      have : r2.val + (off + j2.val * k) - off = k * j2.val + r2.val := by ring_nf; omega
      rw [this, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt h2, add_zero]
    exact Fin.ext (by rw [← hd1, hv, hd2])
  have h_pl : ∀ i1 i2, idxTop i1 ≠ idxLow i2 := fun i1 i2 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p1, blockEmb_val_p1] at this; omega
  have h_ps : ∀ i r, idxTop i ≠ uSrc r := fun i r h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p1, blockEmb_val_p1] at this; omega
  have h_pd : ∀ i r, idxTop i ≠ uDst r := fun i r h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p1, blockEmb_val_p1] at this; omega
  have h_pt : ∀ i r, idxTop i ≠ workK r := fun i r h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p1, blockEmb_val_p1] at this; omega
  have h_pc : ∀ i j r, idxTop i ≠ copyAnc j r := fun i j r h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p1, blockEmb_val_p1] at this; omega
  have h_pb : ∀ i j l, idxTop i ≠ regB j l := fun i j l h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p1, blockEmb_val_p1] at this; omega
  have h_ls : ∀ i r, idxLow i ≠ uSrc r := fun i r h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p1, blockEmb_val_p1] at this; omega
  have h_ld : ∀ i r, idxLow i ≠ uDst r := fun i r h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p1, blockEmb_val_p1] at this; omega
  have h_lt : ∀ i r, idxLow i ≠ workK r := fun i r h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p1, blockEmb_val_p1] at this; omega
  have h_lc : ∀ i j r, idxLow i ≠ copyAnc j r := fun i j r h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p1, blockEmb_val_p1] at this; omega
  have h_lb : ∀ i j l, idxLow i ≠ regB j l := fun i j l h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p1, blockEmb_val_p1] at this; omega
  have h_sd : ∀ r1 r2, uSrc r1 ≠ uDst r2 := fun r1 r2 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p1, blockEmb_val_p1] at this; omega
  have h_st : ∀ r1 r2, uSrc r1 ≠ workK r2 := fun r1 r2 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p1, blockEmb_val_p1] at this; omega
  have h_sc : ∀ r1 j r2, uSrc r1 ≠ copyAnc j r2 := fun r1 j r2 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p1, blockEmb_val_p1] at this; omega
  have h_sb : ∀ r j l, uSrc r ≠ regB j l := fun r j l h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p1, blockEmb_val_p1] at this; omega
  have h_td : ∀ r1 r2, workK r1 ≠ uDst r2 := fun r1 r2 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p1, blockEmb_val_p1] at this; omega
  have h_dc : ∀ r1 j r2, uDst r1 ≠ copyAnc j r2 := fun r1 j r2 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p1, blockEmb_val_p1] at this; omega
  have h_db : ∀ r j l, uDst r ≠ regB j l := fun r j l h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p1, blockEmb_val_p1] at this; omega
  have h_ct : ∀ j r1 r2, copyAnc j r1 ≠ workK r2 := fun j r1 r2 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p1, blockEmb_val_p1] at this; omega
  have h_bt : ∀ j l r, regB j l ≠ workK r := fun j l r h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p1, blockEmb_val_p1] at this; omega
  have h_bc : ∀ j1 l j2 r, regB j1 l ≠ copyAnc j2 r := fun j1 l j2 r h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p1, blockEmb_val_p1] at this
    have hlt := fin_mul_add_lt_p1 j2 r; omega
  set C := phase1BlocksOn sz codeAll idxTop idxLow uSrc uDst workK copyAnc regB
      hC_disj h_lt h_pt h_pd h_st h_sd h_td h_dc h_bc h_ct
  have hprops := phase1BlocksOn_props hB hk_le sz codeAll idxTop idxLow uSrc uDst workK
    copyAnc regB hB_disj hC_disj h_lt h_pt h_pd h_st h_sd h_td h_dc h_bc h_ct
  refine ⟨C, hprops.1, hprops.2.2.1, ?_, ?_⟩
  · -- Depth bound `≤ 33240 * (d * (Nat.clog 2 (n * k) + 1)) / k`
    have hℓn_le_n : ℓ_n ≤ n := Nat.clog_le_of_le_pow ψ.card_le_two_pow
    have hp_le_n : p ≤ n := le_trans (Nat.sub_le _ _) hℓn_le_n
    have hB_le_n : B ≤ n := Nat.div_le_self n r
    have hclog_p : Nat.clog 2 (p + 1) ≤ Nat.clog 2 (n * k) + 1 := by
      have h1 : p + 1 ≤ 2 * (n * k) := by
        have hnk : n ≤ n * k := Nat.le_mul_of_pos_right n hk_pos
        omega
      have h2 : Nat.clog 2 (p + 1) ≤ Nat.clog 2 (2 * (n * k)) := Nat.clog_mono_right 2 h1
      have h3 : Nat.clog 2 (2 * (n * k)) ≤ Nat.clog 2 (n * k) + 1 := by
        have hpow : 2 * (n * k) ≤ 2 ^ (Nat.clog 2 (n * k) + 1) := by
          rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by omega) _)
        exact Nat.clog_le_of_le_pow hpow
      omega
    have hclog_B : Nat.clog 2 (B + 1) ≤ Nat.clog 2 (n * k) + 1 := by
      have h1 : B + 1 ≤ 2 * (n * k) := by
        have hnk : n ≤ n * k := Nat.le_mul_of_pos_right n hk_pos
        omega
      have h2 : Nat.clog 2 (B + 1) ≤ Nat.clog 2 (2 * (n * k)) := Nat.clog_mono_right 2 h1
      have h3 : Nat.clog 2 (2 * (n * k)) ≤ Nat.clog 2 (n * k) + 1 := by
        have hpow : 2 * (n * k) ≤ 2 ^ (Nat.clog 2 (n * k) + 1) := by
          rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by omega) _)
        exact Nat.clog_le_of_le_pow hpow
      omega
    have hℓk_le_clog : ℓ_k ≤ Nat.clog 2 (n * k) := by
      have hk_nk : k ≤ n * k := Nat.le_mul_of_pos_left k hn
      have h1 := Nat.clog_mono_right 2 hk_nk
      rwa [Nat.clog_pow 2 ℓ_k (by omega)] at h1
    set D := Nat.clog 2 (n * k) + 1
    have hD_pos : 1 ≤ D := by omega
    have hdp_raw : circuitDepth C ≤ 100 * ℓ_k + 4 + ((d + k - 1) / k) *
        (5402 * Nat.clog 2 (p + 1) + 5404 * Nat.clog 2 (B + 1) + 12 * ℓ_k + 5698) :=
      hprops.2.2.2
    have hstep_dp : 5402 * Nat.clog 2 (p + 1) + 5404 * Nat.clog 2 (B + 1) + 12 * ℓ_k + 5698 ≤
        16516 * D := by omega
    have hchunks_mul : ((d + k - 1) / k) * k ≤ 2 * d := by
      have := Nat.div_mul_le_self (d + k - 1) k; omega
    have htot_mul : circuitDepth C * k ≤ 33240 * (d * D) := by
      have h1 : circuitDepth C ≤ 104 * D + ((d + k - 1) / k) * (16516 * D) := by
        have := Nat.mul_le_mul_left ((d + k - 1) / k) hstep_dp; omega
      have h2 : (104 * D + ((d + k - 1) / k) * (16516 * D)) * k =
          104 * D * k + (((d + k - 1) / k) * k) * (16516 * D) := by ring
      have h3 : 104 * D * k ≤ 104 * D * d := Nat.mul_le_mul_left _ hk_le
      have h4 : (((d + k - 1) / k) * k) * (16516 * D) ≤ (2 * d) * (16516 * D) :=
        Nat.mul_le_mul_right _ hchunks_mul
      have h5 : 104 * D * d + (2 * d) * (16516 * D) ≤ 33240 * (d * D) := by
        have : 104 * D * d + (2 * d) * (16516 * D) = 33136 * (d * D) := by ring
        omega
      have hmul_le := Nat.mul_le_mul_right k h1
      omega
    exact (Nat.le_div_iff_mul_le hk_pos).mpr htot_mul
  · -- Exact state evolution on `∑ α_i |i⟩_{ℓ_n} |0⟩`
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    congr 1
    rw [eval_phase1BlocksOn hB hd hk_le sz codeAll hcodeAll_inj idxTop idxLow uSrc uDst workK
      copyAnc regB hB_disj hC_disj h_pl h_ps h_pd h_pt h_pc h_pb h_ls h_ld h_lt h_lc h_lb
      h_sd h_st h_sc h_sb h_td h_dc h_db h_ct h_bt h_bc _ i]
    · congr 1; funext q
      by_cases hqT : q.val < p
      · have hex : ∃ t : Fin (Nat.clog 2 d - ℓ_k), idxTop t = q :=
          ⟨⟨q.val, hqT⟩, Fin.ext (by rw [blockEmb_val_p1]; simp)⟩
        have hnotB : ¬(ℓ_n + 4 * k + B * k ≤ q.val) := by omega
        simp only [hex, ↓reduceIte, hnotB, ↓reduceDIte]
      · have hnoT : ¬∃ t : Fin (Nat.clog 2 d - ℓ_k), idxTop t = q := fun ⟨t, ht⟩ => by
          have := congrArg Fin.val ht; rw [blockEmb_val_p1] at this; omega
        simp only [hnoT, ↓reduceIte]
        by_cases hqL : q.val < ℓ_n
        · have hex : ∃ l : Fin ℓ_k, idxLow l = q :=
            ⟨⟨q.val - p, by omega⟩, Fin.ext (by rw [blockEmb_val_p1]; dsimp; omega)⟩
          have hnotB : ¬(ℓ_n + 4 * k + B * k ≤ q.val) := by omega
          simp only [hex, ↓reduceIte, hnotB, ↓reduceDIte]
        · have hnoL : ¬∃ l : Fin ℓ_k, idxLow l = q := fun ⟨l, hl⟩ => by
            have := congrArg Fin.val hl; rw [blockEmb_val_p1] at this; omega
          simp only [hnoL, ↓reduceIte]
          by_cases hqB : ℓ_n + 4 * k + B * k ≤ q.val
          · have hpos : 0 < 2 ^ r := by positivity
            let off := ℓ_n + 4 * k + B * k
            have hsub_lt : q.val - off < B * 2 ^ r := by
              have hq := q.isLt; dsimp only [N, L, off] at hq ⊢; omega
            let j : Fin B := ⟨(q.val - off) / 2 ^ r,
              Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hsub_lt)⟩
            let l : Fin (sz j) := ⟨(q.val - off) % 2 ^ r, Nat.mod_lt _ hpos⟩
            have hql : regB j l = q := Fin.ext (by
              rw [blockEmb_val_p1]
              have hdm := Nat.div_add_mod (q.val - off) (2 ^ r)
              dsimp only [j, l, off] at hdm ⊢; rw [mul_comm] at hdm; omega)
            have hexB : ∃ j' : Fin B, ∃ l' : Fin (sz j'), regB j' l' = q := ⟨j, l, hql⟩
            have hsig := regB_eq_sigma regB hB_disj
              ((Classical.choose_spec (Classical.choose_spec hexB)).trans hql.symm)
            simp only [hexB, ↓reduceDIte, hqB]
            have hdec : decide (codeAll i (Classical.choose hexB) =
                Classical.choose (Classical.choose_spec hexB)) = decide (codeAll i j = l) :=
              congrArg (fun u : Σ j : Fin B, Fin (sz j) => decide (codeAll i u.1 = u.2)) hsig
            rw [hdec]
            have hnr := nrUnaryEncode_block hr hdvd (ψ.basis i) j l (hj_bound j)
            have hidx_eq : (⟨j.val * 2 ^ r + l.val, by
                have hlt := fin_mul_add_lt_p1 j l; dsimp only [sz] at hlt; exact hlt⟩ :
                Fin (B * 2 ^ r)) =
                ⟨q.val - (ℓ_n + 4 * k + B * k), by
                  have hq := q.isLt; dsimp only [N, L] at hq; dsimp only [B] at hq hqB ⊢; omega⟩ :=
              Fin.ext (by
                have hdm := Nat.div_add_mod (q.val - off) (2 ^ r)
                dsimp only [j, l, off] at hdm ⊢; rw [mul_comm] at hdm; omega)
            rw [← hidx_eq, hnr]
            have hiff : (codeAll i j = l) ↔
                (l.val = bitStringToNat
                  (bitSlice (ψ.basis i) (j.val * r) ((j.val + 1) * r) (hj_bound j))) := by
              rw [Fin.ext_iff]; dsimp only [codeAll]; exact eq_comm
            exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact hiff)
          · have hnoB : ¬∃ j : Fin B, ∃ l : Fin (sz j), regB j l = q := fun ⟨j, l, h⟩ => by
              have hv := congrArg Fin.val h; rw [blockEmb_val_p1] at hv; exact hqB (by omega)
            simp only [hnoB, ↓reduceDIte, hqL, hqB]
    · intro t
      have hlt : (idxTop t).val < ℓ_n := by rw [blockEmb_val_p1]; omega
      simp only [hlt, ↓reduceDIte]
      have harg : (⟨(idxTop t).val, hlt⟩ : Fin ℓ_n) = ⟨t.val, by omega⟩ :=
        Fin.ext (by rw [blockEmb_val_p1]; simp)
      rw [harg]
      have := natToBitString_split_hi (p := p) (ℓ_k := ℓ_k) (i := i.val) t
      have hcast : ∀ (m : ℕ) (hm : m = ℓ_n) (idx : Fin m),
          natToBitString m i.val idx = natToBitString ℓ_n i.val ⟨idx.val, hm ▸ idx.isLt⟩ := by
        rintro _ rfl _; rfl
      rw [← hcast (p + ℓ_k) hp_add ⟨t.val, by omega⟩]
      exact this
    · intro l
      have hlt : (idxLow l).val < ℓ_n := by rw [blockEmb_val_p1]; omega
      simp only [hlt, ↓reduceDIte]
      have harg : (⟨(idxLow l).val, hlt⟩ : Fin ℓ_n) = ⟨p + l.val, by omega⟩ :=
        Fin.ext (by rw [blockEmb_val_p1]; dsimp; omega)
      rw [harg]
      have := natToBitString_split_lo (p := p) (ℓ_k := ℓ_k) (i := i.val) l
      have hcast : ∀ (m : ℕ) (hm : m = ℓ_n) (idx : Fin m),
          natToBitString m i.val idx = natToBitString ℓ_n i.val ⟨idx.val, hm ▸ idx.isLt⟩ := by
        rintro _ rfl _; rfl
      rw [← hcast (p + ℓ_k) hp_add ⟨p + l.val, by omega⟩]
      exact this
    · intro r; have hge : ¬(uSrc r).val < ℓ_n := by rw [blockEmb_val_p1]; omega
      simp [hge]
    · intro r; have hge : ¬(uDst r).val < ℓ_n := by rw [blockEmb_val_p1]; omega
      simp [hge]
    · intro r; have hge : ¬(workK r).val < ℓ_n := by rw [blockEmb_val_p1]; omega
      simp [hge]
    · intro j r; have hge : ¬(copyAnc j r).val < ℓ_n := by rw [blockEmb_val_p1]; omega
      simp [hge]
    · intro j l; have hge : ¬(regB j l).val < ℓ_n := by rw [blockEmb_val_p1]; omega
      simp [hge]

end Papers.arxiv_2506_16964
