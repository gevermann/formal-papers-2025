module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Salzberg, Hiroki Sayama, "Reflexive
   Composition of Elementary State Machines, with an Application to the Reversal of Cellular
   Automata Rule 90", arXiv:2505.07186, https://arxiv.org/abs/2505.07186. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_07186.MessagePropagating

/-!
# M54 and M60: Exact Reversal of Cellular Automaton Rule 90

Formalizes Section 3.4 (`main.tex:330-419`, `\eqref{reverseboundary_even}`,
`\eqref{reverseboundary_odd}`) and the periodic Rule 90 irreversibility remark (`main.tex:351`,
citing Martin, Odlyzko, and Wolfram 1984, p. 227).

## Main results

- `rule90Periodic_rowParity_eq_false` and `rule90Periodic_no_preimage_of_odd_weight`: periodic
  Rule 90 on any finite lattice outputs only configurations with an even number of `1`s, so any
  odd-weight configuration has no preimage (`main.tex:351`).
- `m54_twoStep_interior_rule90`: for arbitrary boundary inputs, two steps of `M54` invert Rule 90
  on all interior cells.
- `m54_twoStep_eq_rule90_preimage` and `m54_twoStep_iff_rule90_preimage`: under the null-boundary
  constraints `i(t_odd) = o(t_even)` (`\eqref{reverseboundary_even}`) and `o(t_odd) = 0`
  (`\eqref{reverseboundary_odd}`), two steps of `M54` produce *precisely* the complete set of
  null-boundary Rule 90 preimages of `q`, indexed bijectively by `i(t_even) = p 0`.
- `m54ReverseStep`, `m54ReverseStep_spec`, `m54ReverseStep_isSome_iff`,
  `m54ReverseStep_isSome_of_even`: soundness and completeness of the boundary search algorithm
  (`main.tex:389`), plus exact null-boundary Rule 90 preimage characterization (bijective for even
  `n`, 2-to-1 on the even-indexed-parity subspace for odd `n`).
- `m54_extended_iff_boundary_constraints`: equivalence between virtual-boundary states
  `[0, q, 0] → [0, q'', 0]` (Fig. 13) and Eqs. `\eqref{reverseboundary_even}`–
  `\eqref{reverseboundary_odd}`.
- `m54_fig11_trajectory`: verification of the 8-cell Fig. 11 trajectory (`main.tex:353-358`).
- `m54_m60_differ_only_at_S1`, `m60_odd_visual_shift`, `m60_twoStep_eq_xor_m54`,
  `m60_virtualBoundary_eq_m54`, `m60_extended_iff_m54_extended`: complete comparison of `M54` and
  `M60` (`main.tex:338, 360-367`), plus `m60_raw_m54_inputs_ne_m54_fig11` clarifying raw vs.
  virtual boundary inputs when `o(t_even) = 1`.
- `joint_nonvacuity_witness`: concrete non-degenerate witnesses inhabiting all main theorem
  hypotheses.
-/

public section

namespace Papers.arxiv_2505_07186

/-! ### 1. Periodic Rule 90 Irreversibility on Odd-Weight Configurations (`main.tex:351`) -/

private def leftShiftEquiv {n : ℕ} (hn : 0 < n) : Fin n ≃ Fin n where
  toFun k := ⟨(k.val + n - 1) % n, Nat.mod_lt _ hn⟩
  invFun k := ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩
  left_inv k := by
    ext
    dsimp only
    have hk : k.val < n := k.isLt
    by_cases h0 : k.val = 0
    · simp only [h0, Nat.zero_add]
      have h1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : n - 1 + 1 = n := by omega
      rw [h2, Nat.mod_self]
    · have h1 : k.val + n - 1 = (k.val - 1) + n := by omega
      have hlt : k.val - 1 < n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      have h2 : k.val - 1 + 1 = k.val := by omega
      rw [h2, Nat.mod_eq_of_lt hk]
  right_inv k := by
    ext
    dsimp only
    have hk : k.val < n := k.isLt
    by_cases hlast : k.val + 1 = n
    · simp only [hlast, Nat.mod_self, Nat.zero_add]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have hlt : k.val + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have h1 : k.val + 1 + n - 1 = k.val + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

/-- Every configuration in the image of periodic Rule 90 on any finite lattice has even Hamming
weight (`rowParity = false`, `main.tex:351`, Martin et al. 1984 p. 227). -/
theorem rule90Periodic_rowParity_eq_false {n : ℕ} (p : Fin n → Bool) :
    rowParity (ecaStepPeriodic rule90 p) = false := by
  cases n with
  | zero => rfl
  | succ n =>
    have hn : 0 < n + 1 := Nat.zero_lt_succ n
    have hfun : ecaStepPeriodic rule90 p =
        fun k ↦ xor ((p ∘ leftShiftEquiv hn) k) ((p ∘ (leftShiftEquiv hn).symm) k) := by
      funext k
      simp [ecaStepPeriodic_eq_rule, rule90_rule, leftShiftEquiv]
    rw [hfun, rowParity_xor,
      rowParity_comp_equiv p (leftShiftEquiv hn),
      rowParity_comp_equiv p (leftShiftEquiv hn).symm,
      Bool.xor_self]

/-- Periodic Rule 90 is not surjective/reversible on any finite lattice: any configuration with an
odd number of `1` sites has no preimage (`main.tex:351`, Martin et al. 1984 p. 227). -/
theorem rule90Periodic_no_preimage_of_odd_weight {n : ℕ} (q : Fin n → Bool)
    (hodd : Odd (Finset.univ.filter fun k : Fin n ↦ q k = true).card) :
    ¬ ∃ p : Fin n → Bool, ecaStepPeriodic rule90 p = q := by
  rintro ⟨p, hp⟩
  have hfalse : rowParity q = false := hp ▸ rule90Periodic_rowParity_eq_false p
  have htrue : rowParity q = true := (rowParity_eq_true_iff_odd_card q).mpr hodd
  rw [hfalse] at htrue
  exact Bool.false_ne_true htrue

/-! ### 2. Exact Prefix-XOR Algebra and Rule 90 Reversal for `M54` (Section 3.4) -/

/-- `M54` messages shift linearly under flipping the boundary input `i₀`. -/
theorem m54_latticeMsg_xor (i₀ b : Bool) {n : ℕ} (q : Fin n → Bool) (k : Fin (n + 1)) :
    latticeMsg m54 (xor i₀ b) q k = xor (latticeMsg m54 i₀ q k) b := by
  refine Fin.induction ?_ ?_ k
  · simp
  · intro j ih
    simp only [latticeMsg_succ, m54_phi, ih]
    cases q j <;> cases latticeMsg m54 i₀ q j.castSucc <;> cases b <;> rfl

/-- Adjacent `M54` messages satisfy `m(k) ^^ m(k + 1) = q(k)`. -/
theorem m54_latticeMsg_xor_succ (i₀ : Bool) {n : ℕ} (q : Fin n → Bool) (k : Fin n) :
    xor (latticeMsg m54 i₀ q k.castSucc) (latticeMsg m54 i₀ q k.succ) = q k := by
  rw [latticeMsg_succ, m54_phi]
  cases q k <;> cases latticeMsg m54 i₀ q k.castSucc <;> rfl

/-- The row output of `M54` equals `i₀ ^^ rowParity q`. -/
theorem m54_latticeOutput_eq (i₀ : Bool) {n : ℕ} (q : Fin n → Bool) :
    latticeOutput m54 i₀ q = xor i₀ (rowParity q) := by
  induction n with
  | zero =>
    simp [latticeOutput_zero, rowParity_zero]
  | succ n ih =>
    rw [latticeOutput_succ, m54_phi, rowParity_succ]
    have hpref : latticeMsg m54 i₀ q (Fin.last n).castSucc =
        latticeOutput m54 i₀ (fun k : Fin n ↦ q k.castSucc) := by
      have hagree : ∀ j : Fin (n + 1),
          latticeMsg m54 i₀ q j.castSucc =
            latticeMsg m54 i₀ (fun k : Fin n ↦ q k.castSucc) j := by
        intro j
        refine Fin.induction ?_ ?_ j
        · simp
        · intro r ihr
          have h1 : r.succ.castSucc = r.castSucc.succ := rfl
          rw [h1, latticeMsg_succ, latticeMsg_succ, ihr]
      exact hagree (Fin.last n)
    rw [hpref, ih]
    cases i₀ <;> cases rowParity (fun k : Fin n ↦ q k.castSucc) <;> cases q (Fin.last n) <;> rfl

/-- Step-1 state of `M54` at reversed cell `k.rev` equals the incoming message `m(k)`. -/
theorem m54_step1_rev (i₀ : Bool) {n : ℕ} (q : Fin n → Bool) (k : Fin n) :
    latticeStepState m54 i₀ q k.rev = latticeMsg m54 i₀ q k.castSucc := by
  rw [latticeStepState_rev, m54_delta]

/-- Step-2 state of `M54` at cell `k` equals the step-2 incoming message at `k.rev`. -/
theorem m54_step2_eq_msg (i₀ i₁ : Bool) {n : ℕ} (q : Fin n → Bool) (k : Fin n) :
    latticeStepState m54 i₁ (latticeStepState m54 i₀ q) k =
      latticeMsg m54 i₁ (latticeStepState m54 i₀ q) k.rev.castSucc := by
  have h := latticeStepState_rev m54 i₁ (latticeStepState m54 i₀ q) k.rev
  simpa [Fin.rev_rev, m54_delta] using h

/-- Adjacent-cell XOR identity after two steps of `M54`: for any `k` with `k + 1 < n`,
`q₂(k) ^^ q₂(k + 1) = m(k + 1)`. -/
theorem m54_twoStep_xor_adj (i₀ i₁ : Bool) {n : ℕ} (q : Fin n → Bool) (k : Fin n)
    (hk : k.val + 1 < n) :
    xor (latticeStepState m54 i₁ (latticeStepState m54 i₀ q) k)
      (latticeStepState m54 i₁ (latticeStepState m54 i₀ q) ⟨k.val + 1, hk⟩) =
      latticeMsg m54 i₀ q (⟨k.val + 1, hk⟩ : Fin n).castSucc := by
  let kR : Fin n := ⟨k.val + 1, hk⟩
  have hrev_eq : k.rev.castSucc = kR.rev.succ := by
    ext
    simp [kR, Fin.val_rev]
    omega
  rw [m54_step2_eq_msg, m54_step2_eq_msg, hrev_eq, latticeMsg_succ, m54_phi, m54_step1_rev]
  cases latticeMsg m54 i₀ q kR.castSucc <;>
  cases latticeMsg m54 i₁ (latticeStepState m54 i₀ q) kR.rev.castSucc <;> rfl

/-- Boundary identities for two steps of `M54` on any non-empty lattice:
(1) `q₂(Fin.last n) = i₁`, and
(2) `o₁ = i₀ ^^ q₂(0)`. -/
theorem m54_twoStep_boundaries (i₀ i₁ : Bool) {n : ℕ} (q : Fin (n + 1) → Bool) :
    latticeStepState m54 i₁ (latticeStepState m54 i₀ q) (Fin.last n) = i₁ ∧
    latticeOutput m54 i₁ (latticeStepState m54 i₀ q) =
      xor i₀ (latticeStepState m54 i₁ (latticeStepState m54 i₀ q) 0) := by
  constructor
  · rw [m54_step2_eq_msg]
    have h0 : (Fin.last n).rev.castSucc = (0 : Fin (n + 2)) := by ext; simp
    rw [h0, latticeMsg_zero]
  · have hrev0 : (0 : Fin (n + 1)).rev = Fin.last n := by ext; simp
    rw [latticeOutput_succ, m54_phi, m54_step2_eq_msg, hrev0]
    have hq1 : latticeStepState m54 i₀ q (Fin.last n) = i₀ := by
      have h := m54_step1_rev i₀ q 0
      simpa [Fin.rev_zero] using h
    rw [hq1]

/-- Exact value of `ecaStepNull rule90 q₂` at every cell after two steps of `M54`:
- Interior cells (`0 < k < n - 1`): always equal `q k` for arbitrary `(i₀, i₁)`.
- Left boundary (`k = 0`): equals `o₁ ^^ q 0` (provided `i₁ = o₀` when `n = 1`).
- Right boundary (`k = n - 1`, `n ≥ 2`): equals `i₁ ^^ o₀ ^^ q (n - 1)`. -/
theorem m54_twoStep_interior_rule90 (i₀ i₁ : Bool) {n : ℕ} (q : Fin n → Bool) (k : Fin n)
    (hk0 : 0 < k.val) (hkn : k.val + 1 < n) :
    ecaStepNull rule90 (latticeStepState m54 i₁ (latticeStepState m54 i₀ q)) k = q k := by
  let q₂ := latticeStepState m54 i₁ (latticeStepState m54 i₀ q)
  let kL : Fin n := ⟨k.val - 1, by omega⟩
  let kR : Fin n := ⟨k.val + 1, hkn⟩
  have hkL_succ : (⟨kL.val + 1, by simp [kL]; omega⟩ : Fin n) = k := by
    ext; simp [kL]; omega
  have h1 : xor (q₂ kL) (q₂ k) = latticeMsg m54 i₀ q k.castSucc := by
    have := m54_twoStep_xor_adj i₀ i₁ q kL (by simp [kL]; omega)
    simpa [q₂, hkL_succ] using this
  have h2 : xor (q₂ k) (q₂ kR) = latticeMsg m54 i₀ q kR.castSucc :=
    m54_twoStep_xor_adj i₀ i₁ q k hkn
  have hkR_eq : kR.castSucc = k.succ := by ext; simp [kR]
  have hrule : ecaStepNull rule90 q₂ k = xor (q₂ kL) (q₂ kR) := by
    rw [ecaStepNull_eq_ecaStep, ecaStep_interior _ _ _ _ _ hk0 hkn, rule90_rule]
  rw [hrule]
  have hcancel : xor (q₂ kL) (q₂ kR) = xor (xor (q₂ kL) (q₂ k)) (xor (q₂ k) (q₂ kR)) := by
    cases q₂ kL <;> cases q₂ k <;> cases q₂ kR <;> rfl
  rw [hcancel, h1, h2, hkR_eq, m54_latticeMsg_xor_succ]

/-- Main `M54` Reversal Theorem (Soundness, `main.tex:351-388`, Eqs. `\eqref{reverseboundary_even}`
and `\eqref{reverseboundary_odd}`): for any `n ≥ 1`, any `q : Fin n → Bool`, and any `i₀ : Bool`,
if `i₁ = o₀ = latticeOutput m54 i₀ q` and `o₁ = latticeOutput m54 i₁ q₁ = false`, then two steps
of `M54` produce an exact null-boundary Rule 90 preimage `q₂` of `q`, with `q₂ 0 = i₀`. -/
theorem m54_twoStep_eq_rule90_preimage (i₀ : Bool) {n : ℕ} (q : Fin (n + 1) → Bool)
    (ho₁ : latticeOutput m54 (latticeOutput m54 i₀ q) (latticeStepState m54 i₀ q) = false) :
    ecaStepNull rule90
      (latticeStepState m54 (latticeOutput m54 i₀ q) (latticeStepState m54 i₀ q)) = q ∧
    latticeStepState m54 (latticeOutput m54 i₀ q) (latticeStepState m54 i₀ q) 0 = i₀ := by
  let o₀ := latticeOutput m54 i₀ q
  let q₁ := latticeStepState m54 i₀ q
  let q₂ := latticeStepState m54 o₀ q₁
  have ⟨hlast_eq, ho1_eq⟩ := m54_twoStep_boundaries i₀ o₀ q
  have hlast_q2 : q₂ (Fin.last n) = o₀ := hlast_eq
  have ho1_q2 : xor i₀ (q₂ 0) = false := by
    have h1 : latticeOutput m54 o₀ q₁ = false := ho₁
    exact ho1_eq.symm.trans h1
  have hq2_zero : q₂ 0 = i₀ := by
    cases hi : i₀ <;> cases hq0 : q₂ 0 <;> rw [hi, hq0] at ho1_q2 <;> simp at ho1_q2 ⊢
  refine ⟨?_, hq2_zero⟩
  funext k
  cases n with
  | zero =>
    have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
    subst hk
    have hq2_0 : q₂ 0 = o₀ := hlast_q2
    have ho0 : o₀ = xor i₀ (q 0) := by
      rw [show o₀ = latticeOutput m54 i₀ q from rfl, m54_latticeOutput_eq, rowParity_succ,
        rowParity_zero, Bool.false_xor]
      rfl
    have hq0 : q 0 = false := by
      have heq : xor i₀ (q 0) = i₀ := ho0.symm.trans (hq2_0.symm.trans hq2_zero)
      cases hi : i₀ <;> cases h : q 0 <;> rw [hi, h] at heq <;> simp at heq ⊢
    rw [ecaStepNull_eq_ecaStep, ecaStep_zero_one, rule90_rule, hq0]
    rfl
  | succ m =>
    by_cases hk0 : 0 < k.val
    · by_cases hkn : k.val + 1 < m + 2
      · exact m54_twoStep_interior_rule90 i₀ o₀ q k hk0 hkn
      · have hklast : k = Fin.last (m + 1) := by ext; simp; omega
        subst hklast
        let kL : Fin (m + 2) := ⟨m, by omega⟩
        have hrule : ecaStepNull rule90 q₂ (Fin.last (m + 1)) = q₂ kL := by
          rw [ecaStepNull_eq_ecaStep, ecaStep_last_of_lt, rule90_rule, Bool.xor_false]
        rw [hrule]
        have hadj := m54_twoStep_xor_adj i₀ o₀ q kL (by simp [kL])
        have hsucc_eq : (⟨kL.val + 1, by simp [kL]⟩ : Fin (m + 2)) = Fin.last (m + 1) := by
          ext; simp [kL]
        rw [hsucc_eq] at hadj
        have hmsg_last : xor (latticeMsg m54 i₀ q (Fin.last (m + 1)).castSucc) o₀ =
            q (Fin.last (m + 1)) := by
          exact m54_latticeMsg_xor_succ i₀ q (Fin.last (m + 1))
        change xor (q₂ kL) (q₂ (Fin.last (m + 1))) =
          latticeMsg m54 i₀ q (Fin.last (m + 1)).castSucc at hadj
        rw [hlast_q2] at hadj
        rw [← hadj] at hmsg_last
        cases h1 : q₂ kL <;> cases h2 : o₀ <;> rw [h1, h2] at hmsg_last <;>
          simpa using hmsg_last.symm
    · have hk_zero : k = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      subst hk_zero
      let k1 : Fin (m + 2) := ⟨1, by omega⟩
      have hrule : ecaStepNull rule90 q₂ 0 = q₂ k1 := by
        rw [ecaStepNull_eq_ecaStep, ecaStep_zero_of_lt _ _ _ _ (Nat.zero_lt_succ m),
          rule90_rule, Bool.false_xor]
      rw [hrule]
      have hadj := m54_twoStep_xor_adj i₀ o₀ q 0 (by omega)
      have hmsg1 : latticeMsg m54 i₀ q k1.castSucc = xor (q 0) i₀ := by
        have h1 : k1.castSucc = (0 : Fin (m + 2)).succ := rfl
        have h0 : (0 : Fin (m + 2)).castSucc = 0 := rfl
        rw [h1, latticeMsg_succ, h0, latticeMsg_zero, m54_phi]
      change xor (q₂ 0) (q₂ k1) = latticeMsg m54 i₀ q k1.castSucc at hadj
      rw [hq2_zero, hmsg1] at hadj
      cases h1 : i₀ <;> cases h2 : q₂ k1 <;> cases h3 : q 0 <;>
        rw [h1, h2, h3] at hadj <;> simp at hadj ⊢

/-- Main `M54` Completeness Theorem (`main.tex:351-389`): `p : Fin (n + 1) → Bool` is a null-
boundary Rule 90 preimage of `q` **if and only if** running two steps of `M54` from `q` with
`i₀ = p 0` and `i₁ = o₀` satisfies `o₁ = false` and outputs `p`. Thus `M54` with Eqs.
`\eqref{reverseboundary_even}`–`\eqref{reverseboundary_odd}` enumerates the *exact* set of all
null-boundary Rule 90 preimages. -/
theorem m54_twoStep_iff_rule90_preimage {n : ℕ} (q p : Fin (n + 1) → Bool) :
    ecaStepNull rule90 p = q ↔
      latticeOutput m54 (latticeOutput m54 (p 0) q) (latticeStepState m54 (p 0) q) = false ∧
      latticeStepState m54 (latticeOutput m54 (p 0) q) (latticeStepState m54 (p 0) q) = p := by
  constructor
  · intro hp
    let i₀ := p 0
    let o₀ := latticeOutput m54 i₀ q
    let q₁ := latticeStepState m54 i₀ q
    let q₂ := latticeStepState m54 o₀ q₁
    have hp_xor : ∀ k : Fin (n + 1), ∀ (hk : k.val + 1 < n + 1),
        xor (p k) (p ⟨k.val + 1, hk⟩) =
          latticeMsg m54 i₀ q (⟨k.val + 1, hk⟩ : Fin (n + 1)).castSucc := by
      intro k
      induction k using Fin.induction with
      | zero =>
        intro hk
        have h0 := congrFun hp 0
        have hn_pos : 0 < n := by simp at hk; omega
        have hrule0 : ecaStepNull rule90 p 0 = p ⟨1, hk⟩ := by
          rw [ecaStepNull_eq_ecaStep, ecaStep_zero_of_lt _ _ _ _ hn_pos, rule90_rule,
            Bool.false_xor]
        rw [hrule0] at h0
        have h1 : (⟨(0 : Fin (n + 1)).val + 1, hk⟩ : Fin (n + 1)).castSucc =
            (0 : Fin (n + 1)).succ := rfl
        have h0c : (0 : Fin (n + 1)).castSucc = 0 := rfl
        rw [h1, latticeMsg_succ, h0c, latticeMsg_zero, m54_phi, ← h0]
        exact Bool.xor_comm (p 0) (p ⟨1, hk⟩)
      | succ j ih =>
        intro hk
        have hj : j.val + 1 < n + 1 := j.succ.isLt
        have hj_eq : (⟨j.castSucc.val + 1, hj⟩ : Fin (n + 1)) = j.succ := by ext; simp
        have hprev : xor (p j.castSucc) (p j.succ) = latticeMsg m54 i₀ q j.succ.castSucc := by
          simpa only [hj_eq] using ih hj
        have hstep := congrFun hp j.succ
        have hpos : 0 < j.succ.val := by simp
        have hrule : ecaStepNull rule90 p j.succ = xor (p j.castSucc) (p ⟨j.succ.val + 1, hk⟩) := by
          rw [ecaStepNull_eq_ecaStep, ecaStep_interior _ _ _ _ _ hpos hk, rule90_rule]
          congr 2
        rw [hrule] at hstep
        have hnext : (⟨j.succ.val + 1, hk⟩ : Fin (n + 1)).castSucc = j.succ.succ := by
          ext; simp
        rw [hnext, latticeMsg_succ, m54_phi, ← hstep, ← hprev]
        cases p j.castSucc <;> cases p j.succ <;> cases p ⟨j.succ.val + 1, hk⟩ <;> rfl
    have ho0_eq : o₀ = p (Fin.last n) := by
      cases n with
      | zero =>
        have h0 := congrFun hp 0
        have hq0 : q 0 = false := by
          rw [ecaStepNull_eq_ecaStep, ecaStep_zero_one, rule90_rule] at h0
          exact h0.symm
        rw [show o₀ = latticeOutput m54 i₀ q from rfl, m54_latticeOutput_eq, rowParity_succ,
          rowParity_zero, Bool.false_xor]
        change xor (p 0) (q 0) = p 0
        rw [hq0, Bool.xor_false]
      | succ m =>
        let kL : Fin (m + 2) := ⟨m, by omega⟩
        have hlast_rule := congrFun hp (Fin.last (m + 1))
        have hq_last : q (Fin.last (m + 1)) = p kL := by
          rw [ecaStepNull_eq_ecaStep, ecaStep_last_of_lt, rule90_rule, Bool.xor_false] at hlast_rule
          exact hlast_rule.symm
        have hmsg_last : xor (p kL) (p (Fin.last (m + 1))) =
            latticeMsg m54 i₀ q (Fin.last (m + 1)).castSucc := by
          have := hp_xor kL (by simp [kL])
          have hfin : (⟨kL.val + 1, by simp [kL]⟩ : Fin (m + 2)) = Fin.last (m + 1) := by
            ext; simp [kL]
          simpa [hfin] using this
        have hlast_succ : Fin.last (m + 2) = (Fin.last (m + 1)).succ := rfl
        rw [show o₀ = latticeMsg m54 i₀ q (Fin.last (m + 2)) from rfl,
          hlast_succ, latticeMsg_succ, m54_phi, hq_last, ← hmsg_last]
        cases p kL <;> cases p (Fin.last (m + 1)) <;> rfl
    have hq2_eq_p : q₂ = p := by
      funext k
      have hdesc : ∀ d : ℕ, ∀ (hd : d ≤ n),
          q₂ ⟨n - d, by omega⟩ = p ⟨n - d, by omega⟩ := by
        intro d
        induction d with
        | zero =>
          intro _
          have hfin : (⟨n - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; simp
          rw [hfin]
          exact (m54_twoStep_boundaries i₀ o₀ q).1.trans ho0_eq
        | succ d ih =>
          intro hd
          have hd' : d ≤ n := Nat.le_of_succ_le hd
          have hprev := ih hd'
          let k0 : Fin (n + 1) := ⟨n - (d + 1), by omega⟩
          have hk0_lt : k0.val + 1 < n + 1 := by simp [k0]; omega
          have hsucc_fin : (⟨k0.val + 1, hk0_lt⟩ : Fin (n + 1)) = ⟨n - d, by omega⟩ := by
            ext; simp [k0]; omega
          have h1 : xor (q₂ k0) (q₂ ⟨n - d, by omega⟩) =
              latticeMsg m54 i₀ q (⟨n - d, by omega⟩ : Fin (n + 1)).castSucc := by
            simpa [q₂, q₁, o₀, hsucc_fin] using m54_twoStep_xor_adj i₀ o₀ q k0 hk0_lt
          have h2 : xor (p k0) (p ⟨n - d, by omega⟩) =
              latticeMsg m54 i₀ q (⟨n - d, by omega⟩ : Fin (n + 1)).castSucc := by
            simpa [hsucc_fin] using hp_xor k0 hk0_lt
          rw [hprev] at h1
          have hxor := h1.trans h2.symm
          cases a : q₂ k0 <;> cases b : p k0 <;> cases c : p ⟨n - d, by omega⟩ <;> simp_all
      have h := hdesc (n - k.val) (Nat.sub_le n k.val)
      have hfin : (⟨n - (n - k.val), by omega⟩ : Fin (n + 1)) = k := by
        ext; dsimp only; omega
      simpa [hfin] using h
    refine ⟨?_, hq2_eq_p⟩
    rw [(m54_twoStep_boundaries i₀ o₀ q).2]
    change xor i₀ (q₂ 0) = false
    rw [hq2_eq_p]
    exact Bool.xor_self (p 0)
  · rintro ⟨ho₁, hq₂⟩
    rw [← hq₂]
    exact (m54_twoStep_eq_rule90_preimage (p 0) q ho₁).1

/-! ### 3. Null-Boundary Rule 90 Preimage Structure and `M54` Boundary Algorithm -/

/-- Even-indexed parity `q 0 ^^ q 2 ^^ ⋯ ^^ q (2m)` determining whether a configuration on an odd-
length lattice `(2m + 1)` has a null-boundary Rule 90 preimage. -/
@[expose] def evenIndexParity {m : ℕ} (q : Fin (2 * m + 1) → Bool) : Bool :=
  Fin.foldl (m + 1) (fun acc j ↦ xor acc (q ⟨2 * j.val, by omega⟩)) false

private def prefixEvenXor {m : ℕ} (q : Fin (2 * m + 1) → Bool) (k : ℕ) (hk : k ≤ m + 1) : Bool :=
  Fin.foldl k (fun acc j ↦ xor acc (q ⟨2 * j.val, by omega⟩)) false

private def prefixOddXor {m : ℕ} (q : Fin (2 * m + 1) → Bool) (k : ℕ) (hk : k ≤ m) : Bool :=
  Fin.foldl k (fun acc j ↦ xor acc (q ⟨2 * j.val + 1, by omega⟩)) false

private theorem prefixEvenXor_zero {m : ℕ} (q : Fin (2 * m + 1) → Bool) :
    prefixEvenXor q 0 (Nat.zero_le _) = false := rfl

private theorem prefixEvenXor_succ {m : ℕ} (q : Fin (2 * m + 1) → Bool) (k : ℕ)
    (hk : k + 1 ≤ m + 1) :
    prefixEvenXor q (k + 1) hk =
      xor (prefixEvenXor q k (Nat.le_of_succ_le hk)) (q ⟨2 * k, by omega⟩) := by
  simp [prefixEvenXor, Fin.foldl_succ_last]

private theorem prefixOddXor_zero {m : ℕ} (q : Fin (2 * m + 1) → Bool) :
    prefixOddXor q 0 (Nat.zero_le _) = false := rfl

private theorem prefixOddXor_succ {m : ℕ} (q : Fin (2 * m + 1) → Bool) (k : ℕ)
    (hk : k + 1 ≤ m) :
    prefixOddXor q (k + 1) hk =
      xor (prefixOddXor q k (Nat.le_of_succ_le hk)) (q ⟨2 * k + 1, by omega⟩) := by
  simp [prefixOddXor, Fin.foldl_succ_last]

/-- Exact characterization of null-boundary Rule 90 preimages on odd-length lattices (`2 * m + 1`):
a configuration `q` admits a preimage iff its even-indexed parity `evenIndexParity q` is `false`,
and in that case there is a unique preimage for each choice of `p 0 ∈ Bool` (so 2 preimages). -/
theorem rule90Null_exists_preimage_odd_iff {m : ℕ} (q : Fin (2 * m + 1) → Bool) :
    (∃ p : Fin (2 * m + 1) → Bool, ecaStepNull rule90 p = q) ↔ evenIndexParity q = false := by
  constructor
  · rintro ⟨p, hp⟩
    have hpref : ∀ j : ℕ, ∀ (hj : j < m),
        prefixEvenXor q (j + 1) (by omega) = p ⟨2 * j + 1, by omega⟩ := by
      intro j
      induction j with
      | zero =>
        intro hj
        rw [prefixEvenXor_succ, prefixEvenXor_zero, Bool.false_xor]
        have h0 := congrFun hp 0
        have hm0 : 0 < 2 * m := by omega
        rw [ecaStepNull_eq_ecaStep, ecaStep_zero_of_lt _ _ _ _ hm0, rule90_rule,
          Bool.false_xor] at h0
        exact h0.symm
      | succ j ih =>
        intro hj
        rw [prefixEvenXor_succ, ih (by omega)]
        have hstep := congrFun hp ⟨2 * (j + 1), by omega⟩
        have hpos : 0 < 2 * (j + 1) := by omega
        have hlt : 2 * (j + 1) + 1 < 2 * m + 1 := by omega
        have hrule : ecaStepNull rule90 p ⟨2 * (j + 1), by omega⟩ =
            xor (p ⟨2 * j + 1, by omega⟩) (p ⟨2 * (j + 1) + 1, by omega⟩) := by
          rw [ecaStepNull_eq_ecaStep, ecaStep_interior _ _ _ _ _ hpos hlt, rule90_rule]
          rfl
        rw [hrule] at hstep
        rw [← hstep]
        cases p ⟨2 * j + 1, by omega⟩ <;> cases p ⟨2 * (j + 1) + 1, by omega⟩ <;> rfl
    change prefixEvenXor q (m + 1) le_rfl = false
    cases m with
    | zero =>
      rw [prefixEvenXor_succ, prefixEvenXor_zero, Bool.false_xor]
      have h0 := congrFun hp 0
      rw [ecaStepNull_eq_ecaStep, ecaStep_zero_one, rule90_rule] at h0
      exact h0.symm
    | succ m' =>
      rw [prefixEvenXor_succ, hpref m' (Nat.lt_succ_self m')]
      have hlast := congrFun hp ⟨2 * (m' + 1), by omega⟩
      have hpos : 0 < 2 * (m' + 1) := by omega
      have hnotlt : ¬ 2 * (m' + 1) + 1 < 2 * (m' + 1) + 1 := by omega
      have hrule : ecaStepNull rule90 p ⟨2 * (m' + 1), by omega⟩ = p ⟨2 * m' + 1, by omega⟩ := by
        rw [ecaStepNull_eq_ecaStep, ecaStep_eq_rule, rule90_rule]
        simp only [hpos, hnotlt, ↓reduceDIte, Bool.xor_false]
        rfl
      rw [hrule] at hlast
      rw [← hlast, Bool.xor_self]
  · intro heven
    let p : Fin (2 * m + 1) → Bool := fun k ↦
      if k.val % 2 = 0 then
        prefixOddXor q (k.val / 2) (by omega)
      else
        prefixEvenXor q (k.val / 2 + 1) (by omega)
    refine ⟨p, ?_⟩
    funext k
    rw [ecaStepNull_eq_ecaStep, ecaStep_eq_rule, rule90_rule]
    by_cases hk_even : k.val % 2 = 0
    · set j := k.val / 2 with hj_def
      have hk_eq : k.val = 2 * j := by omega
      by_cases hj0 : j = 0
      · have hk0 : ¬ 0 < k.val := by omega
        simp only [hk0, ↓reduceDIte, Bool.false_xor]
        by_cases hkn : k.val + 1 < 2 * m + 1
        · simp only [hkn, ↓reduceDIte, p]
          have hodd1 : ¬ (k.val + 1) % 2 = 0 := by omega
          have hdiv1 : (k.val + 1) / 2 + 1 = 1 := by omega
          simp only [hodd1, ↓reduceIte, hdiv1, prefixEvenXor_succ, prefixEvenXor_zero,
            Bool.false_xor]
          congr 1; ext; dsimp only; omega
        · simp only [hkn, ↓reduceDIte]
          have hm0 : m = 0 := by omega
          subst hm0
          have h0 : evenIndexParity q = q 0 := by
            change prefixEvenXor q 1 le_rfl = q 0
            rw [prefixEvenXor_succ, prefixEvenXor_zero, Bool.false_xor]
            rfl
          have hk0' : k = 0 := Fin.ext (by omega)
          rw [hk0', ← h0, heven]
      · have hk0 : 0 < k.val := by omega
        simp only [hk0, ↓reduceDIte]
        by_cases hkn : k.val + 1 < 2 * m + 1
        · simp only [hkn, ↓reduceDIte, p]
          have hoddL : ¬ (k.val - 1) % 2 = 0 := by omega
          have hoddR : ¬ (k.val + 1) % 2 = 0 := by omega
          simp only [hoddL, hoddR, ↓reduceIte]
          have hdivL : (k.val - 1) / 2 + 1 = j := by omega
          have hdivR : (k.val + 1) / 2 + 1 = j + 1 := by omega
          have hL : prefixEvenXor q ((k.val - 1) / 2 + 1) (by omega) =
              prefixEvenXor q j (by omega) := by congr 1
          have hR : prefixEvenXor q ((k.val + 1) / 2 + 1) (by omega) =
              prefixEvenXor q (j + 1) (by omega) := by congr 1
          rw [hL, hR, prefixEvenXor_succ]
          have hfin : (⟨2 * j, by omega⟩ : Fin (2 * m + 1)) = k := Fin.ext hk_eq.symm
          rw [hfin]
          cases prefixEvenXor q j (by omega) <;> cases q k <;> rfl
        · simp only [hkn, ↓reduceDIte, Bool.xor_false, p]
          have hoddL : ¬ (k.val - 1) % 2 = 0 := by omega
          simp only [hoddL, ↓reduceIte]
          have hjm : j = m := by omega
          have hdivL : (k.val - 1) / 2 + 1 = m := by omega
          have hL : prefixEvenXor q ((k.val - 1) / 2 + 1) (by omega) =
              prefixEvenXor q m (by omega) := by congr 1
          rw [hL]
          have hev' : xor (prefixEvenXor q m (by omega)) (q ⟨2 * m, by omega⟩) = false := by
            rw [← prefixEvenXor_succ q m le_rfl]
            exact heven
          have hfin : (⟨2 * m, by omega⟩ : Fin (2 * m + 1)) = k := Fin.ext (by dsimp only; omega)
          rw [hfin] at hev'
          cases h1 : prefixEvenXor q m (by omega) <;> cases h2 : q k <;>
            rw [h1, h2] at hev' <;> simp at hev' ⊢
    · set j := k.val / 2 with hj_def
      have hk_eq : k.val = 2 * j + 1 := by omega
      have hk0 : 0 < k.val := by omega
      have hkn : k.val + 1 < 2 * m + 1 := by omega
      simp only [hk0, hkn, ↓reduceDIte, p]
      have hevL : (k.val - 1) % 2 = 0 := by omega
      have hevR : (k.val + 1) % 2 = 0 := by omega
      simp only [hevL, hevR, ↓reduceIte]
      have hdivL : (k.val - 1) / 2 = j := by omega
      have hdivR : (k.val + 1) / 2 = j + 1 := by omega
      have hL : prefixOddXor q ((k.val - 1) / 2) (by omega) =
          prefixOddXor q j (by omega) := by congr 1
      have hR : prefixOddXor q ((k.val + 1) / 2) (by omega) =
          prefixOddXor q (j + 1) (by omega) := by congr 1
      rw [hL, hR, prefixOddXor_succ]
      have hfin : (⟨2 * j + 1, by omega⟩ : Fin (2 * m + 1)) = k := Fin.ext hk_eq.symm
      rw [hfin]
      cases prefixOddXor q j (by omega) <;> cases q k <;> rfl

/-- Explicit preimage-uniqueness given `p 0`: two null-boundary Rule 90 preimages of `q` agreeing
at cell `0` are identical everywhere. -/
theorem rule90Null_preimage_unique_of_zero {n : ℕ} {q p₁ p₂ : Fin (n + 1) → Bool}
    (h1 : ecaStepNull rule90 p₁ = q) (h2 : ecaStepNull rule90 p₂ = q) (h0 : p₁ 0 = p₂ 0) :
    p₁ = p₂ := by
  have hp1 := (m54_twoStep_iff_rule90_preimage q p₁).mp h1
  have hp2 := (m54_twoStep_iff_rule90_preimage q p₂).mp h2
  rw [← hp1.2, ← hp2.2, h0]

/-- Effect of flipping `i₀` on the second-step output `o₁` of `M54`:
- For even lattice length `n = 2m + 2`: flipping `i₀` flips `o₁`, so *exactly one* of `i₀ = false`
  or `i₀ = true` satisfies `o₁ = false`!
- For odd lattice length `n = 2m + 1`: `o₁` is independent of `i₀`! -/
theorem m54_o1_flip_i0 (i₀ : Bool) {n : ℕ} (q : Fin (n + 1) → Bool) :
    latticeOutput m54 (latticeOutput m54 (!i₀) q) (latticeStepState m54 (!i₀) q) =
      xor (latticeOutput m54 (latticeOutput m54 i₀ q) (latticeStepState m54 i₀ q))
        (decide (Even (n + 1))) := by
  have hflip_step1 : latticeStepState m54 (!i₀) q = fun k ↦ !(latticeStepState m54 i₀ q k) := by
    funext k
    have h := m54_latticeMsg_xor i₀ true q k.rev.castSucc
    simp only [Bool.xor_true] at h
    rw [latticeStepState_eq_unrev_rev, latticeStepState_eq_unrev_rev,
      latticeStepUnrev_eq_delta, latticeStepUnrev_eq_delta, m54_delta, m54_delta, h]
  have hflip_o0 : latticeOutput m54 (!i₀) q = !(latticeOutput m54 i₀ q) := by
    have h := m54_latticeMsg_xor i₀ true q (Fin.last (n + 1))
    simpa [latticeOutput_eq_last_msg] using h
  have hpar_not : ∀ {m : ℕ} (r : Fin m → Bool),
      rowParity (fun k ↦ !(r k)) = xor (rowParity r) (decide (Odd m)) := by
    intro m r
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [rowParity_succ, rowParity_succ, ih (fun k : Fin m ↦ r k.castSucc)]
      by_cases hm : Odd m
      · have hm1 : ¬ Odd (m + 1) := by
          rw [Nat.odd_add_one]
          exact not_not.mpr hm
        simp only [hm, hm1, decide_true, decide_false]
        cases rowParity (fun k : Fin m ↦ r k.castSucc) <;> cases r (Fin.last m) <;> rfl
      · have hm1 : Odd (m + 1) := by
          rw [Nat.odd_add_one]
          exact hm
        simp only [hm, hm1, decide_true, decide_false]
        cases rowParity (fun k : Fin m ↦ r k.castSucc) <;> cases r (Fin.last m) <;> rfl
  rw [m54_latticeOutput_eq (latticeOutput m54 (!i₀) q),
    m54_latticeOutput_eq (latticeOutput m54 i₀ q), hflip_o0, hflip_step1, hpar_not]
  by_cases hev : Even (n + 1)
  · have hnotodd : ¬ Odd (n + 1) := Nat.not_odd_iff_even.mpr hev
    simp only [hev, hnotodd, decide_true, decide_false]
    cases latticeOutput m54 i₀ q <;> cases rowParity (latticeStepState m54 i₀ q) <;> rfl
  · have hodd : Odd (n + 1) := Nat.not_even_iff_odd.mp hev
    simp only [hev, hodd, decide_true, decide_false]
    cases latticeOutput m54 i₀ q <;> cases rowParity (latticeStepState m54 i₀ q) <;> rfl

/-- Null-boundary Rule 90 is a bijection on every even-length finite lattice (`n = 2m`). -/
theorem rule90Null_bijective_of_even {n : ℕ} (hn : Even n) :
    Function.Bijective (ecaStepNull rule90 (n := n)) := by
  cases n with
  | zero =>
    exact ⟨fun _ _ _ ↦ funext fun k ↦ Fin.elim0 k, fun q ↦ ⟨q, funext fun k ↦ Fin.elim0 k⟩⟩
  | succ n =>
    refine ⟨?_, ?_⟩
    · intro p₁ p₂ h
      have h0 : p₁ 0 = p₂ 0 := by
        by_contra hne
        have hp1 := ((m54_twoStep_iff_rule90_preimage (ecaStepNull rule90 p₁) p₁).mp rfl).1
        have hp2 := ((m54_twoStep_iff_rule90_preimage (ecaStepNull rule90 p₁) p₂).mp h.symm).1
        have hnot : p₂ 0 = !(p₁ 0) := by cases h1 : p₁ 0 <;> cases h2 : p₂ 0 <;> simp_all
        rw [hnot, m54_o1_flip_i0 (p₁ 0), hp1, decide_eq_true hn] at hp2
        exact Bool.false_ne_true hp2.symm
      exact rule90Null_preimage_unique_of_zero rfl h.symm h0
    · intro q
      by_cases h0 :
          latticeOutput m54 (latticeOutput m54 false q) (latticeStepState m54 false q) = false
      · exact ⟨_, (m54_twoStep_eq_rule90_preimage false q h0).1⟩
      · have htrue :
            latticeOutput m54 (latticeOutput m54 false q)
              (latticeStepState m54 false q) = true := by
          cases hval : latticeOutput m54 (latticeOutput m54 false q) (latticeStepState m54 false q)
          · exact absurd hval h0
          · rfl
        have h1 :
            latticeOutput m54 (latticeOutput m54 true q) (latticeStepState m54 true q) = false := by
          have hf := m54_o1_flip_i0 false q
          simp only [Bool.not_false, htrue, decide_eq_true hn, Bool.xor_self] at hf
          exact hf
        exact ⟨_, (m54_twoStep_eq_rule90_preimage true q h1).1⟩

/-- The `M54` boundary search algorithm (`main.tex:389`): tries `i(t_even) = 0` first, and if
`o(t_odd) ≠ 0`, tries `i(t_even) = 1`; returns `some (i_even, q₂)` if a valid null-boundary
preimage exists, and `none` otherwise. -/
@[expose] def m54ReverseStep {n : ℕ} (q : Fin (n + 1) → Bool) :
    Option (Bool × (Fin (n + 1) → Bool)) :=
  let o0 := latticeOutput m54 false q
  let q1_0 := latticeStepState m54 false q
  if latticeOutput m54 o0 q1_0 = false then
    some (false, latticeStepState m54 o0 q1_0)
  else
    let o1 := latticeOutput m54 true q
    let q1_1 := latticeStepState m54 true q
    if latticeOutput m54 o1 q1_1 = false then
      some (true, latticeStepState m54 o1 q1_1)
    else
      none

/-- Soundness of the `M54` boundary algorithm (`main.tex:389`): whenever `m54ReverseStep q` returns
`some (i₀, p)`, `p` is an exact null-boundary Rule 90 preimage of `q` with `p 0 = i₀`. -/
theorem m54ReverseStep_spec {n : ℕ} {q : Fin (n + 1) → Bool} {i₀ : Bool} {p : Fin (n + 1) → Bool}
    (h : m54ReverseStep q = some (i₀, p)) :
    ecaStepNull rule90 p = q ∧ p 0 = i₀ := by
  unfold m54ReverseStep at h
  dsimp only at h
  split_ifs at h with h0 h1
  · cases h
    exact m54_twoStep_eq_rule90_preimage false q h0
  · cases h
    exact m54_twoStep_eq_rule90_preimage true q h1

/-- Completeness of the `M54` boundary algorithm (`main.tex:389`): `m54ReverseStep q` succeeds
(`isSome`) if and only if `q` admits a null-boundary Rule 90 preimage. -/
theorem m54ReverseStep_isSome_iff {n : ℕ} (q : Fin (n + 1) → Bool) :
    (m54ReverseStep q).isSome ↔ ∃ p : Fin (n + 1) → Bool, ecaStepNull rule90 p = q := by
  constructor
  · intro hs
    rcases Option.isSome_iff_exists.mp hs with ⟨⟨i₀, p⟩, h⟩
    exact ⟨p, (m54ReverseStep_spec h).1⟩
  · rintro ⟨p, hp⟩
    have hvalid := ((m54_twoStep_iff_rule90_preimage q p).mp hp).1
    unfold m54ReverseStep
    cases hp0 : p 0
    · rw [hp0] at hvalid
      simp [hvalid]
    · rw [hp0] at hvalid
      by_cases h0 :
          latticeOutput m54 (latticeOutput m54 false q) (latticeStepState m54 false q) = false
      · simp [h0]
      · simp [h0, hvalid]

/-- On any even-length lattice (`n = 2m + 2`), the `M54` boundary algorithm succeeds on *every*
configuration `q`. -/
theorem m54ReverseStep_isSome_of_even {n : ℕ} (hn : Even (n + 1)) (q : Fin (n + 1) → Bool) :
    (m54ReverseStep q).isSome :=
  (m54ReverseStep_isSome_iff q).mpr ((rule90Null_bijective_of_even hn).2 q)

/-- Virtual-boundary lattice equivalence for `M54` (Fig. 13, `main.tex:369-388`): extending `q` by
two virtual `S0` boundary cells `[S0, q, S0]`, both virtual boundary cells return to `S0` after two
steps with external inputs `(i₀, iExt)` if and only if `iExt = false` (so the interior odd-step
input is `o₀`, Eq. `\eqref{reverseboundary_even}`) and the interior odd-step output is `false`
(Eq. `\eqref{reverseboundary_odd}`), in which case `restrictInterior ext₂` equals the interior
two-step `M54` update. -/
theorem m54_extended_iff_boundary_constraints (i₀ iExt : Bool) {n : ℕ} (q : Fin n → Bool) :
    let ext₁ := latticeStepState m54 i₀ (extendNull q)
    let ext₂ := latticeStepState m54 iExt ext₁
    (ext₂ 0 = false ∧ ext₂ (Fin.last (n + 1)) = false) ↔
      (iExt = false ∧
       latticeOutput m54 (latticeOutput m54 i₀ q) (latticeStepState m54 i₀ q) = false) := by
  intro ext₁ ext₂
  have hext1 : ext₁ = extendBoundary (latticeOutput m54 i₀ q) i₀ (latticeStepState m54 i₀ q) := by
    simp only [ext₁, latticeStepState_extendBoundary, m54_phi, m54_delta, Bool.false_xor]
  have hext2 :
      ext₂ = extendBoundary
        (latticeOutput m54 (xor (latticeOutput m54 i₀ q) iExt) (latticeStepState m54 i₀ q))
        iExt
        (latticeStepState m54 (xor (latticeOutput m54 i₀ q) iExt) (latticeStepState m54 i₀ q)) := by
    simp only [ext₂, hext1, latticeStepState_extendBoundary, m54_phi, m54_delta]
  have h0 : ext₂ 0 =
      latticeOutput m54 (xor (latticeOutput m54 i₀ q) iExt) (latticeStepState m54 i₀ q) := by
    rw [hext2, extendBoundary_zero]
  have hlast : ext₂ (Fin.last (n + 1)) = iExt := by
    rw [hext2, extendBoundary_last]
  rw [h0, hlast]
  constructor
  · rintro ⟨hL, rfl⟩
    exact ⟨rfl, by simpa using hL⟩
  · rintro ⟨rfl, hL⟩
    exact ⟨by simpa using hL, rfl⟩

/-- On the extended lattice `[S0, q, S0]`, when `iExt = false` the interior after two steps of
`M54` equals the interior two-step update with `i_odd = o₀`. -/
theorem m54_extended_restrictInterior (i₀ : Bool) {n : ℕ} (q : Fin n → Bool) :
    restrictInterior
      (latticeStepState m54 false (latticeStepState m54 i₀ (extendNull q))) =
      latticeStepState m54 (latticeOutput m54 i₀ q) (latticeStepState m54 i₀ q) := by
  simp only [extendNull_eq_extendBoundary, latticeStepState_extendBoundary,
    restrictInterior_extendBoundary, m54_phi, m54_delta, Bool.false_xor, Bool.xor_false]

/-! ### 4. Verification of Fig. 11 (`main.tex:353-358`) -/

/-- Exact verification of the 8-cell `M54` trajectory in Fig. 11 (`\label{m54-dynamics}`,
`main.tex:353-358`): starting from the step-3 Rule 90 state `(1,1,1,1,1,1,1,1)` of two centered
`1`s, inputs `i(0)..i(5)` are all `0`, producing `(0,1,1,0,0,1,1,0)`, `(0,0,1,1,1,1,0,0)`, and
`(0,0,0,1,1,0,0,0)` at `t = 2, 4, 6`; then at `t = 6`, Eqs. `\eqref{reverseboundary_even}`–
`\eqref{reverseboundary_odd}` uniquely force `i(6) = 1` and `i(7) = 1`, producing the Rule 90
preimage `(1,0,1,0,0,1,0,1)` at `t = 8`. -/
theorem m54_fig11_trajectory :
    let r0 : Fin 8 → Bool := ![true, true, true, true, true, true, true, true]
    let r2 : Fin 8 → Bool := ![false, true, true, false, false, true, true, false]
    let r4 : Fin 8 → Bool := ![false, false, true, true, true, true, false, false]
    let r6 : Fin 8 → Bool := ![false, false, false, true, true, false, false, false]
    let r8 : Fin 8 → Bool := ![true, false, true, false, false, true, false, true]
    m54ReverseStep r0 = some (false, r2) ∧
    latticeOutput m54 false r0 = false ∧
    m54ReverseStep r2 = some (false, r4) ∧
    latticeOutput m54 false r2 = false ∧
    m54ReverseStep r4 = some (false, r6) ∧
    latticeOutput m54 false r4 = false ∧
    m54ReverseStep r6 = some (true, r8) ∧
    latticeOutput m54 true r6 = true ∧
    ecaStepNull rule90 r8 = r6 ∧
    ecaStepNull rule90 r6 = r4 ∧
    ecaStepNull rule90 r4 = r2 ∧
    ecaStepNull rule90 r2 = r0 := by
  decide

/-! ### 5. `M60` Comparison with `M54` and Rule 90 Reversal (Section 3.4, Figs. 10 & 12) -/

/-- `M54` and `M60` have identical output functions and identical transitions from `S0`, differing
solely in the inversion of their destination states from `S1` (`main.tex:338`, Fig. 9). -/
theorem m54_m60_differ_only_at_S1 (i : Bool) :
    m60.phi i false = m54.phi i false ∧
    m60.phi i true = m54.phi i true ∧
    m60.delta i false = m54.delta i false ∧
    m60.delta i true = !(m54.delta i true) := by
  cases i <;> decide

/-- `M60` and `M54` propagate identical messages and produce identical row outputs at every step. -/
theorem m60_latticeMsg_eq_m54 (i : Bool) {n : ℕ} (q : Fin n → Bool) (k : Fin (n + 1)) :
    latticeMsg m60 i q k = latticeMsg m54 i q k := by
  refine Fin.induction ?_ ?_ k
  · simp
  · intro j ih
    simp [latticeMsg_succ, ih, m60_phi, m54_phi]

/-- `M60` and `M54` produce identical row outputs. -/
theorem m60_latticeOutput_eq_m54 (i : Bool) {n : ℕ} (q : Fin n → Bool) :
    latticeOutput m60 i q = latticeOutput m54 i q :=
  m60_latticeMsg_eq_m54 i q (Fin.last n)

/-- Un-reversed step of `M60` at cell `k` equals `latticeMsg m54 i q k.succ`. -/
theorem m60_stepUnrev_eq_msg_succ (i : Bool) {n : ℕ} (q : Fin n → Bool) (k : Fin n) :
    latticeStepUnrev m60 i q k = latticeMsg m54 i q k.succ := by
  rw [latticeStepUnrev_eq_delta, m60_delta, m60_latticeMsg_eq_m54, latticeMsg_succ, m54_phi]

/-- Odd-step left-shift theorem (`main.tex:360, 365`, Fig. 12): visually, the odd step of `M60` is
shifted one cell to the left relative to `M54`, with the row output `o₀` entering at the right
boundary cell. -/
theorem m60_odd_visual_shift (i₀ : Bool) {n : ℕ} (q : Fin (n + 1) → Bool) :
    (∀ k : Fin (n + 1), ∀ (hk : k.val + 1 < n + 1),
      latticeStepUnrev m60 i₀ q k = latticeStepUnrev m54 i₀ q ⟨k.val + 1, hk⟩) ∧
    latticeStepUnrev m60 i₀ q (Fin.last n) = latticeOutput m54 i₀ q := by
  constructor
  · intro k hk
    rw [m60_stepUnrev_eq_msg_succ, latticeStepUnrev_eq_delta, m54_delta]
    congr 1
  · rw [m60_stepUnrev_eq_msg_succ]
    rfl

private theorem m60_step2_msg_succ (i₀ i₁ : Bool) {n : ℕ} (q : Fin n → Bool) (r : Fin n) :
    latticeMsg m60 i₁ (latticeStepState m60 i₀ q) r.succ =
      xor (latticeOutput m54 i₀ q) (latticeMsg m54 i₁ (latticeStepState m54 i₀ q) r.castSucc) := by
  cases n with
  | zero => exact Fin.elim0 r
  | succ m =>
    refine Fin.induction ?_ ?_ r
    · have h0c : (0 : Fin (m + 1)).castSucc = 0 := rfl
      rw [latticeMsg_succ, h0c, latticeMsg_zero, latticeMsg_zero, m60_phi,
        latticeStepState_eq_unrev_rev]
      have h0 : (0 : Fin (m + 1)).rev.succ = Fin.last (m + 1) := by
        ext
        simp
      rw [m60_stepUnrev_eq_msg_succ, h0, latticeOutput_eq_last_msg]
    · intro j ih
      have hcast : j.succ.castSucc = j.castSucc.succ := rfl
      rw [latticeMsg_succ, m60_phi, hcast, ih, latticeMsg_succ, m54_phi]
      have hq60 : latticeStepState m60 i₀ q j.succ = latticeStepState m54 i₀ q j.castSucc := by
        rw [latticeStepState_eq_unrev_rev, m60_stepUnrev_eq_msg_succ,
          latticeStepState_eq_unrev_rev, latticeStepUnrev_eq_delta, m54_delta]
        congr 1
        ext
        simp [Fin.val_rev]
        omega
      rw [hq60]
      exact Bool.xor_left_comm _ _ _

/-- Exact general two-step relation between `M60` and `M54` for arbitrary raw inputs `(i₀, i₁)`:
at every cell `k`, the even-step state of `M60` equals the even-step state of `M54` XORed with
`o₀ = latticeOutput m54 i₀ q`. -/
theorem m60_twoStep_eq_xor_m54 (i₀ i₁ : Bool) {n : ℕ} (q : Fin n → Bool) (k : Fin n) :
    latticeStepState m60 i₁ (latticeStepState m60 i₀ q) k =
      xor (latticeOutput m54 i₀ q)
        (latticeStepState m54 i₁ (latticeStepState m54 i₀ q) k) := by
  have hrev := latticeStepState_rev m60 i₁ (latticeStepState m60 i₀ q) k.rev
  rw [Fin.rev_rev, ← latticeStepUnrev_eq_delta] at hrev
  rw [hrev, m60_stepUnrev_eq_msg_succ, ← m60_latticeMsg_eq_m54, m60_step2_msg_succ,
    m54_step2_eq_msg]

/-- Corollary (`main.tex:360`): whenever `o₀ = false` (e.g. under null input `i₀ = false` on any
even-weight row, such as steps `t = 0, 2, 4` of Fig. 11/12), `M60` and `M54` produce *identical*
even steps under the exact same raw inputs `(i₀, i₁)`. -/
theorem m60_twoStep_eq_m54_of_output_false (i₀ i₁ : Bool) {n : ℕ} (q : Fin n → Bool)
    (ho₀ : latticeOutput m54 i₀ q = false) :
    latticeStepState m60 i₁ (latticeStepState m60 i₀ q) =
      latticeStepState m54 i₁ (latticeStepState m54 i₀ q) := by
  funext k
  rw [m60_twoStep_eq_xor_m54, ho₀, Bool.false_xor]

/-- Exact `M60` even-step equivalence with `M54` under `M60`'s virtual null-boundary rule
(`i_odd = false`, `o_odd = i_even`): for *every* `n ≥ 1`, *every* `q`, and *every* `i₀`,
(1) `M60` with `(i₀, false)` produces the *exact same* even-step configuration as `M54` with
    `(i₀, o₀)`, and
(2) `M60`'s boundary condition `o₁_M60 = i₀` holds iff `M54`'s boundary condition `o₁_M54 = false`
    holds. -/
theorem m60_virtualBoundary_eq_m54 (i₀ : Bool) {n : ℕ} (q : Fin (n + 1) → Bool) :
    latticeStepState m60 false (latticeStepState m60 i₀ q) =
      latticeStepState m54 (latticeOutput m54 i₀ q) (latticeStepState m54 i₀ q) ∧
    (latticeOutput m60 false (latticeStepState m60 i₀ q) = i₀ ↔
      latticeOutput m54 (latticeOutput m54 i₀ q) (latticeStepState m54 i₀ q) = false) := by
  let o₀ := latticeOutput m54 i₀ q
  have hstate : latticeStepState m60 false (latticeStepState m60 i₀ q) =
      latticeStepState m54 o₀ (latticeStepState m54 i₀ q) := by
    funext k
    rw [m60_twoStep_eq_xor_m54 i₀ false q k, m54_step2_eq_msg, m54_step2_eq_msg]
    have hshift := m54_latticeMsg_xor false o₀ (latticeStepState m54 i₀ q) k.rev.castSucc
    simp only [Bool.false_xor] at hshift
    rw [hshift, Bool.xor_comm]
  refine ⟨hstate, ?_⟩
  have ho60 : latticeOutput m60 false (latticeStepState m60 i₀ q) =
      latticeStepState m54 o₀ (latticeStepState m54 i₀ q) 0 := by
    have hlast : Fin.last (n + 1) = (Fin.last n).succ := rfl
    rw [latticeOutput_eq_last_msg, hlast, m60_step2_msg_succ, m54_step2_eq_msg]
    have hrev0 : (0 : Fin (n + 1)).rev = Fin.last n := by ext; simp
    rw [hrev0]
    have hshift := m54_latticeMsg_xor false o₀ (latticeStepState m54 i₀ q) (Fin.last n).castSucc
    simp only [Bool.false_xor] at hshift
    rw [hshift, Bool.xor_comm]
  rw [ho60, (m54_twoStep_boundaries i₀ o₀ q).2]
  cases latticeStepState m54 o₀ (latticeStepState m54 i₀ q) 0 <;> cases i₀ <;> simp

/-- `M60` enumerates the *exact* same set of null-boundary Rule 90 preimages as `M54`
(`main.tex:360`, Table 2). -/
theorem m60_twoStep_iff_rule90_preimage {n : ℕ} (q p : Fin (n + 1) → Bool) :
    ecaStepNull rule90 p = q ↔
      latticeOutput m60 false (latticeStepState m60 (p 0) q) = p 0 ∧
      latticeStepState m60 false (latticeStepState m60 (p 0) q) = p := by
  rw [m54_twoStep_iff_rule90_preimage, ← (m60_virtualBoundary_eq_m54 (p 0) q).1,
    ← (m60_virtualBoundary_eq_m54 (p 0) q).2]

/-- Virtual-boundary lattice equivalence for `M60`: on `[S0, q, S0]`, both virtual boundary cells
return to `S0` after two steps with external inputs `(i₀, iExt)` if and only if `iExt = o₀` (which
feeds `false` as the interior odd-step input) and `latticeOutput m60 false q₁ = i₀`, yielding the
exact same interior configuration as `M54`. -/
theorem m60_extended_iff_boundary_constraints (i₀ iExt : Bool) {n : ℕ} (q : Fin n → Bool) :
    let ext₁ := latticeStepState m60 i₀ (extendNull q)
    let ext₂ := latticeStepState m60 iExt ext₁
    (ext₂ 0 = false ∧ ext₂ (Fin.last (n + 1)) = false) ↔
      (iExt = latticeOutput m60 i₀ q ∧
       latticeOutput m60 false (latticeStepState m60 i₀ q) = i₀) := by
  intro ext₁ ext₂
  have hext1 : ext₁ = extendBoundary (latticeOutput m60 i₀ q) i₀ (latticeStepState m60 i₀ q) := by
    simp only [ext₁, latticeStepState_extendBoundary, m60_phi, m60_delta, Bool.false_xor]
  have hext2 :
      ext₂ = extendBoundary
        (xor i₀ (latticeOutput m60 (xor (latticeOutput m60 i₀ q) iExt) (latticeStepState m60 i₀ q)))
        (xor (latticeOutput m60 i₀ q) iExt)
        (latticeStepState m60 (xor (latticeOutput m60 i₀ q) iExt) (latticeStepState m60 i₀ q)) := by
    simp only [ext₂, hext1, latticeStepState_extendBoundary, m60_phi, m60_delta]
  rw [hext2, extendBoundary_zero, extendBoundary_last]
  constructor
  · rintro ⟨hL, hR⟩
    have hxor_eq : ∀ a b : Bool, xor a b = false → b = a := by decide
    have hi : iExt = latticeOutput m60 i₀ q := hxor_eq _ _ hR
    subst hi
    simp only [Bool.xor_self] at hL
    exact ⟨rfl, hxor_eq _ _ hL⟩
  · rintro ⟨rfl, hL⟩
    simp [hL]

/-- Formalization Note (`main.tex:360, 365`, Fig. 12): while `M54` and `M60` yield identical even
steps under the same virtual null-boundary states `[S0, q, S0] → [S0, q'', S0]` (and under
identical raw inputs whenever `o(t_even) = 0`), feeding `M54`'s raw boundary inputs
`i(6) = 1, i(7) = 1` into `M60` at `t = 6` of Fig. 11 (`q = (0,0,0,1,1,0,0,0)`, where `o(6) = 1`)
produces the bitwise complement of `M54`'s next even row, which is not a Rule 90 preimage of `q`. -/
theorem m60_raw_m54_inputs_ne_m54_fig11 :
    let r6 : Fin 8 → Bool := ![false, false, false, true, true, false, false, false]
    let q2_m54 := latticeStepState m54 true (latticeStepState m54 true r6)
    let q2_m60 := latticeStepState m60 true (latticeStepState m60 true r6)
    q2_m60 = (fun k ↦ !(q2_m54 k)) ∧
    q2_m60 ≠ q2_m54 ∧
    ecaStepNull rule90 q2_m60 ≠ r6 := by
  decide

/-! ### 6. Joint Non-Vacuity Witnesses -/

/-- Non-degenerate intended-domain witness jointly inhabiting the hypotheses of the main theorems
(`M45` Sierpiński/Rule 90 isomorphism, `M44` multi-step trajectory reversal, `M61` binary-counter
boundary dynamics, `M54`/`M60` Rule 90 reversal, and periodic Rule 90 odd-weight irreversibility)
on lattices of size `n = 8` and `n = 9`. -/
theorem joint_nonvacuity_witness :
    let q8 : Fin 8 → Bool := ![false, false, false, true, true, false, false, false]
    let q9 : Fin 9 → Bool := singleOne (⟨4, by decide⟩ : Fin 9)
    -- M45 reproduces Rule 90 and Sierpiński triangle at t = 3 on n = 9
    (m45NullBoundaryTrajectory q9 6 = (ecaStepNull rule90)^[3] q9) ∧
    (m45NullBoundaryTrajectory q9 6 ⟨1, by decide⟩ = true) ∧
    -- M44 reverses a 5-step trajectory on n = 8 via lattice flip
    ((latticeStepState m44 false)^[5] (((latticeStepState m44 false)^[5] q8) ∘ Fin.rev) ∘
        Fin.rev = q8) ∧
    -- M61 displays binary 5 = 1010₂ (LSB-first) on left boundary at odd step 11 on n = 9
    (visualRow 11 (trajectory m61 q9 (fun _ ↦ false) 11) ⟨0, by decide⟩ = true ∧
     visualRow 11 (trajectory m61 q9 (fun _ ↦ false) 11) ⟨1, by decide⟩ = false ∧
     visualRow 11 (trajectory m61 q9 (fun _ ↦ false) 11) ⟨2, by decide⟩ = true) ∧
    -- M54 and M60 both recover the exact Rule 90 preimage of q8
    (∃ p, ecaStepNull rule90 p = q8 ∧
      latticeStepState m54 (latticeOutput m54 (p 0) q8) (latticeStepState m54 (p 0) q8) = p ∧
      latticeStepState m60 false (latticeStepState m60 (p 0) q8) = p) ∧
    -- Periodic Rule 90 has no preimage for q9 (odd Hamming weight 1)
    (¬ ∃ p : Fin 9 → Bool, ecaStepPeriodic rule90 p = q9) := by
  refine ⟨m45_even_trajectory_eq_rule90 _ 3, ?_, m44_iterate_invert_via_rev false _ 5,
    ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [show (6 : ℕ) = 2 * 3 from rfl,
      m45_even_trajectory_sierpinski (⟨4, by decide⟩ : Fin 9) 3 (by decide) (by decide)
        ⟨1, by decide⟩]
    decide
  · rw [show (11 : ℕ) = 2 * 5 + 1 from rfl,
      m61_left_boundary_binary_counter 4 5 (by decide) ⟨0, by decide⟩ (by decide)]
    decide
  · rw [show (11 : ℕ) = 2 * 5 + 1 from rfl,
      m61_left_boundary_binary_counter 4 5 (by decide) ⟨1, by decide⟩ (by decide)]
    decide
  · rw [show (11 : ℕ) = 2 * 5 + 1 from rfl,
      m61_left_boundary_binary_counter 4 5 (by decide) ⟨2, by decide⟩ (by decide)]
    decide
  · refine ⟨![true, false, true, false, false, true, false, true], by decide, by decide, by decide⟩
  · exact rule90Periodic_no_preimage_of_odd_weight _ (by decide)

end Papers.arxiv_2505_07186
