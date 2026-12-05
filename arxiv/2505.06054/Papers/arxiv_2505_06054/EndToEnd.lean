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

public import Papers.arxiv_2505_06054.TreeAlgorithm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Subroutine 1 Cycle Counterexample, Fig. 7(b), and End-to-End MCX Amplitude Encoding

This module completes the formalization of `arXiv:2505.06054` by establishing:
1. An explicit 4-qubit counterexample (`cycleVec4 = 0000011010010110`) showing that the unguarded
   literal Subroutine 1 specification (`main.tex:823-852`) can enter an infinite 2-cycle on
   complementary cuts.
2. Exact verification of the Fig. 7(b) 3-gate decomposition `{0II, I0I, II0}` of `10010110`
   (`main.tex:777`).
3. The end-to-end MCX amplitude encoding theorem combining Algorithm 1 (`classicalPreprocess`),
   cycle-guarded Subroutine 1 (`constructW`), TSP permutation optimization, and Algorithm 2
   (`mcxAmplitudeEncoderCircuit`), together with guaranteed positive success probability for all
   `L ≥ 2` and a concrete non-vacuity instantiation on a 3-qubit, 5-bit vector from Section 2.1.

## Main definitions

* `Papers.arxiv_2505_06054.cycleVec4`, `Papers.arxiv_2505_06054.c00II`: explicit 4-qubit
  counterexample vector `0000011010010110` and control string `00II`.

## Main results

* `Papers.arxiv_2505_06054.source_note_subroutine1_cycle`: witnesses an infinite 2-cycle of the
  unguarded literal Subroutine 1 (`main.tex:823-852`).
* `Papers.arxiv_2505_06054.fig7b_three_gate_decomp`: 3-gate MCX decomposition of Fig. 7(b).
* `Papers.arxiv_2505_06054.encodedDensity_pos_of_classicalPreprocess`: strictly positive FLAG
  success probability `0 < encodedDensity (classicalPreprocess L v)` for every `L ≥ 2` and `v ≠ 0`.
* `Papers.arxiv_2505_06054.end_to_end_mcx_amplitude_encoding`: complete end-to-end correctness,
  disentanglement, success probability, gate count, and $O(2^{-L})$ amplitude error theorem.
* `Papers.arxiv_2505_06054.example_end_to_end_nonvacuous`: concrete intended-domain non-vacuity
  witness on the 3-qubit, 5-bit Section 2.1 vector.
-/

public section

namespace Papers.arxiv_2505_06054

open Cslib.Quantum Finset

private theorem zmod2_add_self_e (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

/-! ### Counterexample: 2-cycle of the unguarded literal Subroutine 1 (`main.tex:823-852`) -/

/-- Explicit 4-qubit vector `0000011010010110` (blocks `00II: 0110`, `01II: 1001`, `10II: 0110`,
`11II: 0000`) witnessing an infinite 2-cycle in the unguarded literal Subroutine 1. -/
def cycleVec4 : (Fin 4 → Bool) → ZMod 2 :=
  fun x ↦
    match x 0, x 1 with
    | false, false => if xor (x 2) (x 3) then 1 else 0
    | false, true  => if xor (x 2) (x 3) then 0 else 1
    | true,  false => if xor (x 2) (x 3) then 1 else 0
    | true,  true  => 0

/-- Control string `00II` in `ControlString 4`. -/
def c00II : ControlString 4 := ![.zero, .zero, .id, .id]

/-- Automorphism of `{0,1}^4` swapping coordinates `0 ↔ 1` and flipping coordinate `2`:
maps `cycleVec4 + c00II.kroneckerVec` back to `cycleVec4`. -/
private def cycleAut (x : Fin 4 → Bool) : Fin 4 → Bool :=
  ![x 1, x 0, !x 2, x 3]

private theorem cycleVec4_xor_eq_comp (x : Fin 4 → Bool) :
    (cycleVec4 + c00II.kroneckerVec) x = cycleVec4 (cycleAut x) := by
  simp only [Pi.add_apply, ControlString.kroneckerVec_eq_ite]
  have hm : c00II.matches x = true ↔ x 0 = false ∧ x 1 = false := by
    rw [ControlString.matches_iff]
    constructor
    · intro h
      exact ⟨by simpa [c00II] using h 0, by simpa [c00II] using h 1⟩
    · rintro ⟨h0, h1⟩ i
      fin_cases i
      · simpa [c00II] using h0
      · simpa [c00II] using h1
      · simp [c00II]
      · simp [c00II]
  by_cases h01 : x 0 = false ∧ x 1 = false
  · rw [ite_eq_left (hm.mpr h01)]
    unfold cycleVec4 cycleAut
    rw [h01.1, h01.2]
    cases x 2 <;> cases x 3 <;> decide
  · rw [ite_eq_right (mt hm.mp h01), add_zero]
    unfold cycleVec4 cycleAut
    cases hx0 : x 0 <;> cases hx1 : x 1
    · exact absurd ⟨hx0, hx1⟩ h01
    · cases x 2 <;> cases x 3 <;> decide
    · cases x 2 <;> cases x 3 <;> decide
    · simp

private theorem cycleVec4_half_of_flip (c : ControlString 4) (k : Fin 4) (hk : c k = .id)
    (hflip : ∀ x : Fin 4 → Bool, cycleVec4 x ≠ 0 → cycleVec4 (Function.update x k (!x k)) = 0) :
    2 * matchCount cycleVec4 c ≤ 2 ^ c.idCount := by
  rw [matchCount_eq]
  let S := Finset.univ.filter fun x : Fin 4 → Bool ↦ c.matches x = true
  let P := Finset.univ.filter fun x : Fin 4 → Bool ↦ c.matches x = true ∧ cycleVec4 x ≠ 0
  let Q := Finset.univ.filter fun x : Fin 4 → Bool ↦ c.matches x = true ∧ cycleVec4 x = 0
  have hPQ_disj : Disjoint P Q := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; exact h1.2 h2.2
  have hPQ_union : P ∪ Q = S := by
    ext x; simp only [P, Q, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hScard : S.card = 2 ^ c.idCount := by
    rw [← hammingWeight_kroneckerVec, hammingWeight_eq]
    congr 1; ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ControlString.kroneckerVec_eq_ite]
    cases c.matches x <;> simp
  have hinj : P.card ≤ Q.card := by
    refine Finset.card_le_card_of_injOn (fun x ↦ Function.update x k (!x k)) ?_ ?_
    · intro x hx
      have ⟨hmx, hbx⟩ := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hflip x hbx⟩
      rw [ControlString.matches_iff]
      intro i
      by_cases hi : i = k
      · subst hi; simp [hk]
      · simp only [Function.update_of_ne hi]
        exact (ControlString.matches_iff c x).mp hmx i
    · intro x _ y _ hxy
      funext i
      by_cases hi : i = k
      · subst i
        have := congrFun hxy k
        simp only [Function.update_self] at this
        cases hx : x k <;> cases hy : y k <;> simp_all
      · have := congrFun hxy i
        simpa [Function.update_of_ne hi] using this
  change 2 * P.card ≤ 2 ^ c.idCount
  rw [← hScard, ← hPQ_union, Finset.card_union_of_disjoint hPQ_disj]
  omega

private theorem cycleVec4_no_semiFull_le_two (c : ControlString 4) (hc : c.controlCount ≤ 2) :
    ¬IsSemiFullNode cycleVec4 c := by
  rw [isSemiFullNode_iff_matchCount]
  suffices hhalf : 2 * matchCount cycleVec4 c ≤ 2 ^ c.idCount by
    have hpos : 0 < 2 ^ c.idCount := Nat.two_pow_pos _
    omega
  by_cases h2 : c 2 = .id
  · refine cycleVec4_half_of_flip c 2 h2 fun x hbx ↦ ?_
    unfold cycleVec4 at hbx ⊢
    have h0 : Function.update x 2 (!x 2) 0 = x 0 := by simp
    have h1 : Function.update x 2 (!x 2) 1 = x 1 := by simp
    have h2' : Function.update x 2 (!x 2) 2 = !x 2 := by simp
    have h3 : Function.update x 2 (!x 2) 3 = x 3 := by simp
    rw [h0, h1, h2', h3]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;> cases hx3 : x 3 <;> simp_all
  · by_cases h3 : c 3 = .id
    · refine cycleVec4_half_of_flip c 3 h3 fun x hbx ↦ ?_
      unfold cycleVec4 at hbx ⊢
      have h0 : Function.update x 3 (!x 3) 0 = x 0 := by simp
      have h1 : Function.update x 3 (!x 3) 1 = x 1 := by simp
      have h2' : Function.update x 3 (!x 3) 2 = x 2 := by simp
      have h3' : Function.update x 3 (!x 3) 3 = !x 3 := by simp
      rw [h0, h1, h2', h3']
      cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;> cases hx3 : x 3 <;> simp_all
    · have h1id : c 1 = .id := by
        rw [ControlString.controlCount_eq] at hc
        have hsub : ({(2 : Fin 4), 3} : Finset (Fin 4)) ⊆
            Finset.univ.filter fun i : Fin 4 ↦ c i ≠ .id := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> simp [h2, h3]
        have hcard2 : ({(2 : Fin 4), 3} : Finset (Fin 4)).card = 2 := by decide
        have heq : (Finset.univ.filter fun i : Fin 4 ↦ c i ≠ .id) = {2, 3} :=
          (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        by_contra hne
        have hmem : (1 : Fin 4) ∈ ({(2 : Fin 4), 3} : Finset (Fin 4)) := by
          rw [← heq]; simp [hne]
        simp at hmem
      refine cycleVec4_half_of_flip c 1 h1id fun x hbx ↦ ?_
      unfold cycleVec4 at hbx ⊢
      have h0 : Function.update x 1 (!x 1) 0 = x 0 := by simp
      have h1' : Function.update x 1 (!x 1) 1 = !x 1 := by simp
      have h2' : Function.update x 1 (!x 1) 2 = x 2 := by simp
      have h3' : Function.update x 1 (!x 1) 3 = x 3 := by simp
      rw [h0, h1', h2', h3']
      cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;> cases hx3 : x 3 <;> simp_all

private theorem cycleVec4_no_layer1_compl (k : Fin 4) :
    ¬IsComplementaryCut cycleVec4 (fun _ ↦ .id) k := by
  intro hcomp
  obtain ⟨_, h⟩ := (isComplementaryCut_iff _ _ _).mp hcomp
  fin_cases k
  · have h0 := h ![false, true, false, true] (by
      rw [ControlString.matches_iff]; intro i; fin_cases i <;> simp)
    exact zero_ne_one (Eq.trans (by decide) h0)
  · have h0 := h ![true, false, false, false] (by
      rw [ControlString.matches_iff]; intro i; fin_cases i <;> simp)
    exact zero_ne_one (Eq.trans (by decide) h0)
  · have h0 := h ![true, true, false, false] (by
      rw [ControlString.matches_iff]; intro i; fin_cases i <;> simp)
    exact zero_ne_one (Eq.trans (by decide) h0)
  · have h0 := h ![true, true, false, false] (by
      rw [ControlString.matches_iff]; intro i; fin_cases i <;> simp)
    exact zero_ne_one (Eq.trans (by decide) h0)

private theorem cycleVec4_layer2_compl_matches_zero (c : ControlString 4) (k : Fin 4)
    (hc1 : c.controlCount = 1) (hcomp : IsComplementaryCut cycleVec4 c k) :
    ControlString.matches (Function.update c k .zero) (fun _ ↦ false) = true := by
  obtain ⟨hck, hcomp2⟩ := (isComplementaryCut_iff _ _ _).mp hcomp
  rw [ControlString.matches_iff]
  intro i
  by_cases hik : i = k
  · subst hik; simp
  · rw [Function.update_of_ne hik]
    cases hci : c i with
    | zero => simp
    | id   => simp
    | one  =>
      exfalso
      have hrest : ∀ j : Fin 4, j ≠ i → c j = .id := by
        intro j hji
        by_contra hjne
        rw [ControlString.controlCount_eq] at hc1
        have hsub : ({i, j} : Finset (Fin 4)) ⊆
            Finset.univ.filter fun m : Fin 4 ↦ c m ≠ .id := by
          intro m hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · simp [hci]
          · simp [hjne]
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_pair hji.symm] at hcard
        omega
      have hne_ki : k ≠ i := fun h ↦ by
        subst h; rw [hck] at hci; exact ControlSymbol.noConfusion hci
      have hfail (x : Fin 4 → Bool) (hxi : x i = true) (hxk : x k = false)
          (hval : cycleVec4 x + cycleVec4 (Function.update x k true) = 0) : False := by
        have hm : ControlString.matches (Function.update c k .zero) x = true := by
          rw [ControlString.matches_iff]
          intro j
          by_cases hjk : j = k
          · subst hjk; simp [hxk]
          · rw [Function.update_of_ne hjk]
            by_cases hji : j = i
            · subst hji; simp [hci, hxi]
            · simp [hrest j hji]
        have h1 := hcomp2 x hm
        rw [hval] at h1
        exact zero_ne_one h1
      fin_cases i <;> fin_cases k
      · exact hne_ki rfl
      · exact hfail ![true, false, false, false] rfl rfl (by decide)
      · exact hfail ![true, true, false, false] rfl rfl (by decide)
      · exact hfail ![true, true, false, false] rfl rfl (by decide)
      · exact hfail ![false, true, false, true] rfl rfl (by decide)
      · exact hne_ki rfl
      · exact hfail ![true, true, false, false] rfl rfl (by decide)
      · exact hfail ![true, true, false, false] rfl rfl (by decide)
      · exact hfail ![false, true, true, false] rfl rfl (by decide)
      · exact hfail ![true, false, true, true] rfl rfl (by decide)
      · exact hne_ki rfl
      · exact hfail ![true, true, true, false] rfl rfl (by decide)
      · exact hfail ![false, true, false, true] rfl rfl (by decide)
      · exact hfail ![true, false, true, true] rfl rfl (by decide)
      · exact hfail ![true, true, false, true] rfl rfl (by decide)
      · exact hne_ki rfl

/-- Counterexample witnessing an infinite 2-cycle in the unguarded literal Subroutine 1
(`al_sub:W_implementation`, `main.tex:823-852`): for `n = 4` and `b = cycleVec4`
(`0000011010010110`),
1. `b ≠ 0` and `b' := b + c00II.kroneckerVec` satisfies `b' ≠ 0`, `b' ≠ b`, and
   `b' + c00II.kroneckerVec = b`.
2. For BOTH `b` and `b'`, layers `1` and `2` have no full or semi-full nodes, layer `1` has no
   complementary cuts, `c00II` is a layer-2 complementary-cut candidate, and EVERY layer-2
   complementary-cut candidate matches `0000` — so every independent set of candidates has size
   `≤ 1`, making `[c00II]` a valid maximum independent set on both `b` and `b'`. -/
theorem source_note_subroutine1_cycle :
    let b' := cycleVec4 + c00II.kroneckerVec
    cycleVec4 ≠ 0 ∧ b' ≠ 0 ∧ b' ≠ cycleVec4 ∧ b' + c00II.kroneckerVec = cycleVec4 ∧
      (∀ c : ControlString 4, c.controlCount ≤ 2 → ¬IsSemiFullNode cycleVec4 c) ∧
      (∀ k : Fin 4, ¬IsComplementaryCut cycleVec4 (fun _ ↦ .id) k) ∧
      IsComplementaryCut cycleVec4 ![.zero, .id, .id, .id] 1 ∧
      Function.update (![.zero, .id, .id, .id] : ControlString 4) 1 .zero = c00II ∧
      (∀ c : ControlString 4, ∀ k : Fin 4, c.controlCount = 1 →
        IsComplementaryCut cycleVec4 c k →
        ControlString.matches (Function.update c k .zero) (fun _ ↦ false) = true) ∧
      (∀ c : ControlString 4, c.controlCount ≤ 2 → ¬IsSemiFullNode b' c) ∧
      (∀ k : Fin 4, ¬IsComplementaryCut b' (fun _ ↦ .id) k) ∧
      IsComplementaryCut b' ![.id, .zero, .id, .id] 0 ∧
      Function.update (![.id, .zero, .id, .id] : ControlString 4) 0 .zero = c00II ∧
      (∀ c : ControlString 4, ∀ k : Fin 4, c.controlCount = 1 →
        IsComplementaryCut b' c k →
        ControlString.matches (Function.update c k .zero) (fun _ ↦ false) = true) := by
  intro b'
  have hb_ne : cycleVec4 ≠ 0 := by
    intro h
    have h1 := congrFun h ![false, false, false, true]
    have hv : cycleVec4 ![false, false, false, true] = 1 := by decide
    rw [hv] at h1; exact one_ne_zero h1
  have hb'_ne : b' ≠ 0 := by
    intro h
    have h1 := congrFun h ![false, false, false, false]
    have hv : b' ![false, false, false, false] = 1 := by
      simp only [b', cycleVec4_xor_eq_comp]; decide
    rw [hv] at h1; exact one_ne_zero h1
  have hne : b' ≠ cycleVec4 := by
    intro h
    have h1 := congrFun h ![false, false, false, false]
    have hv1 : b' ![false, false, false, false] = 1 := by
      simp only [b', cycleVec4_xor_eq_comp]; decide
    have hv2 : cycleVec4 ![false, false, false, false] = 0 := by decide
    rw [hv1, hv2] at h1; exact one_ne_zero h1
  have hret : b' + c00II.kroneckerVec = cycleVec4 := by
    funext x
    simp only [b', Pi.add_apply, add_assoc, zmod2_add_self_e, add_zero]
  have hcomp_b : IsComplementaryCut cycleVec4 ![.zero, .id, .id, .id] 1 := by
    rw [isComplementaryCut_iff]
    refine ⟨rfl, fun x hx ↦ ?_⟩
    have hx0 : x 0 = false := by
      have := (ControlString.matches_iff _ x).mp hx 0; simpa using this
    have hx1 : x 1 = false := by
      have := (ControlString.matches_iff _ x).mp hx 1; simpa using this
    unfold cycleVec4
    have h0' : Function.update x 1 true 0 = false := by simp [hx0]
    have h1' : Function.update x 1 true 1 = true := by simp
    have h2' : Function.update x 1 true 2 = x 2 := by simp
    have h3' : Function.update x 1 true 3 = x 3 := by simp
    rw [hx0, hx1, h0', h1', h2', h3']
    cases x 2 <;> cases x 3 <;> decide
  have hupd_b : Function.update (![.zero, .id, .id, .id] : ControlString 4) 1 .zero = c00II := by
    funext i; fin_cases i <;> rfl
  have hcomp_b' : IsComplementaryCut b' ![.id, .zero, .id, .id] 0 := by
    rw [isComplementaryCut_iff]
    refine ⟨rfl, fun x hx ↦ ?_⟩
    have hx0 : x 0 = false := by
      have := (ControlString.matches_iff _ x).mp hx 0; simpa using this
    have hx1 : x 1 = false := by
      have := (ControlString.matches_iff _ x).mp hx 1; simpa using this
    simp only [b', cycleVec4_xor_eq_comp]
    unfold cycleVec4 cycleAut
    have h0' : Function.update x 0 true 0 = true := by simp
    have h1' : Function.update x 0 true 1 = false := by simp [hx1]
    have h2' : Function.update x 0 true 2 = x 2 := by simp
    have h3' : Function.update x 0 true 3 = x 3 := by simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hx0, hx1,
      h0', h1', h2', h3']
    cases x 2 <;> cases x 3 <;> decide
  have hupd_b' : Function.update (![.id, .zero, .id, .id] : ControlString 4) 0 .zero = c00II := by
    funext i; fin_cases i <;> rfl
  let autSym : ControlString 4 → ControlString 4 := fun c ↦
    ![c 1, c 0, match c 2 with | .zero => .one | .one => .zero | .id => .id, c 3]
  have haut_inv (x : Fin 4 → Bool) : cycleAut (cycleAut x) = x := by
    funext i; fin_cases i <;> simp [cycleAut]
  have haut_match (c : ControlString 4) (x : Fin 4 → Bool) :
      (autSym c).matches (cycleAut x) = c.matches x := by
    apply Bool.eq_iff_iff.mpr
    rw [ControlString.matches_iff, ControlString.matches_iff]
    constructor
    · intro h i
      fin_cases i
      · simpa [autSym, cycleAut] using h 1
      · simpa [autSym, cycleAut] using h 0
      · have h2 := h 2
        simp only [autSym, cycleAut, Matrix.cons_val] at h2
        cases hc2 : c 2 <;> cases hx2 : x 2 <;> simp_all
      · simpa [autSym, cycleAut] using h 3
    · intro h i
      fin_cases i
      · simpa [autSym, cycleAut] using h 1
      · simpa [autSym, cycleAut] using h 0
      · have h2 := h 2
        dsimp only [autSym, cycleAut]
        cases hc2 : c 2 <;> cases hx2 : x 2 <;> simp_all
      · simpa [autSym, cycleAut] using h 3
  have haut_cc (c : ControlString 4) : (autSym c).controlCount = c.controlCount := by
    have haut2 : autSym c 2 =
        match c 2 with | .zero => .one | .one => .zero | .id => .id := rfl
    rw [ControlString.controlCount_eq, ControlString.controlCount_eq]
    refine Finset.card_bij (fun i _ ↦ ![1, 0, 2, 3] i) ?_ ?_ ?_
    · intro i hi
      have hne' := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      fin_cases i
      · simpa [autSym] using hne'
      · simpa [autSym] using hne'
      · change autSym c 2 ≠ .id at hne'
        rw [haut2] at hne'
        cases hc2 : c 2 <;> simp_all
      · simpa [autSym] using hne'
    · intro i _ j _ h
      fin_cases i <;> fin_cases j <;> simp_all
    · intro j hj
      have hne' := (Finset.mem_filter.mp hj).2
      refine ⟨![1, 0, 2, 3] j, ?_, by fin_cases j <;> decide⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      fin_cases j
      · simpa [autSym] using hne'
      · simpa [autSym] using hne'
      · change autSym c 2 ≠ .id
        rw [haut2]
        cases hc2 : c 2 <;> simp_all
      · simpa [autSym] using hne'
  have haut_id (c : ControlString 4) : (autSym c).idCount = c.idCount := by
    have h1 := c.controlCount_add_idCount
    have h2 := (autSym c).controlCount_add_idCount
    have h3 := haut_cc c
    omega
  have haut_mc (c : ControlString 4) : matchCount b' c = matchCount cycleVec4 (autSym c) := by
    rw [matchCount_eq, matchCount_eq]
    refine Finset.card_bij (fun x _ ↦ cycleAut x) ?_ ?_ ?_
    · intro x hx
      have ⟨hm, hnz⟩ := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [haut_match]; exact hm
      · rwa [← cycleVec4_xor_eq_comp]
    · intro x _ y _ h
      have := congrArg cycleAut h
      simpa [haut_inv] using this
    · intro y hy
      have ⟨hm, hnz⟩ := (Finset.mem_filter.mp hy).2
      refine ⟨cycleAut y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, haut_inv y⟩
      · rw [← haut_match, haut_inv]; exact hm
      · simp only [b', cycleVec4_xor_eq_comp, haut_inv]; exact hnz
  have hno_semi_b' : ∀ c : ControlString 4, c.controlCount ≤ 2 → ¬IsSemiFullNode b' c := by
    intro c hc hsemi
    rw [isSemiFullNode_iff_matchCount, haut_mc, ← haut_id] at hsemi
    exact cycleVec4_no_semiFull_le_two (autSym c) (by rw [haut_cc]; exact hc)
      ((isSemiFullNode_iff_matchCount _ _).mpr hsemi)
  have hno_l1_b' : ∀ k : Fin 4, ¬IsComplementaryCut b' (fun _ ↦ .id) k := by
    intro k hcomp
    obtain ⟨_, hk⟩ := (isComplementaryCut_iff _ _ _).mp hcomp
    fin_cases k
    · have h0 := hk ![false, true, true, false] (by
        rw [ControlString.matches_iff]; intro i; fin_cases i <;> simp)
      exact zero_ne_one (Eq.trans (by simp only [b', cycleVec4_xor_eq_comp]; decide) h0)
    · have h0 := hk ![true, false, true, true] (by
        rw [ControlString.matches_iff]; intro i; fin_cases i <;> simp)
      exact zero_ne_one (Eq.trans (by simp only [b', cycleVec4_xor_eq_comp]; decide) h0)
    · have h0 := hk ![true, true, false, false] (by
        rw [ControlString.matches_iff]; intro i; fin_cases i <;> simp)
      exact zero_ne_one (Eq.trans (by simp only [b', cycleVec4_xor_eq_comp]; decide) h0)
    · have h0 := hk ![true, true, false, false] (by
        rw [ControlString.matches_iff]; intro i; fin_cases i <;> simp)
      exact zero_ne_one (Eq.trans (by simp only [b', cycleVec4_xor_eq_comp]; decide) h0)
  have hl2_b' : ∀ c : ControlString 4, ∀ k : Fin 4, c.controlCount = 1 →
      IsComplementaryCut b' c k →
      ControlString.matches (Function.update c k .zero) (fun _ ↦ false) = true := by
    intro c k hc1 hcomp
    obtain ⟨hck, hcomp2⟩ := (isComplementaryCut_iff _ _ _).mp hcomp
    rw [ControlString.matches_iff]
    intro i
    by_cases hik : i = k
    · subst hik; simp
    · rw [Function.update_of_ne hik]
      cases hci : c i with
      | zero => simp
      | id   => simp
      | one  =>
        exfalso
        have hrest : ∀ j : Fin 4, j ≠ i → c j = .id := by
          intro j hji
          by_contra hjne
          rw [ControlString.controlCount_eq] at hc1
          have hsub : ({i, j} : Finset (Fin 4)) ⊆
              Finset.univ.filter fun m : Fin 4 ↦ c m ≠ .id := by
            intro m hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl
            · simp [hci]
            · simp [hjne]
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_pair hji.symm] at hcard
          omega
        have hne_ki : k ≠ i := fun h ↦ by
          subst h; rw [hck] at hci; exact ControlSymbol.noConfusion hci
        have hfail (x : Fin 4 → Bool) (hxi : x i = true) (hxk : x k = false)
            (hval : b' x + b' (Function.update x k true) = 0) : False := by
          have hm : ControlString.matches (Function.update c k .zero) x = true := by
            rw [ControlString.matches_iff]
            intro j
            by_cases hjk : j = k
            · subst hjk; simp [hxk]
            · rw [Function.update_of_ne hjk]
              by_cases hji : j = i
              · subst hji; simp [hci, hxi]
              · simp [hrest j hji]
          have h1 := hcomp2 x hm
          rw [hval] at h1
          exact zero_ne_one h1
        fin_cases i <;> fin_cases k
        · exact hne_ki rfl
        · exact hfail ![true, false, false, false] rfl rfl
            (by simp only [b', cycleVec4_xor_eq_comp]; decide)
        · exact hfail ![true, true, false, false] rfl rfl
            (by simp only [b', cycleVec4_xor_eq_comp]; decide)
        · exact hfail ![true, true, false, false] rfl rfl
            (by simp only [b', cycleVec4_xor_eq_comp]; decide)
        · exact hfail ![false, true, false, true] rfl rfl
            (by simp only [b', cycleVec4_xor_eq_comp]; decide)
        · exact hne_ki rfl
        · exact hfail ![true, true, false, false] rfl rfl
            (by simp only [b', cycleVec4_xor_eq_comp]; decide)
        · exact hfail ![true, true, false, false] rfl rfl
            (by simp only [b', cycleVec4_xor_eq_comp]; decide)
        · exact hfail ![false, true, true, false] rfl rfl
            (by simp only [b', cycleVec4_xor_eq_comp]; decide)
        · exact hfail ![true, false, true, true] rfl rfl
            (by simp only [b', cycleVec4_xor_eq_comp]; decide)
        · exact hne_ki rfl
        · exact hfail ![true, true, true, false] rfl rfl
            (by simp only [b', cycleVec4_xor_eq_comp]; decide)
        · exact hfail ![false, true, false, true] rfl rfl
            (by simp only [b', cycleVec4_xor_eq_comp]; decide)
        · exact hfail ![true, false, true, true] rfl rfl
            (by simp only [b', cycleVec4_xor_eq_comp]; decide)
        · exact hfail ![true, true, false, true] rfl rfl
            (by simp only [b', cycleVec4_xor_eq_comp]; decide)
        · exact hne_ki rfl
  exact ⟨hb_ne, hb'_ne, hne, hret, cycleVec4_no_semiFull_le_two, cycleVec4_no_layer1_compl,
    hcomp_b, hupd_b, cycleVec4_layer2_compl_matches_zero, hno_semi_b', hno_l1_b', hcomp_b',
    hupd_b', hl2_b'⟩

/-! ### Worked example from Fig. 7(b) (`main.tex:777`) and end-to-end pipeline -/

/-- Fig. 7(b) worked example (`main.tex:777`): the 3-qubit parity vector `10010110` is implemented
by the 3 single-controlled MCX gates `[0II, I0I, II0]` (saving 1 gate over the 4-gate direct
decomposition). -/
theorem fig7b_three_gate_decomp :
    let cs : List (ControlString 3) :=
      [![.zero, .id, .id], ![.id, .zero, .id], ![.id, .id, .zero]]
    (cs.map mcxGate).prod = shiftGate fig7bVec ∧
      cs.length = 3 ∧ (directDecomposition fig7bVec).card = 4 := by
  intro cs
  refine ⟨?_, rfl, ?_⟩
  · rw [listProd_mcxGate_eq_shiftGate_iff]
    funext x
    let c0 : ControlString 3 := ![.zero, .id, .id]
    let c1 : ControlString 3 := ![.id, .zero, .id]
    let c2 : ControlString 3 := ![.id, .id, .zero]
    change c0.kroneckerVec x + (c1.kroneckerVec x + (c2.kroneckerVec x + 0)) = fig7bVec x
    rw [add_zero, ControlString.kroneckerVec_eq_ite, ControlString.kroneckerVec_eq_ite,
      ControlString.kroneckerVec_eq_ite]
    have h0 : c0.matches x = true ↔ x 0 = false := by
      rw [ControlString.matches_iff]
      exact ⟨fun h ↦ by simpa [c0] using h 0, fun h i ↦ by fin_cases i <;> simp [c0, h]⟩
    have h1 : c1.matches x = true ↔ x 1 = false := by
      rw [ControlString.matches_iff]
      exact ⟨fun h ↦ by simpa [c1] using h 1, fun h i ↦ by fin_cases i <;> simp [c1, h]⟩
    have h2 : c2.matches x = true ↔ x 2 = false := by
      rw [ControlString.matches_iff]
      exact ⟨fun h ↦ by simpa [c2] using h 2, fun h i ↦ by fin_cases i <;> simp [c2, h]⟩
    have he0 : (if c0.matches x = true then (1 : ZMod 2) else 0) = if x 0 = false then 1 else 0 :=
      by
      by_cases hx : x 0 = false
      · rw [ite_eq_left (h0.mpr hx), ite_eq_left hx]
      · rw [ite_eq_right (mt h0.mp hx), ite_eq_right hx]
    have he1 : (if c1.matches x = true then (1 : ZMod 2) else 0) = if x 1 = false then 1 else 0 :=
      by
      by_cases hx : x 1 = false
      · rw [ite_eq_left (h1.mpr hx), ite_eq_left hx]
      · rw [ite_eq_right (mt h1.mp hx), ite_eq_right hx]
    have he2 : (if c2.matches x = true then (1 : ZMod 2) else 0) = if x 2 = false then 1 else 0 :=
      by
      by_cases hx : x 2 = false
      · rw [ite_eq_left (h2.mpr hx), ite_eq_left hx]
      · rw [ite_eq_right (mt h2.mp hx), ite_eq_right hx]
    rw [he0, he1, he2, fig7bVec_apply]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> decide
  · rw [card_directDecomposition, hammingWeight_eq]
    have hfilt : (Finset.univ.filter fun x : Fin 3 → Bool ↦ fig7bVec x ≠ 0) =
        Finset.univ.filter fun x : Fin 3 → Bool ↦
          (if xor (xor (x 0) (x 1)) (x 2) = false then (1 : ZMod 2) else 0) ≠ 0 := by
      congr 1; ext x; rw [fig7bVec_apply]
    rw [hfilt]
    decide

/-- For every precision `L ≥ 2` and every nonzero real vector `v : (Fin n → Bool) → ℝ`, the
classically preprocessed binary matrix `B = classicalPreprocess L v` has strictly positive FLAG
success probability `0 < encodedDensity B`. -/
theorem encodedDensity_pos_of_classicalPreprocess {n L : ℕ} (hL : 2 ≤ L)
    {v : (Fin n → Bool) → ℝ} (hv : v ≠ 0) :
    0 < encodedDensity (classicalPreprocess L v) := by
  let B := classicalPreprocess L v
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hmax : ∃ x₀ : Fin n → Bool, |v x₀| = ‖v‖ := by
    obtain ⟨x₀, _, hx₀⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin n → Bool)) (fun x ↦ ‖v x‖)
        ⟨fun _ ↦ false, Finset.mem_univ _⟩
    refine ⟨x₀, le_antisymm ?_ ?_⟩
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm v x₀
    · rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      intro x
      simpa [Real.norm_eq_abs] using hx₀ x (Finset.mem_univ x)
  obtain ⟨x₀, hx₀⟩ := hmax
  have herr := abs_reconstructed_sub_normalized_le (by omega : 1 ≤ L) hv x₀
  have hpow_le : (2 : ℝ)⁻¹ ^ (L - 1) ≤ (2 : ℝ)⁻¹ := by
    calc (2 : ℝ)⁻¹ ^ (L - 1) ≤ (2 : ℝ)⁻¹ ^ (1 : ℕ) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = (2 : ℝ)⁻¹ := pow_one _
  have herr_lt : |reconstructedAmplitude (B x₀) - v x₀ / ‖v‖| < 1 := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have h1 : (Real.pi / 2) * (2 : ℝ)⁻¹ ^ (L - 1) ≤ (Real.pi / 2) * (2 : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left hpow_le (by positivity)
    linarith
  have hunit : |v x₀ / ‖v‖| = 1 := by
    rw [abs_div, abs_of_pos hnorm_pos, hx₀, div_self (ne_of_gt hnorm_pos)]
  have hrec_pos : 0 < |reconstructedAmplitude (B x₀)| := by
    have htri : |v x₀ / ‖v‖| - |reconstructedAmplitude (B x₀)| ≤
        |reconstructedAmplitude (B x₀) - v x₀ / ‖v‖| := by
      have := abs_sub_abs_le_abs_sub (v x₀ / ‖v‖) (reconstructedAmplitude (B x₀))
      rwa [abs_sub_comm] at this
    linarith
  have hsq_pos : 0 < reconstructedAmplitude (B x₀) ^ 2 := by
    have hne : reconstructedAmplitude (B x₀) ≠ 0 := abs_pos.mp hrec_pos
    exact sq_pos_of_ne_zero hne
  rw [encodedDensity_eq]
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  refine div_pos ?_ h2pos
  have hterm : reconstructedAmplitude (B x₀) ^ 2 ≤
      ∑ x : Fin n → Bool, reconstructedAmplitude (B x) ^ 2 :=
    Finset.single_le_sum (f := fun x : Fin n → Bool ↦ reconstructedAmplitude (B x) ^ 2)
      (fun x _ ↦ sq_nonneg _) (Finset.mem_univ x₀)
  linarith

/-- End-to-end MCX amplitude encoding theorem combining Algorithm 1 (`classicalPreprocess`),
cycle-guarded Subroutine 1 (`constructW`), TSP permutation optimization (`exists_optimal_tsp_perm`),
and Algorithm 2 (`mcxAmplitudeEncoderCircuit`) into one zero-oracle `Cslib.Quantum.Circuit (n + 2)`.
For any `n ≥ 1`, precision `L ≥ 1`, and nonzero real vector `v : (Fin n → Bool) → ℝ`, there exists
a TSP-optimal column permutation `σ` such that running the executable `(n + 2)`-qubit circuit on
`|0…0⟩` prepares `targetState B` with:
1. complete TARGET disentanglement (`measureProb_target_true = 0`),
2. exact FLAG = `|1⟩` success probability `encodedDensity B`,
3. exact total gate count `n + L + tspCost B (fun b ↦ (constructW hn b).length) σ` minimal over
   all valid path permutations, and
4. uniform amplitude approximation error at most `(π / 2) * 2 ^ (-(L - 1))`. -/
theorem end_to_end_mcx_amplitude_encoding {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L)
    {v : (Fin n → Bool) → ℝ} (hv : v ≠ 0) :
    let B := classicalPreprocess L v
    ∃ σ : Equiv.Perm (Fin (L + 2)),
      IsPathPerm L σ ∧
      (∀ τ : Equiv.Perm (Fin (L + 2)), IsPathPerm L τ →
        tspCost B (fun b ↦ (constructW hn b).length) σ ≤
          tspCost B (fun b ↦ (constructW hn b).length) τ) ∧
      Circuit.run (mcxAmplitudeEncoderCircuit B σ (constructW hn)) (fun _ ↦ false) =
        targetState B ∧
      Cslib.Quantum.measureProb (targetState B)
          (Finset.univ.filter fun z : Fin (n + 2) → Bool ↦ regTarget z = true) = 0 ∧
      Cslib.Quantum.measureProb (targetState B)
          (Finset.univ.filter fun z : Fin (n + 2) → Bool ↦ regFlag z = true) =
        encodedDensity B ∧
      (mcxAmplitudeEncoderCircuit B σ (constructW hn)).length =
        n + L + tspCost B (fun b ↦ (constructW hn b).length) σ ∧
      ∀ x : Fin n → Bool,
        |reconstructedAmplitude (B x) - v x / ‖v‖| ≤
          (Real.pi / 2) * (2 : ℝ)⁻¹ ^ (L - 1) := by
  intro B
  obtain ⟨σ, hσ, hmin⟩ := exists_optimal_tsp_perm B (fun b ↦ (constructW hn b).length)
  refine ⟨σ, hσ, hmin,
    run_mcxAmplitudeEncoderCircuit B hσ (constructW hn) (fun b ↦ (constructW_sound hn b).1),
    measureProb_target_true_targetState B,
    measureProb_flag_true_targetState B,
    length_mcxAmplitudeEncoderCircuit B σ (constructW hn),
    fun x ↦ abs_reconstructed_sub_normalized_le hL hv x⟩

/-- Concrete intended-domain non-vacuity witness instantiating `end_to_end_mcx_amplitude_encoding`
and `postMeasure_flag_true_targetState` on the 3-qubit, 5-bit Section 2.1 vector
`v = (15, 13, 10, -11, 12, -15, 5, 16) / √1265` (`main.tex:278`). -/
theorem example_end_to_end_nonvacuous :
    let v : (Fin 3 → Bool) → ℝ :=
      fun x ↦ (![(15 : ℝ), 13, 10, -11, 12, -15, 5, 16] ⟨bitsToNat x, bitsToNat_lt x⟩) /
        Real.sqrt 1265
    let B := classicalPreprocess 5 v
    let Ψ : EuclideanSpace ℂ (Bool × ((Fin 3 → Bool) × Bool)) :=
      WithLp.toLp 2 (fun p ↦ (targetState B).ofLp ((regFlagEquiv 3).symm p))
    v ≠ 0 ∧ 0 < encodedDensity B ∧
      ∃ σ : Equiv.Perm (Fin 7),
        IsPathPerm 5 σ ∧
        Circuit.run (mcxAmplitudeEncoderCircuit B σ (constructW (by omega : 1 ≤ 3)))
          (fun _ ↦ false) = targetState B ∧
        Cslib.Quantum.postMeasure true Ψ =
          Cslib.Quantum.prodState (goodState B) (Cslib.Quantum.ket false) ∧
        ‖Cslib.Quantum.postMeasure true Ψ‖ = 1 := by
  intro v B Ψ
  have hv : v ≠ 0 := by
    intro h
    have h7 := congrFun h ![true, true, true]
    have hbits : bitsToNat (![true, true, true] : Fin 3 → Bool) = 7 := by
      rw [bitsToNat_eq]; decide
    have hv7 : v ![true, true, true] = 16 / Real.sqrt 1265 := by
      simp only [v, hbits]
      rfl
    rw [hv7] at h7
    simp only [Pi.zero_apply] at h7
    have hpos : (0 : ℝ) < 16 / Real.sqrt 1265 := by positivity
    linarith
  have hρ : 0 < encodedDensity B :=
    encodedDensity_pos_of_classicalPreprocess (by omega : 2 ≤ 5) hv
  obtain ⟨σ, hσ, _, hrun, _, _, _, _⟩ :=
    end_to_end_mcx_amplitude_encoding (by omega : 1 ≤ 3) (by omega : 1 ≤ 5) hv
  have ⟨hpost, hnorm⟩ := postMeasure_flag_true_targetState B hρ
  exact ⟨hv, hρ, σ, hσ, hrun, hpost, hnorm⟩

end Papers.arxiv_2505_06054
