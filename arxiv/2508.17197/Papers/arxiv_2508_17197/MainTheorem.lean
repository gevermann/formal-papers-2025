module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingquan Luo, Lvzhou Li, "Optimal Circuit
   Size for Fixed-Hamming-Weight Quantum States Preparation", arXiv:2508.17197,
   https://arxiv.org/abs/2508.17197. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Controlled
public import Papers.arxiv_2508_17197.Synthesis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Main Theorem, Boundary Counterexamples, and Non-Vacuity Witnesses (`arXiv:2508.17197`)

This module establishes the main results of `arXiv:2508.17197` (Theorem 1,
`main.tex:157-159` and restatement `main.tex:356-358`), together with sharp boundary repairs,
the arity lower-bound counterexample for `k = n`, the `n = 0, k = 0` exact-phase obstruction,
and concrete non-degenerate intended-domain witnesses (including the paper's `(n, k) = (3, 2)`
example and an `(n, k) = (5, 2)` multi-ancilla witness).

## Main results

* `Papers.arxiv_2508_17197.exists_circuit_hwk_of_lt`: sharp repair of Theorem 1 for `k < n`
  — exact preparation over `hwkGateSet` using `max(0, n - 3)` ancillas and at most
  `11 * choose n k` gates.
* `Papers.arxiv_2508_17197.exists_uniform_const_hwk_of_lt`: uniform asymptotic `O(choose n k)`
  form for all `k < n`.
* `Papers.arxiv_2508_17197.exists_circuit_hwk_all`: full-range exact preparation for all
  `1 ≤ n` and any HW-`k` state in at most `10 * choose n k + k` gates using `max(0, n - 3)`
  ancillas.
* `Papers.arxiv_2508_17197.circuit_size_lower_bound_allOnes`: every bounded-arity (`≤ r`)
  circuit preparing `α |1^n⟩ ⊗ |0^m⟩` (`|α| = 1`) from `|0^{n+m}⟩` has at least `n / r` gates.
* `Papers.arxiv_2508_17197.not_uniform_choose_bound_all`,
  `Papers.arxiv_2508_17197.not_uniform_choose_bound_hwkGateSet`: compiling counterexamples
  showing that a uniform `O(choose n k)` circuit-size bound fails when `k = n` is included
  (even up to global phase).
* `Papers.arxiv_2508_17197.not_exact_phase_zero_qubits`: exact global-phase obstruction for
  `n = 0, k = 0` with positive-arity gates.
* `Papers.arxiv_2508_17197.witness_n3_k2`, `Papers.arxiv_2508_17197.witness_n5_k2`:
  non-degenerate joint-hypothesis witnesses.
-/

public section

namespace Papers.arxiv_2508_17197

open Cslib Cslib.Quantum Finset

/-! ### Main Theorem 1 (`\label{thm:hwk}`, `main.tex:157-159, 356-358`) -/

/-- **Theorem 1 (`\label{thm:hwk}`, sharp repair for `k < n`)**: for any integers `n, k` with
`k < n` (which implies `1 ≤ n`), every `n`-qubit HW-`k` state `ψ` can be prepared exactly by a
quantum circuit over `hwkGateSet` (`X`, `CNOT`, `Toffoli`, `R_y`, `R_z`, controlled-`R_y`,
controlled-`R_z`) using `ancillaCount n = max(0, n - 3)` ancillary qubits and circuit size at
most `11 * choose n k`. -/
theorem exists_circuit_hwk_of_lt (n k : ℕ) (hkn : k < n) (ψ : Qubits n) (hψ : IsHWState k ψ) :
    ∃ C : Circuit (totalQubits n),
      Circuit.IsOver hwkGateSet C ∧
        C.run (fun _ => false) = embedState (workEmb n) (fun _ => false) ψ ∧
        C.length ≤ 11 * Nat.choose n k :=
  ⟨hwkCircuit n k ψ, isOver_hwkCircuit n k ψ,
    run_hwkCircuit (by omega) hψ, length_hwkCircuit_le_of_lt hkn ψ⟩

/-- **Uniform `O(choose n k)` form of Theorem 1 for `k < n`**: there exists a universal constant
`K` (namely `K = 11`) such that for all `n, k` with `k < n`, every `n`-qubit HW-`k` state is
prepared exactly over `hwkGateSet` using `max(0, n - 3)` ancillas and at most `K * choose n k`
gates. -/
theorem exists_uniform_const_hwk_of_lt :
    ∃ K : ℕ, ∀ (n k : ℕ), k < n → ∀ (ψ : Qubits n), IsHWState k ψ →
      ∃ C : Circuit (totalQubits n),
        Circuit.IsOver hwkGateSet C ∧
          C.run (fun _ => false) = embedState (workEmb n) (fun _ => false) ψ ∧
          C.length ≤ K * Nat.choose n k :=
  ⟨11, fun n k hkn ψ hψ => exists_circuit_hwk_of_lt n k hkn ψ hψ⟩

/-- **Full-range sharp repair of Theorem 1 (`1 ≤ n`)**: for every `1 ≤ n` and any `k` (`k ≤ n` is
implied by `IsHWState k ψ`), every `n`-qubit HW-`k` state is prepared exactly over `hwkGateSet`
using `max(0, n - 3)` ancillas and circuit size at most `10 * choose n k + k` (which equals
`O(choose n k)` for `k < n` and `n + 1` for `k = n`). -/
theorem exists_circuit_hwk_all (n k : ℕ) (hn : 1 ≤ n) (ψ : Qubits n) (hψ : IsHWState k ψ) :
    ∃ C : Circuit (totalQubits n),
      Circuit.IsOver hwkGateSet C ∧
        C.run (fun _ => false) = embedState (workEmb n) (fun _ => false) ψ ∧
        C.length ≤ 10 * Nat.choose n k + k :=
  ⟨hwkCircuit n k ψ, isOver_hwkCircuit n k ψ,
    run_hwkCircuit hn hψ, length_hwkCircuit_le hn hψ.le_length ψ⟩

/-- Up-to-global-phase preparation at `n = 0, k = 0` using the empty circuit (`0` gates, `0`
ancillas). -/
theorem exists_circuit_hwk_up_to_phase_zero (ψ : Qubits 0) (hψ : IsHWState 0 ψ) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ ∃ C : Circuit (totalQubits 0),
      Circuit.IsOver hwkGateSet C ∧
        C.run (fun _ => false) = α • embedState (workEmb 0) (fun _ => false) ψ ∧
        C.length ≤ 11 * Nat.choose 0 0 := by
  have hnorm0 : ‖ψ.ofLp (fun _ => false)‖ = 1 := by
    have hsq : ∑ x : Fin 0 → Bool, ‖ψ.ofLp x‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hψ.norm_eq_one, one_pow]
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {fun _ => false} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i; exact Fin.elim0 i
    rw [huniq, Finset.sum_singleton] at hsq
    nlinarith [norm_nonneg (ψ.ofLp (fun _ => false))]
  have hne0 : ψ.ofLp (fun _ => false) ≠ 0 := by
    intro h; rw [h, norm_zero] at hnorm0; norm_num at hnorm0
  refine ⟨(ψ.ofLp (fun _ => false))⁻¹, by simp [hnorm0], [], (fun g hg => nomatch hg), ?_,
    by simp⟩
  ext y
  have hy0 : y = fun _ => false := funext fun i => Fin.elim0 i
  subst hy0
  simp only [Circuit.run, Circuit.eval_nil, ket_apply, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, embedState_apply]
  have hagree : AgreeOff (workEmb 0) (fun _ => false) (fun _ => false) := AgreeOff.refl _ _
  rw [ite_eq_left hagree]
  have hcomp : ((fun _ : Fin (totalQubits 0) => false) ∘ workEmb 0) = fun _ => false := rfl
  rw [hcomp, inv_mul_cancel₀ hne0]

/-! ### Arity lower bound and boundary counterexamples (`k = n` and `n = 0`) -/

/-- Set of qubit wires touched by at least one gate in a circuit `C`. -/
def touchedWires {N : ℕ} : Circuit N → Finset (Fin N)
  | [] => ∅
  | g :: C => (Finset.univ.image g.wires) ∪ touchedWires C

private theorem card_touchedWires_le {N r : ℕ} (C : Circuit N)
    (hr : ∀ g ∈ C, g.arity ≤ r) :
    (touchedWires C).card ≤ r * C.length := by
  induction C with
  | nil => simp [touchedWires]
  | cons g C ih =>
    simp only [touchedWires, List.length_cons]
    have hg : g.arity ≤ r := hr g List.mem_cons_self
    have hC : ∀ g' ∈ C, g'.arity ≤ r := fun g' hg' => hr g' (List.mem_cons_of_mem _ hg')
    have h1 : (Finset.univ.image g.wires).card ≤ g.arity := by
      calc
        (Finset.univ.image g.wires).card ≤ (Finset.univ : Finset (Fin g.arity)).card :=
          Finset.card_image_le
        _ = g.arity := by simp
    have h2 := Finset.card_union_le (Finset.univ.image g.wires) (touchedWires C)
    have h3 := ih hC
    linarith [mul_add r C.length 1]

private theorem wires_ne_of_not_mem_touchedWires {N : ℕ} (C : Circuit N) {q : Fin N}
    (hq : q ∉ touchedWires C) :
    ∀ g ∈ C, ∀ i, g.wires i ≠ q := by
  induction C with
  | nil => intro g hg; cases hg
  | cons g C ih =>
    simp only [touchedWires, Finset.mem_union, not_or] at hq
    intro g' hg' i hi
    rcases List.mem_cons.mp hg' with rfl | hmem
    · exact hq.1 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    · exact ih hq.2 g' hmem i hi

/-- **Fundamental bounded-arity lower bound for preparing `|1^n⟩`**: any quantum circuit `C` on
`n + m` qubits whose gates each have arity at most `r` and which prepares `α |1^n⟩ ⊗ |0^m⟩`
(`|α| = 1`, arbitrary global phase, arbitrary number `m` of ancillas) from `|0^{n+m}⟩` must touch
all `n` working qubits, hence satisfies `n ≤ r * C.length`. -/
theorem circuit_size_lower_bound_allOnes {n m r : ℕ} {α : ℂ} (hα : ‖α‖ = 1)
    (C : Circuit (n + m)) (hr : ∀ g ∈ C, g.arity ≤ r)
    (hprep : C.run (fun _ => false) =
      α • embedState (blockEmb 0 (by omega)) (fun _ => false) (ket (fun _ : Fin n => true))) :
    n ≤ r * C.length := by
  let e : Fin n ↪ Fin (n + m) := blockEmb 0 (by omega)
  let y : Fin (n + m) → Bool := glue e (fun _ : Fin n => true) (fun _ => false)
  have hsub : Finset.univ.image e ⊆ touchedWires C := by
    intro q hq
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    by_contra hnot
    have hne := wires_ne_of_not_mem_touchedWires C hnot
    have hbit : y (e j) ≠ (fun _ => false) (e j) := by
      simp [y, glue_apply_emb]
    have hzero : (Circuit.matrix C : Matrix (Fin (n + m) → Bool) (Fin (n + m) → Bool) ℂ) y
        (fun _ => false) = 0 :=
      Circuit.matrix_eq_zero_of_ne hne hbit
    have hlhs : (C.run (fun _ => false)).ofLp y = 0 := by
      unfold Circuit.run
      rw [Circuit.eval_ket_apply, hzero]
    have hrhs : (α • embedState e (fun _ => false) (ket (fun _ : Fin n => true))).ofLp y = α := by
      rw [embedState_ket, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply,
        ite_eq_left rfl, mul_one]
    have hα0 : α = 0 := by
      have heq := congrArg (fun v : Qubits (n + m) => v.ofLp y) hprep
      rw [hlhs, hrhs] at heq
      exact heq.symm
    rw [hα0, norm_zero] at hα
    norm_num at hα
  calc
    n = (Finset.univ : Finset (Fin n)).card := by simp
    _ = (Finset.univ.image e).card := (Finset.card_image_of_injective _ e.injective).symm
    _ ≤ (touchedWires C).card := Finset.card_le_card hsub
    _ ≤ r * C.length := card_touchedWires_le C hr

/-- **Counterexample to an unrestricted uniform `O(choose n k)` bound (`main.tex:157-159,
356-358`)**: for every fixed maximum gate arity `r`, there is NO constant `K` such that for all
`n, k : ℕ` every `n`-qubit HW-`k` state can be prepared (even up to global phase) by a circuit of
gates of arity `≤ r` on `n + max(0, n - 3)` qubits with size `≤ K * choose n k`. Taking
`k = n = r * K + 1` gives `choose n n = 1` while `|1^n⟩` requires `r * C.length ≥ n > r * K`. -/
theorem not_uniform_choose_bound_all (r : ℕ) :
    ¬ ∃ K : ℕ, ∀ (n k : ℕ) (ψ : Qubits n), IsHWState k ψ →
      ∃ (α : ℂ) (C : Circuit (totalQubits n)),
        ‖α‖ = 1 ∧ (∀ g ∈ C, g.arity ≤ r) ∧
          C.run (fun _ => false) = α • embedState (workEmb n) (fun _ => false) ψ ∧
          C.length ≤ K * Nat.choose n k := by
  rintro ⟨K, hK⟩
  let n := r * K + 1
  let ψ : Qubits n := ket (fun _ : Fin n => true)
  have hwt : BitString.weight (fun _ : Fin n => true) = n := by
    simp [BitString.weight]
  have hψ : IsHWState n ψ := by
    have h := isHWState_ket (fun _ : Fin n => true)
    rwa [hwt] at h
  obtain ⟨α, C, hα, hr, hprep, hlen⟩ := hK n n ψ hψ
  have hlb : n ≤ r * C.length :=
    circuit_size_lower_bound_allOnes (m := ancillaCount n) hα C hr hprep
  rw [Nat.choose_self, mul_one] at hlen
  have hmul : r * C.length ≤ r * K := Nat.mul_le_mul_left r hlen
  omega

/-- Specialization of `not_uniform_choose_bound_all` to the paper's elementary gate set
`hwkGateSet` (all gates have arity `≤ 3`). -/
theorem not_uniform_choose_bound_hwkGateSet :
    ¬ ∃ K : ℕ, ∀ (n k : ℕ) (ψ : Qubits n), IsHWState k ψ →
      ∃ (α : ℂ) (C : Circuit (totalQubits n)),
        ‖α‖ = 1 ∧ Circuit.IsOver hwkGateSet C ∧
          C.run (fun _ => false) = α • embedState (workEmb n) (fun _ => false) ψ ∧
          C.length ≤ K * Nat.choose n k := by
  rintro ⟨K, hK⟩
  refine not_uniform_choose_bound_all 3 ⟨K, fun n k ψ hψ => ?_⟩
  obtain ⟨α, C, hα, hover, hprep, hlen⟩ := hK n k ψ hψ
  exact ⟨α, C, hα, fun g hg => arity_le_three_of_mem_hwkGateSet (hover g hg), hprep, hlen⟩

/-- Exact-phase counterexample at `n = 0, k = 0`: `(-1) • |()⟩` is a `0`-qubit HW-`0` state, yet
no circuit on `0` qubits using positive-arity gates (e.g. `hwkGateSet`) can prepare it with exact
global phase `-1` (every such circuit is empty and maps `|()⟩` to `|()⟩`). -/
theorem not_exact_phase_zero_qubits :
    ∃ ψ : Qubits 0, IsHWState 0 ψ ∧
      ¬ ∃ C : Circuit (totalQubits 0),
        (∀ g ∈ C, 1 ≤ g.arity) ∧
          C.run (fun _ => false) = embedState (workEmb 0) (fun _ => false) ψ := by
  let ψ : Qubits 0 := (-1 : ℂ) • ket (fun _ : Fin 0 => false)
  have hψ : IsHWState 0 ψ := by
    rw [isHWState_iff]
    refine ⟨by simp [ψ], fun x hx => ?_⟩
    have hw : BitString.weight x = 0 := by simp [BitString.weight]
    exact absurd hw hx
  refine ⟨ψ, hψ, ?_⟩
  rintro ⟨C, hpos, hprep⟩
  have hnil : C = [] := by
    cases C with
    | nil => rfl
    | cons g C =>
      have h1 : 1 ≤ g.arity := hpos g List.mem_cons_self
      exact Fin.elim0 (g.wires ⟨0, h1⟩)
  subst hnil
  have heq := congrArg (fun v : Qubits (totalQubits 0) => v.ofLp (fun _ => false)) hprep
  have hagree : AgreeOff (workEmb 0) (fun _ => false) (fun _ => false) := AgreeOff.refl _ _
  simp only [Circuit.run, Circuit.eval_nil, ket_apply, ↓reduceIte, embedState_apply, hagree,
    ψ, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at heq
  norm_num at heq

/-! ### Non-degenerate intended-domain joint non-vacuity witnesses -/

/-- Concrete `n = 3, k = 2` HW-`2` state (`main.tex:134-137`) with three distinct complex phases:
`(1 / √3) |110⟩ + (i / √3) |101⟩ + (-1 / √3) |011⟩`. -/
noncomputable def exampleState32 : Qubits 3 :=
  ((1 / Real.sqrt 3 : ℝ) : ℂ) • ket ![true, true, false] +
    (Complex.I * ((1 / Real.sqrt 3 : ℝ) : ℂ)) • ket ![true, false, true] +
    (-((1 / Real.sqrt 3 : ℝ) : ℂ)) • ket ![false, true, true]

/-- `exampleState32` is a genuine `3`-qubit HW-`2` quantum state. -/
theorem isHWState_exampleState32 : IsHWState 2 exampleState32 := by
  rw [isHWState_iff_sum_ket]
  have hw1 : BitString.weight (![true, true, false] : Fin 3 → Bool) = 2 := by decide
  have hw2 : BitString.weight (![true, false, true] : Fin 3 → Bool) = 2 := by decide
  have hw3 : BitString.weight (![false, true, true] : Fin 3 → Bool) = 2 := by decide
  have h12 : (![true, true, false] : Fin 3 → Bool) ≠ ![true, false, true] := by decide
  have h13 : (![true, true, false] : Fin 3 → Bool) ≠ ![false, true, true] := by decide
  have h23 : (![true, false, true] : Fin 3 → Bool) ≠ ![false, true, true] := by decide
  have hlayer : BitString.weightLayer 3 2 =
      {![true, true, false], ![true, false, true], ![false, true, true]} := by
    ext x
    simp only [BitString.mem_weightLayer, Finset.mem_insert, Finset.mem_singleton]
    have hx : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
    rw [hx]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> decide
  have ha1 : exampleState32.ofLp ![true, true, false] = ((1 / Real.sqrt 3 : ℝ) : ℂ) := by
    simp [exampleState32, h12, h13]
  have ha2 : exampleState32.ofLp ![true, false, true] =
      Complex.I * ((1 / Real.sqrt 3 : ℝ) : ℂ) := by
    simp [exampleState32, h12.symm, h23]
  have ha3 : exampleState32.ofLp ![false, true, true] = -((1 / Real.sqrt 3 : ℝ) : ℂ) := by
    simp [exampleState32, h13.symm, h23.symm]
  have hsq3 : ((1 / Real.sqrt 3 : ℝ)) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  constructor
  · rw [hlayer, Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_insert (by simp [h23]), Finset.sum_singleton, ha1, ha2, ha3]
    simp only [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 / Real.sqrt 3 by positivity)]
    linarith
  · rw [hlayer, Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_insert (by simp [h23]), Finset.sum_singleton, ha1, ha2, ha3]
    unfold exampleState32
    abel

/-- Joint-hypothesis non-vacuity witness for `exists_circuit_hwk_of_lt` on the paper's
`(n, k) = (3, 2)` example (`main.tex:134-137`, `0` ancillas, `choose 3 2 = 3`). -/
theorem witness_n3_k2 :
    ∃ C : Circuit (totalQubits 3),
      Circuit.IsOver hwkGateSet C ∧
        C.run (fun _ => false) = embedState (workEmb 3) (fun _ => false) exampleState32 ∧
        C.length ≤ 33 := by
  have h33 : 11 * Nat.choose 3 2 = 33 := by decide
  rw [← h33]
  exact exists_circuit_hwk_of_lt 3 2 (by omega) exampleState32 isHWState_exampleState32

/-- Concrete `n = 5, k = 2` HW-`2` state with two ancillas (`ancillaCount 5 = 2`), exercising
multi-level ancilla chaining (`q₅ → a₄ → a₃`) with nontrivial complex phases:
`((3 / 5) : ℂ) |11000⟩ + ((4 / 5) * i) |00011⟩`. -/
noncomputable def exampleState52 : Qubits 5 :=
  ((3 / 5 : ℝ) : ℂ) • ket ![true, true, false, false, false] +
    (Complex.I * ((4 / 5 : ℝ) : ℂ)) • ket ![false, false, false, true, true]

/-- `exampleState52` is a genuine `5`-qubit HW-`2` quantum state. -/
theorem isHWState_exampleState52 : IsHWState 2 exampleState52 := by
  have hw1 : BitString.weight (![true, true, false, false, false] : Fin 5 → Bool) = 2 := by decide
  have hw2 : BitString.weight (![false, false, false, true, true] : Fin 5 → Bool) = 2 := by decide
  have hne : (![true, true, false, false, false] : Fin 5 → Bool) ≠
      ![false, false, false, true, true] := by decide
  have hsupp : ∀ x : Fin 5 → Bool, BitString.weight x ≠ 2 → exampleState52.ofLp x = 0 := by
    intro x hx
    have hx1 : x ≠ ![true, true, false, false, false] := fun h => hx (h ▸ hw1)
    have hx2 : x ≠ ![false, false, false, true, true] := fun h => hx (h ▸ hw2)
    simp [exampleState52, hx1, hx2]
  have hnorm_sq : ‖exampleState52‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsub : ({![true, true, false, false, false],
        ![false, false, false, true, true]} : Finset (Fin 5 → Bool)) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hne]
      have ha1 : exampleState52.ofLp ![true, true, false, false, false] = ((3 / 5 : ℝ) : ℂ) := by
        simp [exampleState52, hne]
      have ha2 : exampleState52.ofLp ![false, false, false, true, true] =
          Complex.I * ((4 / 5 : ℝ) : ℂ) := by
        simp [exampleState52, hne.symm]
      rw [ha1, ha2]
      norm_num
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [exampleState52, hx.1, hx.2]
  exact isHWState_iff.mpr ⟨by nlinarith [norm_nonneg exampleState52], hsupp⟩

/-- Joint-hypothesis non-vacuity witness for `exists_circuit_hwk_of_lt` on `(n, k) = (5, 2)`
(`ancillaCount 5 = 2`, `choose 5 2 = 10`, circuit size `≤ 110`). -/
theorem witness_n5_k2 :
    ∃ C : Circuit (totalQubits 5),
      Circuit.IsOver hwkGateSet C ∧
        C.run (fun _ => false) = embedState (workEmb 5) (fun _ => false) exampleState52 ∧
        C.length ≤ 110 := by
  have h110 : 11 * Nat.choose 5 2 = 110 := by decide
  rw [← h110]
  exact exists_circuit_hwk_of_lt 5 2 (by omega) exampleState52 isHWState_exampleState52

end Papers.arxiv_2508_17197
