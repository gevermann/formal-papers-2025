module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Skaras, Paul Ginsparg, "Process
   Tomography for Clifford Unitaries", arXiv:2505.08069, https://arxiv.org/abs/2505.08069, DOI:
   https://doi.org/10.1103/zjfb-3jzb. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08069.Synthesis
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Twin-Oracle Bell Circuit, Lemmas 1, 2, 4, and Theorem 1

Formalizes the `2n`-qubit Bell-basis twin-oracle circuit (Figure 1) and single-oracle Pauli
distinguishing circuit (Figure 2), proves the exact Born-rule output distribution for general
unitaries (Lemma 4, `lemma:CircuitOutputDist`), deterministic affine transformation on Cliffords
(Lemma 1, `lemma:AffineTransform`), single-query Pauli identification (Lemma 2,
`lemma:DistinguishP`), and exact `4n + 3`-query Clifford process tomography (Theorem 1) without
inverse oracle access.

Also formalizes the gate-count note on Theorem 1
(`twinCircuit_cumulative_gates_not_o_n_sq_div_log`): each individual circuit execution has
`O(n² / log n)` gates (`4n` for Figure 1 and `4n + O(n² / log n)` for Figure 2), whereas summing
all gates cumulatively across all `2n + 1` executions of Figure 1 gives `(2n + 1) · 4n = 8n² + 4n`,
which is not `O(n² / log n)`.

## Main definitions

* `Papers.arxiv_2505_08069.splitBits`: register splitting `(Fin (n + n) → Bool) ≃ ... × ...`.
* `Papers.arxiv_2505_08069.bellPrepCircuit`, `bellMeasCircuit`: `2n`-gate Bell state preparation
  and Bell-basis measurement circuits over `{H, S, CNOT}`.
* `Papers.arxiv_2505_08069.twinCircuit`: Figure 1 circuit (`2` queries to `U`, `4n` Clifford
  gates).
* `Papers.arxiv_2505_08069.pauliLearnCircuit`: Figure 2 single-query circuit (`1` query to `U`,
  `4n` Clifford gates).
* `Papers.arxiv_2505_08069.stageTwoCircuit`: Figure 2 circuit with `U` followed by compiled
  inverse Clifford `C_inv`.
* `Papers.arxiv_2505_08069.reconstructSymplectic`, `exactLearnClifford`: Theorem 1 classical
  reconstruction of `S` and exact Clifford learning algorithm.

## Main results

* `twinCircuit_measure_apply` (**Lemma 4**, `lemma:CircuitOutputDist`):
  `P(K = (k, l) | J = (i, j)) = (1 / (2^n)²) ‖Tr(U P^{i, j} Uᵀ P^{k, l})‖²`.
* `twinCircuit_clifford_deterministic` (**Lemma 1**, `lemma:AffineTransform`):
  `(twinCircuit C.1).measure (Fin.append i j) = PMF.pure (Fin.append k l)` with `K = S J + F_0`.
* `pauliLearnCircuit_deterministic` (**Lemma 2**, `lemma:DistinguishP`):
  1-query deterministic identification of `P = e^{i θ} P^{a, b} ∈ 𝒫_n`.
* `exact_clifford_tomography` (**Theorem 1**): deterministic recovery of `C ∈ 𝒞_n` up to global
  phase using `4n + 3` queries to `C` (zero queries to `C†`) and `O(n² / log n)` gates per circuit.
* `twinCircuit_cumulative_gates_not_o_n_sq_div_log`: cumulative gate count across all `2n + 1`
  Stage 1 circuits is `8n² + 4n ≠ O(n² / log n)`.
-/

public section

namespace Papers.arxiv_2505_08069

open Matrix Finset Cslib.BitString Cslib.Quantum
open scoped BigOperators Kronecker

/-! ### Register splitting and Bell preparation / measurement circuits -/

private theorem append_natAdd {n : ℕ} (a b : Fin n → Bool) (r : Fin n) :
    Fin.append a b (Fin.natAdd n r) = b r :=
  Fin.append_right a b r

@[simp]
private theorem append_addNat {n : ℕ} (a b : Fin n → Bool) (r : Fin n) :
    Fin.append a b (r.addNat n) = b r := by
  have h : r.addNat n = Fin.natAdd n r := Fin.ext (by simp [add_comm])
  rw [h, Fin.append_right]

private theorem castAdd_ne_addNat {n : ℕ} (k r : Fin n) : Fin.castAdd n k ≠ r.addNat n := by
  intro h
  have hval := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_addNat] at hval
  omega

/-- Equivalence splitting a `2n`-bit string `Fin (n + n) → Bool` into two `n`-bit halves
`(𝒜, ℬ)`. -/
def splitBits (n : ℕ) : (Fin (n + n) → Bool) ≃ (Fin n → Bool) × (Fin n → Bool) where
  toFun x := (fun r ↦ x (Fin.castAdd n r), fun r ↦ x (Fin.natAdd n r))
  invFun p := Fin.append p.1 p.2
  left_inv x := by
    ext idx
    refine Fin.addCases ?_ ?_ idx <;> intro r <;> simp
  right_inv p := by
    ext r <;> simp

theorem splitBits_append {n : ℕ} (a b : Fin n → Bool) :
    splitBits n (Fin.append a b) = (a, b) := by
  ext r <;> simp [splitBits]

theorem splitBits_symm_apply {n : ℕ} (a b : Fin n → Bool) :
    (splitBits n).symm (a, b) = Fin.append a b := by
  rfl

theorem append_eq_append_iff {n : ℕ} {a₁ b₁ a₂ b₂ : Fin n → Bool} :
    Fin.append a₁ b₁ = Fin.append a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    have := congrArg (splitBits n) h
    simpa [splitBits_append] using this
  · rintro ⟨rfl, rfl⟩; rfl

theorem append_zero_zero (n : ℕ) :
    Fin.append (0 : Fin n → Bool) (0 : Fin n → Bool) = 0 := by
  ext idx
  refine Fin.addCases ?_ ?_ idx <;> intro r <;> simp [append_addNat]

/-- Place an `n`-qubit gate `U` on the first register `𝒜` of a `2n`-qubit circuit. -/
noncomputable def placeFirst {n : ℕ} (U : Gate n) : PlacedGate (n + n) :=
  ⟨n, U, Fin.castAddEmb n⟩

/-- Place an `n`-qubit gate `V` on the second register `ℬ` of a `2n`-qubit circuit. -/
noncomputable def placeSecond {n : ℕ} (V : Gate n) : PlacedGate (n + n) :=
  ⟨n, V, Fin.natAddEmb n⟩

/-- Lift a placed gate on `n` qubits to act on the second register `ℬ` of `2n` qubits. -/
noncomputable def placeGateSecond (n : ℕ) (g : PlacedGate n) : PlacedGate (n + n) :=
  ⟨g.arity, g.gate, g.wires.trans (Fin.natAddEmb n)⟩

theorem placeGateSecond_mem_cliffordGateSet {n : ℕ} (g : PlacedGate n)
    (hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ cliffordGateSet) :
    (⟨(placeGateSecond n g).arity, (placeGateSecond n g).gate⟩ : Σ k, Gate k) ∈
      cliffordGateSet :=
  hg

private theorem castAdd_ne_natAdd {n : ℕ} (r s : Fin n) :
    Fin.castAdd n r ≠ Fin.natAdd n s := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

/-- Bell-basis preparation circuit `CNOT_{𝒜 → ℬ} (H^{⊗n} ⊗ I)` on `2n` qubits (`2n` gates in
`cliffordGateSet`). -/
noncomputable def bellPrepCircuit (n : ℕ) : Circuit (n + n) :=
  ((List.finRange n).map fun r ↦ placeH (Fin.castAdd n r)) ++
    ((List.finRange n).map fun r ↦
      placeCNOT (Fin.castAdd n r) (Fin.natAdd n r) (castAdd_ne_natAdd r r))

/-- Bell-basis measurement circuit `(H^{⊗n} ⊗ I) CNOT_{𝒜 → ℬ}` on `2n` qubits (`2n` gates in
`cliffordGateSet`), the exact adjoint/reverse of `bellPrepCircuit n`. -/
noncomputable def bellMeasCircuit (n : ℕ) : Circuit (n + n) :=
  (bellPrepCircuit n).reverse

theorem bellPrepCircuit_isOver (n : ℕ) : (bellPrepCircuit n).IsOver cliffordGateSet := by
  intro g hg
  simp only [bellPrepCircuit, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩
  · exact placeH_mem_cliffordGateSet _
  · exact placeCNOT_mem_cliffordGateSet _ _ _

theorem bellMeasCircuit_isOver (n : ℕ) : (bellMeasCircuit n).IsOver cliffordGateSet := by
  intro g hg
  exact bellPrepCircuit_isOver n g (List.mem_reverse.mp hg)

theorem bellPrepCircuit_length (n : ℕ) : (bellPrepCircuit n).length = 2 * n := by
  simp only [bellPrepCircuit, List.length_append, List.length_map, List.length_finRange]
  ring

theorem bellMeasCircuit_length (n : ℕ) : (bellMeasCircuit n).length = 2 * n := by
  rw [bellMeasCircuit, List.length_reverse, bellPrepCircuit_length]

/-- **Figure 1 (`fig:TwinCircuit`)**: the `2n`-qubit twin-oracle circuit applying `U ⊗ U`
sandwiched between Bell preparation and Bell measurement (`2` oracle queries to `U`, `4n`
elementary Clifford gates). -/
noncomputable def twinCircuit {n : ℕ} (U : Gate n) : Circuit (n + n) :=
  bellPrepCircuit n ++ [placeFirst U, placeSecond U] ++ bellMeasCircuit n

/-- **Figure 2 (`fig:DistinguishP`)**: the `2n`-qubit single-oracle circuit applying `I ⊗ U`
sandwiched between Bell preparation and Bell measurement (`1` oracle query to `U`, `4n`
elementary Clifford gates). -/
noncomputable def pauliLearnCircuit {n : ℕ} (U : Gate n) : Circuit (n + n) :=
  bellPrepCircuit n ++ [placeSecond U] ++ bellMeasCircuit n

/-- **Figure 2 with compiled inverse Clifford (Theorem 1 Stage 2)**: applies `I ⊗ (C_inv · U)`
using `1` oracle query to `U` followed by `C_inv` on register `ℬ`, with `4n + C_inv.length`
elementary Clifford gates. -/
noncomputable def stageTwoCircuit {n : ℕ} (U : Gate n) (C_inv : Circuit n) : Circuit (n + n) :=
  bellPrepCircuit n ++ [placeSecond U] ++ C_inv.map (placeGateSecond n) ++ bellMeasCircuit n

/-- Elementary (non-oracle) gate count of `twinCircuit U`: `4n`. -/
theorem twinCircuit_nonOracle_length (n : ℕ) :
    (bellPrepCircuit n).length + (bellMeasCircuit n).length = 4 * n := by
  rw [bellPrepCircuit_length, bellMeasCircuit_length]
  ring

/-- Elementary (non-oracle) gate count of `stageTwoCircuit U C_inv`: `4n + C_inv.length`. -/
theorem stageTwoCircuit_nonOracle_length {n : ℕ} (C_inv : Circuit n) :
    (bellPrepCircuit n).length + (C_inv.map (placeGateSecond n)).length +
        (bellMeasCircuit n).length =
      4 * n + C_inv.length := by
  rw [bellPrepCircuit_length, bellMeasCircuit_length, List.length_map]
  ring

/-! ### Exact matrix actions of Bell circuits and register placements -/

private theorem signVal_bool_add (a b : Bool) : signVal (a + b) = signVal a * signVal b := by
  cases a <;> cases b <;> simp [signVal, Bool.add_eq_xor]

private theorem prod_signVal_and {n : ℕ} (i x : Fin n → Bool) :
    (∏ r : Fin n, (if x r && i r then (-1 : ℂ) else 1)) = (signVal (i ⬝ᵥ x) : ℂ) := by
  have hgen : ∀ S : Finset (Fin n),
      (∏ r ∈ S, (if x r && i r then (-1 : ℂ) else 1)) =
        (signVal (∑ r ∈ S, i r * x r) : ℂ) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      have h0 : signVal (0 : Bool) = 1 := signVal_false
      rw [h0, Complex.ofReal_one]
    | @insert r S hr ih =>
      rw [Finset.prod_insert hr, Finset.sum_insert hr, ih, signVal_bool_add, Complex.ofReal_mul]
      congr 1
      cases i r <;> cases x r <;> simp [signVal, Bool.mul_eq_and]
  exact hgen Finset.univ

private theorem sqrt_two_pow (n : ℕ) : Real.sqrt ((2 : ℝ) ^ n) = Real.sqrt 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

private theorem inv_sqrt_two_pow (n : ℕ) :
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) = (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) := by
  rw [← Complex.ofReal_pow, inv_pow, ← sqrt_two_pow]

private theorem hFirstLayer_eval_ket {n : ℕ} (i j x y : Fin n → Bool) :
    ((Circuit.eval ((List.finRange n).map fun r ↦ placeH (Fin.castAdd n r))
        (ket (Fin.append i j))).ofLp (Fin.append x y)) =
      if y = j then (signVal (i ⬝ᵥ x) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) else 0 := by
  have hgen : ∀ (l : List (Fin n)), l.Nodup → ∀ (x y : Fin n → Bool),
      ((Circuit.eval (l.map fun r ↦ placeH (Fin.castAdd n r)) (ket (Fin.append i j))).ofLp
          (Fin.append x y)) =
        if y = j ∧ ∀ r : Fin n, r ∉ l → x r = i r then
          (∏ r ∈ l.toFinset, (if x r && i r then (-1 : ℂ) else 1)) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ l.length)
        else 0 := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _ x y
      simp only [List.map_nil, Circuit.eval_nil, ket_apply, List.not_mem_nil, not_false_eq_true,
        forall_const, List.toFinset_nil, Finset.prod_empty, List.length_nil, pow_zero, mul_one,
        append_eq_append_iff]
      exact if_congr ⟨fun ⟨hx, hy⟩ ↦ ⟨hy, fun r ↦ congrFun hx r⟩,
        fun ⟨hy, hx⟩ ↦ ⟨funext hx, hy⟩⟩ rfl rfl
    | append_singleton t r ih =>
      intro hnd x y
      have hrt : r ∉ t ∧ t.Nodup := by
        rw [List.nodup_append] at hnd
        exact ⟨fun h ↦ hnd.2.2 r h r List.mem_cons_self rfl, hnd.1⟩
      rw [List.map_append, List.map_singleton, Circuit.eval_append, Circuit.eval_cons,
        Circuit.eval_nil]
      set ψ : Qubits (n + n) :=
        Circuit.eval (t.map fun k ↦ placeH (Fin.castAdd n k)) (ket (Fin.append i j))
      change ((placeH (Fin.castAdd n r)).eval ψ).ofLp (Fin.append x y) = _
      rw [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
      let z₀ : Fin (n + n) → Bool := Fin.append (Function.update x r (i r)) y
      rw [Finset.sum_eq_single z₀]
      · rw [placeH_matrix_apply]
        have hagree : ∀ idx : Fin (n + n), idx ≠ Fin.castAdd n r →
            Fin.append x y idx = z₀ idx := by
          intro idx
          refine Fin.addCases ?_ ?_ idx
          · intro k hidx
            have hkr : k ≠ r := fun h ↦ hidx (h ▸ rfl)
            simp [z₀, Function.update_of_ne hkr]
          · intro k _
            simp [z₀]
        rw [ite_eq_left hagree]
        have hz₀_val : ψ.ofLp z₀ =
            if y = j ∧ ∀ k : Fin n, k ∉ t → Function.update x r (i r) k = i k then
              (∏ k ∈ t.toFinset,
                  (if Function.update x r (i r) k && i k then (-1 : ℂ) else 1)) *
                ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ t.length)
            else 0 := ih hrt.2 (Function.update x r (i r)) y
        rw [hz₀_val]
        have hcond_iff :
            (y = j ∧ ∀ k : Fin n, k ∉ t → Function.update x r (i r) k = i k) ↔
              (y = j ∧ ∀ k : Fin n, k ∉ t ++ [r] → x k = i k) := by
          simp only [List.mem_append, List.mem_singleton, not_or]
          constructor
          · rintro ⟨hy, hk⟩
            refine ⟨hy, fun k ⟨hkt, hkr⟩ ↦ ?_⟩
            simpa [Function.update_of_ne hkr] using hk k hkt
          · rintro ⟨hy, hk⟩
            refine ⟨hy, fun k hkt ↦ ?_⟩
            by_cases hkr : k = r
            · subst hkr; simp
            · rw [Function.update_of_ne hkr]; exact hk k ⟨hkt, hkr⟩
        rw [if_congr hcond_iff rfl rfl]
        by_cases hc : y = j ∧ ∀ k : Fin n, k ∉ t ++ [r] → x k = i k
        · rw [ite_eq_left hc, ite_eq_left hc]
          have hfinset : (t ++ [r]).toFinset = insert r t.toFinset := by
            ext k; simp
          have hprod : ∏ k ∈ t.toFinset,
              (if Function.update x r (i r) k && i k then (-1 : ℂ) else 1) =
              ∏ k ∈ t.toFinset, (if x k && i k then (-1 : ℂ) else 1) := by
            refine Finset.prod_congr rfl fun k hk ↦ ?_
            have hkr : k ≠ r := fun h ↦ hrt.1 (h ▸ List.mem_toFinset.mp hk)
            rw [Function.update_of_ne hkr]
          have hxr : Fin.append x y (Fin.castAdd n r) = x r := by simp
          have hzr : z₀ (Fin.castAdd n r) = i r := by simp [z₀]
          rw [hfinset, Finset.prod_insert (by simpa [List.mem_toFinset] using hrt.1), hprod,
            hxr, hzr, List.length_append, List.length_singleton, pow_succ]
          ring
        · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]
      · intro w _ hw
        by_cases hagree : ∀ idx : Fin (n + n), idx ≠ Fin.castAdd n r →
            Fin.append x y idx = w idx
        · have hw_eq : w = Fin.append (fun k ↦ w (Fin.castAdd n k))
              (fun k ↦ w (Fin.natAdd n k)) := ((splitBits n).left_inv w).symm
          have hwr_ne : w (Fin.castAdd n r) ≠ i r := by
            intro hwr
            apply hw
            ext idx
            by_cases hidx : idx = Fin.castAdd n r
            · subst hidx; simp [z₀, hwr]
            · rw [← hagree idx hidx]
              revert hidx
              refine Fin.addCases ?_ ?_ idx
              · intro k hidx
                have hkr : k ≠ r := fun h ↦ hidx (h ▸ rfl)
                simp [z₀, Function.update_of_ne hkr]
              · intro k _; simp [z₀]
          have hψ0 : ψ.ofLp w = 0 := by
            rw [hw_eq, ih hrt.2]
            have hnot : ¬( (fun k ↦ w (Fin.natAdd n k)) = j ∧
                ∀ k : Fin n, k ∉ t → w (Fin.castAdd n k) = i k) :=
              fun ⟨_, hk⟩ ↦ hwr_ne (hk r hrt.1)
            exact ite_eq_right hnot
          rw [hψ0, mul_zero]
        · rw [placeH_matrix_apply, ite_eq_right hagree, zero_mul]
      · simp
  have h := hgen (List.finRange n) (List.nodup_finRange n) x y
  simp only [List.mem_finRange, not_true_eq_false, IsEmpty.forall_iff, implies_true, and_true,
    List.toFinset_finRange, List.length_finRange, prod_signVal_and, inv_sqrt_two_pow] at h
  exact h

private theorem cnotBellLayer_eval {n : ℕ} (ψ : Qubits (n + n)) (x y : Fin n → Bool) :
    ((Circuit.eval ((List.finRange n).map fun r ↦
        placeCNOT (Fin.castAdd n r) (Fin.natAdd n r) (castAdd_ne_natAdd r r)) ψ).ofLp
          (Fin.append x y)) =
      ψ.ofLp (Fin.append x (y + x)) := by
  have hgen : ∀ (l : List (Fin n)), l.Nodup → ∀ (x y : Fin n → Bool),
      ((Circuit.eval (l.map fun r ↦
          placeCNOT (Fin.castAdd n r) (Fin.natAdd n r) (castAdd_ne_natAdd r r)) ψ).ofLp
            (Fin.append x y)) =
        ψ.ofLp (Fin.append x (fun k ↦ if k ∈ l then y k ^^ x k else y k)) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _ x y
      simp
    | append_singleton t r ih =>
      intro hnd x y
      have hrt : r ∉ t ∧ t.Nodup := by
        rw [List.nodup_append] at hnd
        exact ⟨fun h ↦ hnd.2.2 r h r List.mem_cons_self rfl, hnd.1⟩
      rw [List.map_append, List.map_singleton, Circuit.eval_append, Circuit.eval_cons,
        Circuit.eval_nil]
      let f : (Fin (n + n) → Bool) → Fin (n + n) → Bool := fun z ↦
        Function.update z (Fin.natAdd n r) (z (Fin.natAdd n r) ^^ z (Fin.castAdd n r))
      have hf_inv : Function.Involutive f := by
        intro z; ext idx
        by_cases hidx : idx = Fin.natAdd n r
        · subst hidx
          simp [f, Function.update_of_ne (castAdd_ne_addNat r r)]
        · have hidx' : idx ≠ r.addNat n := by simpa [Fin.natAdd_eq_addNat] using hidx
          simp [f, Function.update_of_ne hidx']
      have hf_ket : ∀ z : Fin (n + n) → Bool,
          (placeCNOT (Fin.castAdd n r) (Fin.natAdd n r) (castAdd_ne_natAdd r r)).eval (ket z) =
            ket (f z) := by
        intro z; ext w
        rw [PlacedGate.eval_ket_apply, placeCNOT_matrix_apply_update, ket_apply]
      rw [PlacedGate.eval_apply_of_involutive _ hf_inv hf_ket]
      have hf_app : f (Fin.append x y) = Fin.append x (Function.update y r (y r ^^ x r)) := by
        ext idx
        refine Fin.addCases ?_ ?_ idx
        · intro k
          simp [f, Function.update_of_ne (castAdd_ne_addNat k r)]
        · intro k
          by_cases hkr : k = r
          · subst hkr; simp [f]
          · have hne : k.addNat n ≠ r.addNat n := fun h ↦ by
              apply hkr; apply Fin.ext
              have hval := congrArg Fin.val h; simp at hval; omega
            simp [f, Function.update_of_ne hne, Function.update_of_ne hkr]
      rw [hf_app, ih hrt.2]
      apply congrArg ψ.ofLp
      apply congrArg (Fin.append x)
      ext k
      simp only [List.mem_append, List.mem_singleton]
      by_cases hkr : k = r
      · subst hkr; simp [hrt.1]
      · simp [hkr]
  have h := hgen (List.finRange n) (List.nodup_finRange n) x y
  simp only [List.mem_finRange, ↓reduceIte] at h
  exact h

/-- `bellPrepCircuit n` maps `|i, j⟩` to the Bell basis state `|Φ^{i, j}⟩`. -/
theorem bellPrepCircuit_matrix_apply {n : ℕ} (x y i j : Fin n → Bool) :
    ((bellPrepCircuit n).matrix : Matrix (Fin (n + n) → Bool) (Fin (n + n) → Bool) ℂ)
        (Fin.append x y) (Fin.append i j) =
      (bellState i j).ofLp (x, y) := by
  have hcol : ((bellPrepCircuit n).matrix : Matrix _ _ ℂ) (Fin.append x y) (Fin.append i j) =
      ((bellPrepCircuit n).eval (ket (Fin.append i j))).ofLp (Fin.append x y) := by
    simp [Circuit.eval, mulVec, dotProduct]
  rw [hcol, bellPrepCircuit, Circuit.eval_append, cnotBellLayer_eval, hFirstLayer_eval_ket,
    bellState_apply]
  have hiff : (y + x = j) ↔ (y = x + j) := by
    constructor <;> intro h
    · have := congrArg (· + x) h
      simpa [Cslib.BitString.add_cancel_right, add_comm] using this
    · rw [h, add_comm x j, Cslib.BitString.add_cancel_right]
  rw [if_congr hiff rfl rfl]
  split_ifs <;> ring

private theorem reverse_matrix_eq_conjTranspose {m : ℕ} (C : Circuit m)
    (hH : ∀ g ∈ C, (g.matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)ᴴ = g.matrix) :
    (Circuit.matrix C.reverse : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) =
      (Circuit.matrix C : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)ᴴ := by
  induction C with
  | nil => simp
  | cons g t ih =>
    rw [List.reverse_cons, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil,
      one_mul, Submonoid.coe_mul, Circuit.matrix_cons, Submonoid.coe_mul,
      Matrix.conjTranspose_mul, ih (fun x hx ↦ hH x (List.mem_cons_of_mem _ hx)),
      hH g List.mem_cons_self]

/-- `bellMeasCircuit n` is the Hermitian adjoint of `bellPrepCircuit n`. -/
theorem bellMeasCircuit_matrix_apply {n : ℕ} (k l x y : Fin n → Bool) :
    ((bellMeasCircuit n).matrix : Matrix (Fin (n + n) → Bool) (Fin (n + n) → Bool) ℂ)
        (Fin.append k l) (Fin.append x y) =
      star ((bellState k l).ofLp (x, y)) := by
  have hH : ∀ g ∈ bellPrepCircuit n,
      (g.matrix : Matrix (Fin (n + n) → Bool) (Fin (n + n) → Bool) ℂ)ᴴ = g.matrix := by
    intro g hg
    simp only [bellPrepCircuit, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩
    · exact placeH_isHermitian _
    · exact placeCNOT_isHermitian _ _ _
  rw [bellMeasCircuit, reverse_matrix_eq_conjTranspose _ hH, Matrix.conjTranspose_apply,
    bellPrepCircuit_matrix_apply]

private theorem placeFirst_matrix_apply {n : ℕ} (U : Gate n) (y₁ y₂ x₁ x₂ : Fin n → Bool) :
    ((placeFirst U).matrix : Matrix (Fin (n + n) → Bool) (Fin (n + n) → Bool) ℂ)
        (Fin.append y₁ y₂) (Fin.append x₁ x₂) =
      ((U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ
        (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) (y₁, y₂) (x₁, x₂) := by
  rw [placeFirst, PlacedGate.matrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hcond : (∀ j : Fin (n + n), (¬∃ i : Fin n, Fin.castAddEmb n i = j) →
      Fin.append y₁ y₂ j = Fin.append x₁ x₂ j) ↔ y₂ = x₂ := by
    constructor
    · intro h; ext r
      have hno : ¬∃ i : Fin n, Fin.castAddEmb n i = Fin.natAdd n r := by
        rintro ⟨i, hi⟩; exact castAdd_ne_natAdd i r hi
      simpa using h (Fin.natAdd n r) hno
    · intro h j
      refine Fin.addCases ?_ ?_ j
      · intro r hj; exact absurd ⟨r, rfl⟩ hj
      · intro r _; simpa using congrFun h r
  have hcomp1 : Fin.append y₁ y₂ ∘ ⇑(Fin.castAddEmb n) = y₁ := by ext r; simp
  have hcomp2 : Fin.append x₁ x₂ ∘ ⇑(Fin.castAddEmb n) = x₁ := by ext r; simp
  rw [if_congr hcond rfl rfl, hcomp1, hcomp2]
  split_ifs <;> simp

private theorem placeSecond_matrix_apply {n : ℕ} (V : Gate n) (y₁ y₂ x₁ x₂ : Fin n → Bool) :
    ((placeSecond V).matrix : Matrix (Fin (n + n) → Bool) (Fin (n + n) → Bool) ℂ)
        (Fin.append y₁ y₂) (Fin.append x₁ x₂) =
      ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ
        (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) (y₁, y₂) (x₁, x₂) := by
  rw [placeSecond, PlacedGate.matrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hcond : (∀ j : Fin (n + n), (¬∃ i : Fin n, Fin.natAddEmb n i = j) →
      Fin.append y₁ y₂ j = Fin.append x₁ x₂ j) ↔ y₁ = x₁ := by
    constructor
    · intro h; ext r
      have hno : ¬∃ i : Fin n, Fin.natAddEmb n i = Fin.castAdd n r := by
        rintro ⟨i, hi⟩; exact castAdd_ne_natAdd r i hi.symm
      simpa using h (Fin.castAdd n r) hno
    · intro h j
      refine Fin.addCases ?_ ?_ j
      · intro r _; simpa using congrFun h r
      · intro r hj
        exact absurd ⟨r, rfl⟩ hj
  have hcomp1 : Fin.append y₁ y₂ ∘ ⇑(Fin.natAddEmb n) = y₂ := by ext r; simp
  have hcomp2 : Fin.append x₁ x₂ ∘ ⇑(Fin.natAddEmb n) = x₂ := by ext r; simp
  rw [if_congr hcond rfl rfl, hcomp1, hcomp2]
  split_ifs <;> simp

private theorem placeGateSecond_matrix {n : ℕ} (g : PlacedGate n) :
    (placeGateSecond n g).matrix = (placeSecond g.matrix).matrix := by
  apply Subtype.ext
  ext y x
  rw [← (splitBits n).left_inv y, ← (splitBits n).left_inv x]
  set y₁ := (splitBits n y).1
  set y₂ := (splitBits n y).2
  set x₁ := (splitBits n x).1
  set x₂ := (splitBits n x).2
  change ((placeGateSecond n g).matrix : Matrix _ _ ℂ) (Fin.append y₁ y₂) (Fin.append x₁ x₂) =
    ((placeSecond g.matrix).matrix : Matrix _ _ ℂ) (Fin.append y₁ y₂) (Fin.append x₁ x₂)
  rw [placeGateSecond, PlacedGate.matrix_apply, placeSecond_matrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, PlacedGate.matrix_apply]
  have hcond : (∀ j : Fin (n + n), (¬∃ a : Fin g.arity, (g.wires.trans (Fin.natAddEmb n)) a = j) →
      Fin.append y₁ y₂ j = Fin.append x₁ x₂ j) ↔
      (y₁ = x₁ ∧ ∀ r : Fin n, (¬∃ a : Fin g.arity, g.wires a = r) → y₂ r = x₂ r) := by
    constructor
    · intro h
      constructor
      · ext r
        have hno : ¬∃ a : Fin g.arity, (g.wires.trans (Fin.natAddEmb n)) a = Fin.castAdd n r := by
          rintro ⟨a, ha⟩; exact castAdd_ne_natAdd r (g.wires a) ha.symm
        simpa using h (Fin.castAdd n r) hno
      · intro r hr
        have hno : ¬∃ a : Fin g.arity, (g.wires.trans (Fin.natAddEmb n)) a = Fin.natAdd n r := by
          rintro ⟨a, ha⟩
          apply hr; refine ⟨a, Fin.ext ?_⟩
          have hval := congrArg Fin.val ha; simp at hval; omega
        simpa using h (Fin.natAdd n r) hno
    · rintro ⟨h1, h2⟩ j
      refine Fin.addCases ?_ ?_ j
      · intro r _; simpa using congrFun h1 r
      · intro r hj
        have hr : ¬∃ a : Fin g.arity, g.wires a = r := by
          rintro ⟨a, ha⟩
          exact hj ⟨a, by simp [ha]⟩
        simpa using h2 r hr
  have hc1 : Fin.append y₁ y₂ ∘ ⇑(g.wires.trans (Fin.natAddEmb n)) = y₂ ∘ g.wires := by
    ext a; simp
  have hc2 : Fin.append x₁ x₂ ∘ ⇑(g.wires.trans (Fin.natAddEmb n)) = x₂ ∘ g.wires := by
    ext a; simp
  dsimp only
  rw [if_congr hcond rfl rfl, hc1, hc2]
  by_cases h1 : y₁ = x₁ <;> simp [h1]

theorem map_placeGateSecond_matrix {n : ℕ} (C : Circuit n) :
    Circuit.matrix (C.map (placeGateSecond n)) = (placeSecond C.matrix).matrix := by
  induction C with
  | nil =>
    rw [List.map_nil, Circuit.matrix_nil]
    apply Subtype.ext
    ext y x
    rw [← (splitBits n).left_inv y, ← (splitBits n).left_inv x]
    set y₁ := (splitBits n y).1
    set y₂ := (splitBits n y).2
    set x₁ := (splitBits n x).1
    set x₂ := (splitBits n x).2
    change ((1 : Gate (n + n)) : Matrix _ _ ℂ) (Fin.append y₁ y₂) (Fin.append x₁ x₂) =
      ((placeSecond (1 : Gate n)).matrix : Matrix _ _ ℂ) (Fin.append y₁ y₂) (Fin.append x₁ x₂)
    rw [placeSecond_matrix_apply, Submonoid.coe_one, Matrix.one_apply, Submonoid.coe_one,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.one_apply]
    simp only [append_eq_append_iff]
    split_ifs <;> simp_all
  | cons g t ih =>
    rw [List.map_cons, Circuit.matrix_cons, Circuit.matrix_cons, ih, placeGateSecond_matrix]
    exact (map_mul (place (Fin.natAddEmb n)) (Circuit.matrix t) g.matrix).symm

/-- `stageTwoCircuit U C_inv` implements the same unitary as `pauliLearnCircuit (C_inv.matrix * U)`.
-/
theorem stageTwoCircuit_matrix_eq {n : ℕ} (U : Gate n) (C_inv : Circuit n) :
    (stageTwoCircuit U C_inv).matrix = (pauliLearnCircuit (C_inv.matrix * U)).matrix := by
  simp only [stageTwoCircuit, pauliLearnCircuit, Circuit.matrix_append, Circuit.matrix_cons,
    Circuit.matrix_nil, one_mul, map_placeGateSecond_matrix]
  congr 1
  rw [← mul_assoc, placeSecond, placeSecond, placeSecond, PlacedGate.matrix, PlacedGate.matrix,
    PlacedGate.matrix, ← map_mul]

theorem stageTwoCircuit_measure_eq {n : ℕ} (U : Gate n) (C_inv : Circuit n)
    (x : Fin (n + n) → Bool) :
    (stageTwoCircuit U C_inv).measure x = (pauliLearnCircuit (C_inv.matrix * U)).measure x := by
  ext y
  simp only [Circuit.measure_apply, Circuit.run, Circuit.eval, stageTwoCircuit_matrix_eq]

/-! ### Lemma 4 (`lemma:CircuitOutputDist`, Section III.B, lines 516–535) -/

private theorem twin_amplitude {n : ℕ} (U V : Gate n) (i j k l : Fin n → Bool) :
    (((bellMeasCircuit n).matrix * (placeSecond V).matrix * (placeFirst U).matrix *
        (bellPrepCircuit n).matrix : Gate (n + n)) :
        Matrix (Fin (n + n) → Bool) (Fin (n + n) → Bool) ℂ)
        (Fin.append k l) (Fin.append i j) =
      Complex.I ^ dotNat k l * (-Complex.I) ^ dotNat i j *
        (((U : Matrix _ _ ℂ)ᵀ * pauliOp k l * (V : Matrix _ _ ℂ) * pauliOp i j).trace /
          (2 ^ n : ℂ)) := by
  set M_U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := U.1
  set M_V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := V.1
  have hmid : ∀ x₁ x₂ z₁ z₂ : Fin n → Bool,
      (((placeSecond V).matrix : Matrix (Fin (n + n) → Bool) (Fin (n + n) → Bool) ℂ) *
        ((placeFirst U).matrix : Matrix (Fin (n + n) → Bool) (Fin (n + n) → Bool) ℂ))
          (Fin.append x₁ x₂) (Fin.append z₁ z₂) =
        (M_U ⊗ₖ M_V) (x₁, x₂) (z₁, z₂) := by
    intro x₁ x₂ z₁ z₂
    rw [Matrix.mul_apply, ← Fintype.sum_equiv (splitBits n).symm _ _ (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    have hsum : ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        ((placeSecond V).matrix : Matrix (Fin (n + n) → Bool) (Fin (n + n) → Bool) ℂ)
            (Fin.append x₁ x₂) (Fin.append a b) *
          ((placeFirst U).matrix : Matrix (Fin (n + n) → Bool) (Fin (n + n) → Bool) ℂ)
            (Fin.append a b) (Fin.append z₁ z₂) =
        M_U x₁ z₁ * M_V x₂ z₂ := by
      rw [Finset.sum_eq_single x₁]
      · rw [Finset.sum_eq_single z₂]
        · rw [placeSecond_matrix_apply, placeFirst_matrix_apply]
          simp [M_U, M_V, mul_comm]
        · intro b _ hb
          rw [placeFirst_matrix_apply]
          simp [hb]
        · simp
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [placeSecond_matrix_apply]
        simp [Ne.symm ha]
      · simp
    simpa [splitBits_symm_apply, Matrix.kroneckerMap_apply] using hsum
  have hinner : (((bellMeasCircuit n).matrix * (placeSecond V).matrix * (placeFirst U).matrix *
      (bellPrepCircuit n).matrix : Gate (n + n)) :
        Matrix (Fin (n + n) → Bool) (Fin (n + n) → Bool) ℂ)
      (Fin.append k l) (Fin.append i j) =
      star (bellState k l).ofLp ⬝ᵥ ((M_U ⊗ₖ M_V) *ᵥ (bellState i j).ofLp) := by
    set B_m : Matrix (Fin (n + n) → Bool) (Fin (n + n) → Bool) ℂ := ((bellMeasCircuit n).matrix).1
    set B_p : Matrix (Fin (n + n) → Bool) (Fin (n + n) → Bool) ℂ := ((bellPrepCircuit n).matrix).1
    set P_V : Matrix (Fin (n + n) → Bool) (Fin (n + n) → Bool) ℂ := ((placeSecond V).matrix).1
    set P_U : Matrix (Fin (n + n) → Bool) (Fin (n + n) → Bool) ℂ := ((placeFirst U).matrix).1
    have hassoc : (((bellMeasCircuit n).matrix * (placeSecond V).matrix * (placeFirst U).matrix *
        (bellPrepCircuit n).matrix : Gate (n + n)) :
          Matrix (Fin (n + n) → Bool) (Fin (n + n) → Bool) ℂ) =
        B_m * ((P_V * P_U) * B_p) := by
      simp only [Submonoid.coe_mul, Matrix.mul_assoc, B_m, B_p, P_V, P_U]
    rw [hassoc, Matrix.mul_apply, ← Fintype.sum_equiv (splitBits n).symm _ _ (fun _ ↦ rfl)]
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec]
    refine Finset.sum_congr rfl fun ⟨p₁, p₂⟩ _ ↦ ?_
    rw [splitBits_symm_apply]
    rw [show B_m (Fin.append k l) (Fin.append p₁ p₂) = star ((bellState k l).ofLp (p₁, p₂)) from
      bellMeasCircuit_matrix_apply k l p₁ p₂]
    rw [Matrix.mul_apply, ← Fintype.sum_equiv (splitBits n).symm _ _ (fun _ ↦ rfl)]
    congr 1
    refine Finset.sum_congr rfl fun ⟨q₁, q₂⟩ _ ↦ ?_
    rw [splitBits_symm_apply]
    simp only [P_V, P_U, B_p, hmid p₁ p₂ q₁ q₂, bellPrepCircuit_matrix_apply]
  rw [hinner, bellState_eq_pauliB k l, bellState_eq_pauliB i j]
  have hstar_phase : star ((-Complex.I) ^ dotNat k l) = Complex.I ^ dotNat k l := by
    rw [star_pow, Complex.star_def, map_neg, Complex.conj_I, neg_neg]
  rw [star_smul, hstar_phase, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  rw [← mul_assoc]
  congr 1
  set Φ := (maxEntangled (Fin n → Bool)).ofLp
  have hpull : star (((1 : Matrix _ _ ℂ) ⊗ₖ pauliOp k l) *ᵥ Φ) ⬝ᵥ
        ((M_U ⊗ₖ M_V) *ᵥ (((1 : Matrix _ _ ℂ) ⊗ₖ pauliOp i j) *ᵥ Φ)) =
      star Φ ⬝ᵥ ((M_U ⊗ₖ (pauliOp k l * M_V * pauliOp i j)) *ᵥ Φ) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    have hH : ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ pauliOp k l)ᴴ =
        (1 : Matrix _ _ ℂ) ⊗ₖ pauliOp k l := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, pauliOp_conjTranspose]
    rw [hH, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
  rw [hpull, star_maxEntangled_dotProduct_kronecker_mulVec_eq_trace]
  have hcard : (Fintype.card (Fin n → Bool) : ℂ) = (2 ^ n : ℂ) := by simp
  simp only [hcard, Matrix.mul_assoc]

/-- **Lemma 4 (`lemma:CircuitOutputDist`, Section III.B, lines 516–535)**:
Running the twin-oracle circuit (Figure 1) for any `n`-qubit unitary `U` on computational basis
input `|i, j⟩` yields measurement outcome `(k, l)` with probability
`P(K = (k, l) | J = (i, j)) = (1 / (2^n)²) ‖Tr(U P^{i, j} Uᵀ P^{k, l})‖²`. -/
theorem twinCircuit_measure_apply {n : ℕ} (U : Gate n) (i j k l : Fin n → Bool) :
    ((twinCircuit U).measure (Fin.append i j) (Fin.append k l)).toReal =
      (1 / ((2 ^ n : ℝ) ^ 2)) *
        ‖((U : Matrix _ _ ℂ) * pauliOp i j * (U : Matrix _ _ ℂ)ᵀ * pauliOp k l).trace‖ ^ 2 := by
  rw [Circuit.measure_apply, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hrun : ((twinCircuit U).run (Fin.append i j)).ofLp (Fin.append k l) =
      (((bellMeasCircuit n).matrix * (placeSecond U).matrix * (placeFirst U).matrix *
          (bellPrepCircuit n).matrix : Gate (n + n)) : Matrix _ _ ℂ)
        (Fin.append k l) (Fin.append i j) := by
    simp [Circuit.run, Circuit.eval, twinCircuit, mulVec, dotProduct, mul_assoc]
  rw [hrun, twin_amplitude U U i j k l]
  have hnorm_phase : ‖Complex.I ^ dotNat k l * (-Complex.I) ^ dotNat i j‖ = 1 := by
    rw [norm_mul, norm_pow, norm_pow, norm_neg, Complex.norm_I, one_pow, one_pow, mul_one]
  rw [norm_mul, hnorm_phase, one_mul, norm_div, div_pow, Complex.norm_pow, Complex.norm_ofNat]
  have htr : ((U : Matrix _ _ ℂ)ᵀ * pauliOp k l * (U : Matrix _ _ ℂ) * pauliOp i j).trace =
      ((U : Matrix _ _ ℂ) * pauliOp i j * (U : Matrix _ _ ℂ)ᵀ * pauliOp k l).trace := by
    calc ((U : Matrix _ _ ℂ)ᵀ * pauliOp k l * (U : Matrix _ _ ℂ) * pauliOp i j).trace
        = (((U : Matrix _ _ ℂ)ᵀ * pauliOp k l) * ((U : Matrix _ _ ℂ) * pauliOp i j)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (((U : Matrix _ _ ℂ) * pauliOp i j) * ((U : Matrix _ _ ℂ)ᵀ * pauliOp k l)).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((U : Matrix _ _ ℂ) * pauliOp i j * (U : Matrix _ _ ℂ)ᵀ * pauliOp k l).trace := by
            simp only [Matrix.mul_assoc]
  rw [htr]
  ring

/-- Exact Born-rule output probability of the single-oracle circuit `pauliLearnCircuit U`
(Figure 2) started in `|0, 0⟩`:
`P(a, b) = (1 / (2^n)²) ‖Tr(Uᴴ P^{a, b})‖²`. -/
theorem pauliLearnCircuit_measure_apply {n : ℕ} (U : Gate n) (a b : Fin n → Bool) :
    ((pauliLearnCircuit U).measure 0 (Fin.append a b)).toReal =
      (1 / ((2 ^ n : ℝ) ^ 2)) *
        ‖((U : Matrix _ _ ℂ)ᴴ * pauliOp a b).trace‖ ^ 2 := by
  rw [Circuit.measure_apply, ENNReal.toReal_ofReal (sq_nonneg _), ← append_zero_zero n]
  have hrun : ((pauliLearnCircuit U).run (Fin.append 0 0)).ofLp (Fin.append a b) =
      (((bellMeasCircuit n).matrix * (placeSecond U).matrix * (placeFirst 1).matrix *
          (bellPrepCircuit n).matrix : Gate (n + n)) :
            Matrix (Fin (n + n) → Bool) (Fin (n + n) → Bool) ℂ)
        (Fin.append a b) (Fin.append 0 0) := by
    have h1 : (placeFirst (1 : Gate n)).matrix = 1 := by
      rw [placeFirst, PlacedGate.matrix, map_one]
    simp [Circuit.run, Circuit.eval, pauliLearnCircuit, h1, mulVec, dotProduct, mul_assoc]
  rw [hrun, twin_amplitude 1 U 0 0 a b]
  have hnorm_phase : ‖Complex.I ^ dotNat a b * (-Complex.I) ^ dotNat (0 : Fin n → Bool) 0‖ = 1 := by
    rw [norm_mul, norm_pow, norm_pow, norm_neg, Complex.norm_I, one_pow, one_pow, mul_one]
  rw [norm_mul, hnorm_phase, one_mul, norm_div, div_pow, Complex.norm_pow, Complex.norm_ofNat]
  have htr : ‖(((1 : Gate n) : Matrix _ _ ℂ)ᵀ * pauliOp a b * (U : Matrix _ _ ℂ) *
      pauliOp 0 0).trace‖ = ‖((U : Matrix _ _ ℂ)ᴴ * pauliOp a b).trace‖ := by
    have hp0 : pauliOp (0 : Fin n → Bool) 0 = 1 := by simp
    rw [OneMemClass.coe_one, Matrix.transpose_one, Matrix.one_mul, hp0, Matrix.mul_one]
    have hconj : ((U : Matrix _ _ ℂ)ᴴ * pauliOp a b).trace =
        star (pauliOp a b * (U : Matrix _ _ ℂ)).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, pauliOp_conjTranspose]
    rw [hconj, norm_star]
  rw [htr]
  ring

private theorem pmf_eq_pure_of_apply_eq_one {α : Type*} (p : PMF α) (a : α) (ha : p a = 1) :
    p = PMF.pure a := by
  have hsupp : p.support = {a} := (PMF.apply_eq_one_iff p a).mp ha
  ext y
  by_cases hy : y = a
  · subst hy; simp [ha]
  · simp only [PMF.pure_apply, hy, ↓reduceIte]
    rw [PMF.apply_eq_zero_iff, hsupp]
    simp [hy]

/-! ### Lemma 1 (`lemma:AffineTransform`, Section III.A, lines 255–345) -/

/-- The deterministic output bit string of `twinCircuit C.1` on input `(i, j)`:
`K = S J + F_0` where `S = cliffordSymplectic n C` and `F_0 = cliffordAffineOffset S`. -/
def twinCliffordOutput {n : ℕ} (S : Matrix.symplecticGroup (Fin n) (ZMod 2))
    (i j : Fin n → Bool) : Fin (n + n) → Bool :=
  let kl := (pairEquivSumZMod2 n).symm (S.1 *ᵥ pairEquivSumZMod2 n (i, j) + cliffordAffineOffset S)
  Fin.append kl.1 kl.2

theorem twinCliffordOutput_eq {n : ℕ} (S : Matrix.symplecticGroup (Fin n) (ZMod 2))
    (i j : Fin n → Bool) :
    twinCliffordOutput S i j =
      let kl := (pairEquivSumZMod2 n).symm
        (S.1 *ᵥ pairEquivSumZMod2 n (i, j) + cliffordAffineOffset S)
      Fin.append kl.1 kl.2 := by
  rfl

/-- **Lemma 1 (`lemma:AffineTransform`, Section III.A, lines 255–345)**:
When `C ∈ 𝒞_n` is an `n`-qubit Clifford unitary with symplectic matrix `S = cliffordSymplectic n C`,
the twin-oracle circuit (Figure 1) on input `|i, j⟩` deterministically outputs
`K = S J + F_0` (equivalently `M K = J + F` with `M = S⁻¹` and `F = cliffordStarOffset S`). -/
theorem twinCircuit_clifford_deterministic {n : ℕ} (C : cliffordGroup n) (i j : Fin n → Bool) :
    (twinCircuit C.1).measure (Fin.append i j) =
      PMF.pure (twinCliffordOutput (cliffordSymplectic n C) i j) := by
  set S := cliffordSymplectic n C
  set kl := (pairEquivSumZMod2 n).symm (S.1 *ᵥ pairEquivSumZMod2 n (i, j) + cliffordAffineOffset S)
  have hprob1 : (twinCircuit C.1).measure (Fin.append i j) (Fin.append kl.1 kl.2) = 1 := by
    have hreal :
        ((twinCircuit C.1).measure (Fin.append i j) (Fin.append kl.1 kl.2)).toReal = 1 := by
      rw [twinCircuit_measure_apply]
      obtain ⟨c, hcnorm, hc⟩ :=
        (upToGlobalPhase_iff_exists_norm_one _ _).mp (clifford_conj_transpose_pauliOp C i j)
      have hmul : (C.1 : Matrix _ _ ℂ) * pauliOp i j * (C.1 : Matrix _ _ ℂ)ᵀ =
          c • pauliOp kl.1 kl.2 := by
        simpa [Submonoid.coe_mul, coe_pauliOpUnitary, coe_unitaryTranspose, S, kl] using hc
      rw [hmul, Matrix.smul_mul, Matrix.trace_smul, pauliOp_mul_self, Matrix.trace_one,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul, norm_mul, hcnorm,
        one_mul, Nat.cast_pow, Nat.cast_ofNat, Complex.norm_pow, Complex.norm_ofNat]
      field_simp
    exact (ENNReal.toReal_eq_one_iff _).mp hreal
  exact pmf_eq_pure_of_apply_eq_one _ _ hprob1

/-- Equivalent inverse-symplectic tableau form of Lemma 1 (Section III.A, eq. `eqn:AffineTransform`,
lines 317–344): `S⁻¹ K = J + F` where `F = cliffordStarOffset S`. -/
theorem twinCliffordOutput_inv_symplectic {n : ℕ}
    (S : Matrix.symplecticGroup (Fin n) (ZMod 2)) (i j : Fin n → Bool) :
    S⁻¹.1 *ᵥ pairEquivSumZMod2 n (splitBits n (twinCliffordOutput S i j)) =
      pairEquivSumZMod2 n (i, j) + pairEquivSumZMod2 n (cliffordStarOffset S) := by
  simp only [twinCliffordOutput, splitBits_append, Prod.mk.eta, Equiv.apply_symm_apply,
    cliffordAffineOffset_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  have hinv : S⁻¹.1 * S.1 = 1 := by
    rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
  rw [hinv, Matrix.one_mulVec, Matrix.one_mulVec]

/-! ### Lemma 2 (`lemma:DistinguishP`, Section III.A, lines 367–389) -/

/-- **Lemma 2 (`lemma:DistinguishP`, Section III.A, lines 367–389)**:
Given 1 oracle query to `P = e^{i θ} P^{a, b}` (in particular any `P ∈ 𝒫_n`), the Figure 2
single-query circuit `pauliLearnCircuit P` started in `|0, 0⟩` deterministically outputs `(a, b)`.
-/
theorem pauliLearnCircuit_deterministic {n : ℕ} (P : Gate n) (a b : Fin n → Bool)
    (hP : UpToGlobalPhase P (pauliOpUnitary a b)) :
    (pauliLearnCircuit P).measure 0 = PMF.pure (Fin.append a b) := by
  obtain ⟨c, hcnorm, hc⟩ := (upToGlobalPhase_iff_exists_norm_one _ _).mp hP
  have hprob1 : (pauliLearnCircuit P).measure 0 (Fin.append a b) = 1 := by
    have hreal : ((pauliLearnCircuit P).measure 0 (Fin.append a b)).toReal = 1 := by
      rw [pauliLearnCircuit_measure_apply, hc, coe_pauliOpUnitary, Matrix.conjTranspose_smul,
        pauliOp_conjTranspose, Matrix.smul_mul, Matrix.trace_smul, pauliOp_mul_self,
        Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul,
        norm_mul, norm_star, hcnorm, one_mul, Nat.cast_pow, Nat.cast_ofNat, Complex.norm_pow,
        Complex.norm_ofNat]
      field_simp
    exact (ENNReal.toReal_eq_one_iff _).mp hreal
  exact pmf_eq_pure_of_apply_eq_one _ _ hprob1

/-! ### Theorem 1 (Section III.A, lines 407–456): Exact Clifford Process Tomography -/

/-- Standard basis input bit string `e_r` on `2n` qubits corresponding to `r : Fin n ⊕ Fin n`. -/
def twinBasisInput {n : ℕ} (r : Fin n ⊕ Fin n) : Fin (n + n) → Bool :=
  match r with
  | Sum.inl q => Fin.append (Pi.single q true) 0
  | Sum.inr q => Fin.append 0 (Pi.single q true)

theorem pairEquivSumZMod2_twinBasisInput {n : ℕ} (r : Fin n ⊕ Fin n) :
    pairEquivSumZMod2 n (splitBits n (twinBasisInput r)) = Pi.single r 1 := by
  ext x
  cases r with
  | inl q =>
    cases x with
    | inl i =>
      simp only [twinBasisInput, splitBits_append, pairEquivSumZMod2_inl]
      by_cases hiq : i = q <;> simp [hiq]
    | inr i =>
      simp [twinBasisInput, splitBits_append, pairEquivSumZMod2_inr]
  | inr q =>
    cases x with
    | inl i =>
      simp [twinBasisInput, splitBits_append, pairEquivSumZMod2_inl]
    | inr i =>
      simp only [twinBasisInput, splitBits_append, pairEquivSumZMod2_inr]
      by_cases hiq : i = q <;> simp [hiq]

/-- Classical Stage 1 reconstruction of `S ∈ Sp(2n, 𝔽₂)` from the `2n + 1` twin-circuit outputs
`K₀` (on input `0`) and `K r` (on standard basis input `e_r`):
column `r` of `S` equals `K r + K₀ (mod 2)`. -/
def reconstructSymplectic {n : ℕ} (K₀ : Fin (n + n) → Bool)
    (K : Fin n ⊕ Fin n → Fin (n + n) → Bool) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2) :=
  Matrix.of fun x r ↦
    pairEquivSumZMod2 n (splitBits n (K r)) x + pairEquivSumZMod2 n (splitBits n K₀) x

theorem reconstructSymplectic_eq {n : ℕ} (S : Matrix.symplecticGroup (Fin n) (ZMod 2)) :
    reconstructSymplectic
      (twinCliffordOutput S 0 0)
      (fun r ↦ twinCliffordOutput S (splitBits n (twinBasisInput r)).1
        (splitBits n (twinBasisInput r)).2) = S.1 := by
  ext x r
  simp only [reconstructSymplectic, Matrix.of_apply, twinCliffordOutput, splitBits_append,
    Prod.mk.eta, Equiv.apply_symm_apply, Pi.add_apply, pairEquivSumZMod2_twinBasisInput]
  have hzero : pairEquivSumZMod2 n (0, 0) = 0 := by
    ext y; cases y <;> simp [pairEquivSumZMod2_inl, pairEquivSumZMod2_inr]
  rw [hzero, Matrix.mulVec_zero, Pi.zero_apply, zero_add, add_assoc, zmod2_add_self, add_zero,
    Matrix.mulVec_single]
  simp

/-- Total query count of Theorem 1's exact Clifford tomography protocol:
`2 * (2n + 1)` queries in Stage 1 plus `1` query in Stage 2 equals `4n + 3`. -/
def exactTomographyQueries (n : ℕ) : ℕ :=
  2 * (2 * n + 1) + 1

theorem exactTomographyQueries_eq (n : ℕ) : exactTomographyQueries n = 4 * n + 3 := by
  unfold exactTomographyQueries
  ring

/-- **Theorem 1 (Section III.A, lines 407–456)**:
Any unknown `n`-qubit Clifford unitary `C ∈ 𝒞_n` is learned deterministically up to global phase
with zero inverse oracle calls using `4n + 3` queries to `C`:
1. **Stage 1 (`2n + 1` runs of `twinCircuit C.1`, `4n + 2` queries, `4n` gates per circuit)**:
   deterministically outputs `K₀` and `K r`, from which `reconstructSymplectic K₀ K = S(C)`.
2. **Compilation**: `C_inv := synthClifford (S(C))⁻¹` is an `{H, S, CNOT}` circuit with
   `O(n² / log n)` gates (`synthClifford_length_bound`).
3. **Stage 2 (`1` run of `stageTwoCircuit C.1 C_inv`, `1` query, `4n + C_inv.length` gates)**:
   deterministically outputs `(h', f')` such that the learned Clifford unitary
   `C_hat := C_inv.matrix⁻¹ * pauliOpUnitary h' f'` satisfies `UpToGlobalPhase C_hat C.1`. -/
theorem exact_clifford_tomography {n : ℕ} (C : cliffordGroup n) :
    let S := cliffordSymplectic n C
    let K₀ := twinCliffordOutput S 0 0
    let K : Fin n ⊕ Fin n → Fin (n + n) → Bool := fun r ↦
      twinCliffordOutput S (splitBits n (twinBasisInput r)).1
        (splitBits n (twinBasisInput r)).2
    let C_inv := synthClifford S⁻¹
    -- Stage 1: deterministic twin-circuit outputs reconstruct S(C)
    (twinCircuit C.1).measure 0 = PMF.pure K₀ ∧
    (∀ r : Fin n ⊕ Fin n, (twinCircuit C.1).measure (twinBasisInput r) = PMF.pure (K r)) ∧
    reconstructSymplectic K₀ K = S.1 ∧
    -- Compilation: inverse Clifford uses only {H, S, CNOT}
    C_inv.IsOver cliffordGateSet ∧
    -- Stage 2: deterministic single-query Pauli identification recovers C up to global phase
    (∃ (h' f' : Fin n → Bool),
      (stageTwoCircuit C.1 C_inv).measure 0 = PMF.pure (Fin.append h' f') ∧
      UpToGlobalPhase (C_inv.matrix⁻¹ * pauliOpUnitary h' f') C.1) := by
  intro S K₀ K C_inv
  have hS0 : (twinCircuit C.1).measure 0 = PMF.pure K₀ := by
    rw [← append_zero_zero n]
    exact twinCircuit_clifford_deterministic C 0 0
  have hSr : ∀ r : Fin n ⊕ Fin n,
      (twinCircuit C.1).measure (twinBasisInput r) = PMF.pure (K r) := by
    intro r
    have hsplit : Fin.append (splitBits n (twinBasisInput r)).1
        (splitBits n (twinBasisInput r)).2 = twinBasisInput r :=
      (splitBits n).left_inv (twinBasisInput r)
    conv_lhs => rw [← hsplit]
    exact twinCircuit_clifford_deterministic C _ _
  have hrec : reconstructSymplectic K₀ K = S.1 := reconstructSymplectic_eq S
  have hCinv_over : C_inv.IsOver cliffordGateSet := synthClifford_isOver S⁻¹
  -- Stage 2: C_inv.matrix * C.1 has trivial symplectic matrix, hence is a Pauli up to global phase
  let C_inv_grp : cliffordGroup n := ⟨C_inv.matrix, synthClifford_matrix_mem_cliffordGroup S⁻¹⟩
  have hsymp_prod : cliffordSymplectic n (C_inv_grp * C) = 1 := by
    rw [map_mul, cliffordSymplectic_synthClifford S⁻¹, inv_mul_cancel]
  obtain ⟨h', f', hphase⟩ := (cliffordSymplectic_eq_one_iff (C_inv_grp * C)).mp hsymp_prod
  have hstage2 : (stageTwoCircuit C.1 C_inv).measure 0 = PMF.pure (Fin.append h' f') := by
    rw [stageTwoCircuit_measure_eq]
    exact pauliLearnCircuit_deterministic (C_inv.matrix * C.1) h' f' hphase
  have hrecover : UpToGlobalPhase (C_inv.matrix⁻¹ * pauliOpUnitary h' f') C.1 := by
    obtain ⟨θ, hθ⟩ := (upToGlobalPhase_iff _ _).mp (upToGlobalPhase_symm hphase)
    refine (upToGlobalPhase_iff _ _).mpr ⟨θ, ?_⟩
    have hmul := congrArg
      (((C_inv.matrix⁻¹ : Gate n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * ·) hθ
    have hinv : ((C_inv.matrix⁻¹ : Gate n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (C_inv.matrix : Matrix _ _ ℂ) = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
    dsimp only [C_inv_grp] at hmul
    rw [Subgroup.coe_mul, Submonoid.coe_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
      hinv, Matrix.one_mul] at hmul
    simpa only [Submonoid.coe_mul] using hmul
  exact ⟨hS0, hSr, hrec, hCinv_over, h', f', hstage2, hrecover⟩

/-- Per-circuit gate complexity bound for Theorem 1 (combined with `synthClifford_length_bound`):
every Stage 1 circuit uses `4n` gates and the Stage 2 circuit uses
`4n + (synthClifford S⁻¹).length ≤ K · n² / log n` gates for a universal constant `K > 0`. -/
theorem exact_clifford_tomography_per_circuit_gates :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ S : Matrix.symplecticGroup (Fin n) (ZMod 2),
        ((4 * n : ℕ) : ℝ) ≤ K * ((n : ℝ) ^ 2 / Real.log n) ∧
        (((4 * n + (synthClifford S⁻¹).length : ℕ) : ℝ) ≤ K * ((n : ℝ) ^ 2 / Real.log n)) := by
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := synthClifford_length_bound
  refine ⟨K₀ + 4, by linarith, fun n hn S ↦ ?_⟩
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by positivity)
    linarith
  have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlog_pos, sq]
    exact mul_le_mul_of_nonneg_left hlog_le_n (by positivity)
  have hsyn := hK₀ n hn S⁻¹
  constructor
  · push_cast
    nlinarith
  · push_cast
    linarith

/-- **Formalization note witness (Theorem 1, line 408 vs. line 447)**:
Summing all elementary gates cumulatively across all `2n + 1` executions of the Figure 1 circuit
gives `(2n + 1) · 4n = 8n² + 4n = Θ(n²)`, which is NOT `O(n² / log n)`. Thus the `O(n² / log n)`
gate complexity stated in Theorem 1 (proved at line 447 via Aaronson–Gottesman compilation of
`C̃†`) holds per circuit execution, not cumulatively across all `2n + 1` Stage 1 shots. -/
theorem twinCircuit_cumulative_gates_not_o_n_sq_div_log :
    ¬ ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n →
      (((2 * n + 1) * (4 * n) : ℕ) : ℝ) ≤ K * ((n : ℝ) ^ 2 / Real.log n) := by
  rintro ⟨K, hK⟩
  let n : ℕ := max 2 (Nat.ceil (Real.exp (max 0 K + 1)) + 1)
  have hn2 : 2 ≤ n := le_max_left _ _
  have hbound := hK n hn2
  have hn_gt_exp : Real.exp (max 0 K + 1) < (n : ℝ) := by
    have h1 : Real.exp (max 0 K + 1) ≤ (Nat.ceil (Real.exp (max 0 K + 1)) : ℝ) :=
      Nat.le_ceil _
    have h2 : Nat.ceil (Real.exp (max 0 K + 1)) + 1 ≤ n := le_max_right _ _
    have h2R : (Nat.ceil (Real.exp (max 0 K + 1)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h2
    linarith
  have hlog_gt : max 0 K + 1 < Real.log (n : ℝ) := by
    calc max 0 K + 1 = Real.log (Real.exp (max 0 K + 1)) := (Real.log_exp _).symm
      _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos _) hn_gt_exp
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    have : 0 ≤ max 0 K := le_max_left _ _
    linarith
  have hK_div_lt : K / Real.log (n : ℝ) < 1 := by
    rw [div_lt_one hlog_pos]
    have : K ≤ max 0 K := le_max_right _ _
    linarith
  have hnsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hRHS_lt : K * ((n : ℝ) ^ 2 / Real.log n) < (n : ℝ) ^ 2 := by
    calc K * ((n : ℝ) ^ 2 / Real.log n)
        = (K / Real.log (n : ℝ)) * (n : ℝ) ^ 2 := by ring
      _ < 1 * (n : ℝ) ^ 2 := mul_lt_mul_of_pos_right hK_div_lt hnsq_pos
      _ = (n : ℝ) ^ 2 := one_mul _
  have hLHS_ge : (n : ℝ) ^ 2 ≤ (((2 * n + 1) * (4 * n) : ℕ) : ℝ) := by
    push_cast
    have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    nlinarith
  linarith

end Papers.arxiv_2505_08069
