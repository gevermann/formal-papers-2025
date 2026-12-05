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

public import Papers.arxiv_2505_08069.CliffordGates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hadamard Layers and Four-Russians CNOT Synthesis

Builds the Hadamard layer circuits `hLayer`/`hAll` and implements Patel–Markov–Hayes Four-Russians
CNOT synthesis over `GL(n, 𝔽₂)` in `O(n² / log n)` gates from `cliffordGateSet = {H, S, CNOT}`.

## Main definitions

* `Papers.arxiv_2505_08069.sympOfCircuit`: symplectic matrix of a circuit over `cliffordGateSet`.
* `Papers.arxiv_2505_08069.sympHLayer`, `hLayer`, `hAll`: Hadamard layer matrices and circuits.
* `Papers.arxiv_2505_08069.RowOp`, `cnotMat`, `cnotCircuit`: CNOT row-operation circuits.

## Main results

* `mat_add_cancel_right`, `sympOfCircuit_hLayer`, `sympHLayer_mul_self`, `sympHLayer_univ`:
  characteristic-2 matrix cancellation and symplectic action of Hadamard layers.
* `cnotMat_of_disjoint_ctrl_tgt`: explicit matrix and involution property for disjoint-support
  CNOT layers.
* `exists_cnotCircuit`: Four-Russians CNOT synthesis of any `E ∈ GL(n, 𝔽₂)` in at most
  `2 * (n / m + 1) * (n + m + m * 2 ^ m)` gates.
-/

public section

namespace Papers.arxiv_2505_08069

open Matrix Finset Cslib.Quantum
open scoped BigOperators

/-! ### Characteristic-2 matrix utilities and circuit symplectic map -/

theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

theorem zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 :=
  (zmod2_eq_zero_or_one x).resolve_left hx

theorem mat_add_self {ι κ : Type*} (A : Matrix ι κ (ZMod 2)) : A + A = 0 := by
  ext i j; exact zmod2_add_self _

theorem mat_add_cancel_right {ι κ : Type*} (A B : Matrix ι κ (ZMod 2)) :
    A + B + B = A := by
  rw [add_assoc, mat_add_self, add_zero]

theorem mat_eq_of_add_eq_zero {ι κ : Type*} {A B : Matrix ι κ (ZMod 2)}
    (h : A + B = 0) : A = B := by
  calc A = A + (B + B) := by rw [mat_add_self, add_zero]
    _ = (A + B) + B := by rw [add_assoc]
    _ = B := by rw [h, zero_add]

/-- Symplectic matrix of a circuit `C` over `cliffordGateSet` (totalized to `0` off-domain). -/
noncomputable def sympOfCircuit {n : ℕ} (C : Circuit n) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2) :=
  @dite _ (C.IsOver cliffordGateSet) (Classical.propDecidable _)
    (fun h ↦ (cliffordSymplectic n ⟨C.matrix, circuit_matrix_mem_cliffordGroup C h⟩).1)
    (fun _ ↦ 0)

theorem sympOfCircuit_eq {n : ℕ} {C : Circuit n} (hC : C.IsOver cliffordGateSet) :
    sympOfCircuit C =
      (cliffordSymplectic n ⟨C.matrix, circuit_matrix_mem_cliffordGroup C hC⟩).1 := by
  unfold sympOfCircuit
  exact dite_eq_left hC

theorem sympOfCircuit_nil (n : ℕ) : sympOfCircuit ([] : Circuit n) = 1 := by
  have hnil : Circuit.IsOver cliffordGateSet ([] : Circuit n) :=
    fun _ h ↦ absurd h List.not_mem_nil
  rw [sympOfCircuit_eq hnil]
  have h1 : (⟨Circuit.matrix ([] : Circuit n), circuit_matrix_mem_cliffordGroup [] hnil⟩ :
      cliffordGroup n) = 1 := Subtype.ext Circuit.matrix_nil
  rw [h1, map_one, OneMemClass.coe_one]

theorem sympOfCircuit_append {n : ℕ} {C D : Circuit n}
    (hC : C.IsOver cliffordGateSet) (hD : D.IsOver cliffordGateSet) :
    sympOfCircuit (C ++ D) = sympOfCircuit D * sympOfCircuit C := by
  have hCD : Circuit.IsOver cliffordGateSet (C ++ D) := fun g hg ↦ by
    rcases List.mem_append.mp hg with h | h
    · exact hC g h
    · exact hD g h
  rw [sympOfCircuit_eq hCD, sympOfCircuit_eq hD, sympOfCircuit_eq hC]
  have hmul' :
      (⟨Circuit.matrix (C ++ D), circuit_matrix_mem_cliffordGroup (C ++ D) hCD⟩ :
          cliffordGroup n) =
        ⟨D.matrix, circuit_matrix_mem_cliffordGroup D hD⟩ *
          ⟨C.matrix, circuit_matrix_mem_cliffordGroup C hC⟩ :=
    Subtype.ext (Circuit.matrix_append C D)
  simp only [hmul', map_mul, Submonoid.coe_mul]

theorem sympOfCircuit_cons {n : ℕ} {g : PlacedGate n} {C : Circuit n}
    (hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ cliffordGateSet)
    (hC : C.IsOver cliffordGateSet) :
    sympOfCircuit (g :: C) =
      sympOfCircuit C *
        (cliffordSymplectic n ⟨g.matrix, placedGate_mem_cliffordGroup g hg⟩).1 := by
  have hgC : Circuit.IsOver cliffordGateSet (g :: C) := fun x hx ↦ by
    rcases List.mem_cons.mp hx with rfl | h
    · exact hg
    · exact hC x h
  rw [sympOfCircuit_eq hgC, sympOfCircuit_eq hC]
  have hmul :
      (⟨Circuit.matrix (g :: C), circuit_matrix_mem_cliffordGroup (g :: C) hgC⟩ :
          cliffordGroup n) =
        ⟨C.matrix, circuit_matrix_mem_cliffordGroup C hC⟩ *
          ⟨g.matrix, placedGate_mem_cliffordGroup g hg⟩ :=
    Subtype.ext (Circuit.matrix_cons g C)
  simp only [hmul, map_mul, Submonoid.coe_mul]

/-! ### Hadamard layers -/

/-- Symplectic matrix of a Hadamard layer on qubit subset `T : Finset (Fin n)`. -/
def sympHLayer {n : ℕ} (T : Finset (Fin n)) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2) :=
  let D : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.diagonal fun i ↦ if i ∈ T then 1 else 0
  Matrix.fromBlocks (1 + D) D D (1 + D)

theorem sympHLayer_eq {n : ℕ} (T : Finset (Fin n)) :
    sympHLayer T =
      let D : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.diagonal fun i ↦ if i ∈ T then 1 else 0
      Matrix.fromBlocks (1 + D) D D (1 + D) := by
  rfl

/-- Parallel Hadamard circuit on a qubit subset `T : Finset (Fin n)`. -/
noncomputable def hLayer {n : ℕ} (T : Finset (Fin n)) : Circuit n :=
  ((List.finRange n).filter (fun i ↦ decide (i ∈ T))).map placeH

/-- Parallel Hadamard circuit `H^{⊗n}` on all `n` qubits. -/
noncomputable def hAll (n : ℕ) : Circuit n :=
  hLayer (Finset.univ : Finset (Fin n))

theorem hLayer_isOver {n : ℕ} (T : Finset (Fin n)) :
    (hLayer T).IsOver cliffordGateSet := by
  intro g hg
  simp only [hLayer, List.mem_map] at hg
  rcases hg with ⟨j, _, rfl⟩
  exact placeH_mem_cliffordGateSet j

theorem hAll_isOver (n : ℕ) : (hAll n).IsOver cliffordGateSet :=
  hLayer_isOver _

theorem hLayer_length_le {n : ℕ} (T : Finset (Fin n)) : (hLayer T).length ≤ n := by
  calc (hLayer T).length
      = ((List.finRange n).filter (fun i ↦ decide (i ∈ T))).length := List.length_map _
    _ ≤ (List.finRange n).length := List.length_filter_le _ _
    _ = n := List.length_finRange

theorem hAll_length_le (n : ℕ) : (hAll n).length ≤ n :=
  hLayer_length_le _

private theorem sympHLayer_mul_sympHMat {n : ℕ} (T : Finset (Fin n)) (j : Fin n) (hj : j ∉ T) :
    sympHLayer T * sympHMat j = sympHLayer (insert j T) := by
  set D : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.diagonal fun i ↦ if i ∈ T then 1 else 0
  set P : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.single j j 1
  have hDP : D * P = 0 := by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp only [D, P, Matrix.diagonal_apply_eq, Matrix.single_apply]
      split_ifs with h1 h2
      · exfalso; exact hj (h2.1 ▸ h1)
      · simp
      · simp
      · simp
    · intro x _ hx; simp [D, Matrix.diagonal_apply_ne _ (Ne.symm hx)]
    · simp
  have hDins : Matrix.diagonal (fun i ↦ if i ∈ insert j T then (1 : ZMod 2) else 0) = D + P := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [D, P, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.single_apply,
        Finset.mem_insert]
      by_cases haj : a = j
      · subst haj; simp [hj]
      · simp [haj, Ne.symm haj]
    · simp only [D, P, Matrix.add_apply, Matrix.diagonal_apply_ne _ hab, Matrix.single_apply,
        zero_add]
      have hne : ¬(j = a ∧ j = b) := fun h ↦ hab (h.1.symm.trans h.2)
      rw [ite_eq_right hne]
  rw [sympHLayer_eq, sympHMat_eq, sympHLayer_eq, hDins]
  change Matrix.fromBlocks (1 + D) D D (1 + D) * Matrix.fromBlocks (1 + P) P P (1 + P) =
    Matrix.fromBlocks (1 + (D + P)) (D + P) (D + P) (1 + (D + P))
  rw [Matrix.fromBlocks_multiply]
  congr 1
  · calc (1 + D) * (1 + P) + D * P
        = 1 + P + D + D * P + D * P := by noncomm_ring
      _ = 1 + (D + P) := by rw [hDP, add_zero, add_zero, add_assoc, add_comm P D]
  · calc (1 + D) * P + D * (1 + P)
        = P + D * P + D + D * P := by noncomm_ring
      _ = D + P := by rw [hDP, add_zero, add_zero, add_comm P D]
  · calc D * (1 + P) + (1 + D) * P
        = D + D * P + P + D * P := by noncomm_ring
      _ = D + P := by rw [hDP, add_zero, add_zero]
  · calc D * P + (1 + D) * (1 + P)
        = D * P + 1 + P + D + D * P := by noncomm_ring
      _ = 1 + (D + P) := by rw [hDP, zero_add, add_zero, add_assoc, add_comm P D]

private theorem sympOfCircuit_map_placeH {n : ℕ} (l : List (Fin n)) (hl : l.Nodup) :
    sympOfCircuit (l.map placeH) = sympHLayer l.toFinset := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.toFinset_nil, sympOfCircuit_nil, sympHLayer_eq]
    have h0 : (Matrix.diagonal fun _ : Fin n ↦ (0 : ZMod 2)) = 0 := Matrix.diagonal_zero
    simp [h0, Matrix.fromBlocks_one]
  | cons j t ih =>
    rw [List.nodup_cons] at hl
    have ht_over : Circuit.IsOver cliffordGateSet (t.map placeH) := fun g hg ↦ by
      simp only [List.mem_map] at hg
      rcases hg with ⟨k, _, rfl⟩
      exact placeH_mem_cliffordGateSet k
    rw [List.map_cons, List.toFinset_cons,
      sympOfCircuit_cons (placeH_mem_cliffordGateSet j) ht_over,
      ih hl.2, cliffordSymplectic_placeH, sympHLayer_mul_sympHMat]
    simpa [List.mem_toFinset] using hl.1

theorem sympOfCircuit_hLayer {n : ℕ} (T : Finset (Fin n)) :
    sympOfCircuit (hLayer T) = sympHLayer T := by
  have hnodup : ((List.finRange n).filter (fun i ↦ decide (i ∈ T))).Nodup :=
    (List.nodup_finRange n).filter _
  have hset : ((List.finRange n).filter (fun i ↦ decide (i ∈ T))).toFinset = T := by
    ext i; simp
  unfold hLayer
  rw [sympOfCircuit_map_placeH _ hnodup, hset]

theorem sympHLayer_mul_self {n : ℕ} (T : Finset (Fin n)) :
    sympHLayer T * sympHLayer T = 1 := by
  set D : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.diagonal fun i ↦ if i ∈ T then 1 else 0
  change Matrix.fromBlocks (1 + D) D D (1 + D) * Matrix.fromBlocks (1 + D) D D (1 + D) = 1
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · calc (1 + D) * (1 + D) + D * D = 1 + (D + D) + (D * D + D * D) := by noncomm_ring
      _ = 1 := by rw [mat_add_self, mat_add_self, add_zero, add_zero]
  · calc (1 + D) * D + D * (1 + D) = (D + D) + (D * D + D * D) := by noncomm_ring
      _ = 0 := by rw [mat_add_self, mat_add_self, add_zero]
  · calc D * (1 + D) + (1 + D) * D = (D + D) + (D * D + D * D) := by noncomm_ring
      _ = 0 := by rw [mat_add_self, mat_add_self, add_zero]
  · calc D * D + (1 + D) * (1 + D) = 1 + (D + D) + (D * D + D * D) := by noncomm_ring
      _ = 1 := by rw [mat_add_self, mat_add_self, add_zero, add_zero]

theorem sympHLayer_univ {n : ℕ} :
    sympHLayer (Finset.univ : Finset (Fin n)) = Matrix.J (Fin n) (ZMod 2) := by
  rw [sympHLayer_eq, J_zmod2_eq_fromBlocks]
  have hD : (Matrix.diagonal fun i : Fin n ↦ if i ∈ (Finset.univ : Finset (Fin n)) then
      (1 : ZMod 2) else 0) = 1 := by
    ext a b
    rw [Matrix.one_apply]
    by_cases h : a = b
    · subst h; simp
    · simp [h]
  change Matrix.fromBlocks (1 + Matrix.diagonal _) (Matrix.diagonal _)
    (Matrix.diagonal _) (1 + Matrix.diagonal _) = _
  rw [hD, mat_add_self]

theorem sympOfCircuit_hAll (n : ℕ) :
    sympOfCircuit (hAll n) = Matrix.J (Fin n) (ZMod 2) := by
  rw [hAll, sympOfCircuit_hLayer, sympHLayer_univ]

theorem sympHLayer_mem_symplecticGroup {n : ℕ} (T : Finset (Fin n)) :
    sympHLayer T ∈ Matrix.symplecticGroup (Fin n) (ZMod 2) := by
  rw [← sympOfCircuit_hLayer T, sympOfCircuit_eq (hLayer_isOver T)]
  exact (cliffordSymplectic n ⟨(hLayer T).matrix,
    circuit_matrix_mem_cliffordGroup _ (hLayer_isOver T)⟩).2

/-! ### CNOT row operations and Four-Russians `GL(n, 𝔽₂)` synthesis -/

/-- A single CNOT row operation `(c, t)` with `c ≠ t` (adds row `c` into row `t`). -/
abbrev RowOp (n : ℕ) := { p : Fin n × Fin n // p.1 ≠ p.2 }

/-- Product of `elemTransvection` matrices corresponding to a CNOT circuit list. -/
def cnotMat {n : ℕ} : List (RowOp n) → Matrix (Fin n) (Fin n) (ZMod 2)
  | [] => 1
  | op :: rest => cnotMat rest * elemTransvection op.1.1 op.1.2

/-- Realize a list of `RowOp`s as a `Circuit n` of `placeCNOT` gates. -/
noncomputable def cnotCircuit {n : ℕ} (l : List (RowOp n)) : Circuit n :=
  l.map fun op ↦ placeCNOT op.1.1 op.1.2 op.2

theorem cnotCircuit_isOver {n : ℕ} (l : List (RowOp n)) :
    (cnotCircuit l).IsOver cliffordGateSet := by
  intro g hg
  simp only [cnotCircuit, List.mem_map] at hg
  rcases hg with ⟨op, _, rfl⟩
  exact placeCNOT_mem_cliffordGateSet op.1.1 op.1.2 op.2

theorem cnotCircuit_length {n : ℕ} (l : List (RowOp n)) :
    (cnotCircuit l).length = l.length :=
  List.length_map _

theorem elemTransvection_mul_self {n : ℕ} {c t : Fin n} (h : c ≠ t) :
    elemTransvection c t * elemTransvection c t = 1 := by
  rw [elemTransvection_eq]
  set E : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.single t c 1
  have hsq : E * E = 0 := by simp [E, h]
  calc ((1 : Matrix (Fin n) (Fin n) (ZMod 2)) + E) * (1 + E)
      = 1 + (E + E) + E * E := by noncomm_ring
    _ = 1 := by rw [mat_add_self, hsq, add_zero, add_zero]

private theorem elemTransvection_inv {n : ℕ} {c t : Fin n} (h : c ≠ t) :
    (elemTransvection c t)⁻¹ = elemTransvection c t :=
  Matrix.inv_eq_right_inv (elemTransvection_mul_self h)

private theorem isUnit_det_elemTransvection {n : ℕ} {c t : Fin n} (h : c ≠ t) :
    IsUnit (elemTransvection c t).det :=
  isUnit_iff_exists_inv.mpr ⟨(elemTransvection c t).det, by
    rw [← Matrix.det_mul, elemTransvection_mul_self h, Matrix.det_one]⟩

private theorem cnotMat_append {n : ℕ} (l₁ l₂ : List (RowOp n)) :
    cnotMat (l₁ ++ l₂) = cnotMat l₂ * cnotMat l₁ := by
  induction l₁ with
  | nil => simp [cnotMat]
  | cons op rest ih => simp [cnotMat, ih, Matrix.mul_assoc]

private theorem isUnit_det_cnotMat {n : ℕ} (l : List (RowOp n)) : IsUnit (cnotMat l).det := by
  induction l with
  | nil => simp [cnotMat]
  | cons op rest ih =>
    rw [cnotMat, Matrix.det_mul]
    exact ih.mul (isUnit_det_elemTransvection op.2)

private theorem inv_mul_rev_of_isUnit {n : ℕ} {A B : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : IsUnit A.det) (hB : IsUnit B.det) :
    (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  calc (A * B) * (B⁻¹ * A⁻¹) = A * (B * B⁻¹) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A * A⁻¹ := by rw [Matrix.mul_nonsing_inv B hB, Matrix.mul_one]
    _ = 1 := Matrix.mul_nonsing_inv A hA

theorem sympOfCircuit_cnotCircuit {n : ℕ} (l : List (RowOp n)) :
    sympOfCircuit (cnotCircuit l) =
      Matrix.fromBlocks ((cnotMat l)⁻¹)ᵀ 0 0 (cnotMat l) := by
  induction l with
  | nil =>
    have h1inv : (1 : Matrix (Fin n) (Fin n) (ZMod 2))⁻¹ = 1 :=
      Matrix.inv_eq_right_inv (Matrix.one_mul 1)
    rw [cnotCircuit, List.map_nil, sympOfCircuit_nil, cnotMat, h1inv,
      Matrix.transpose_one, Matrix.fromBlocks_one]
  | cons op rest ih =>
    change sympOfCircuit (placeCNOT op.1.1 op.1.2 op.2 :: cnotCircuit rest) = _
    rw [sympOfCircuit_cons (placeCNOT_mem_cliffordGateSet op.1.1 op.1.2 op.2)
        (cnotCircuit_isOver rest)]
    rw [ih, cliffordSymplectic_placeCNOT, sympCNOTMat_eq, Matrix.fromBlocks_multiply]
    simp only [cnotMat, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    rw [inv_mul_rev_of_isUnit (isUnit_det_cnotMat rest) (isUnit_det_elemTransvection op.2),
      Matrix.transpose_mul, elemTransvection_inv op.2]

/-- If a list of row ops has pairwise-disjoint control and target index sets, its CNOT matrix is
`1 + ∑ single t c 1` and is an involution. -/
theorem cnotMat_of_disjoint_ctrl_tgt {n : ℕ} (l : List (RowOp n)) (hnodup : l.Nodup)
    (hdisj : ∀ op₁ ∈ l, ∀ op₂ ∈ l, op₁.1.1 ≠ op₂.1.2) :
    cnotMat l = 1 + ∑ op ∈ l.toFinset, Matrix.single op.1.2 op.1.1 1 ∧
      cnotMat l * cnotMat l = 1 := by
  have hprod_zero : ∀ op₁ ∈ l, ∀ op₂ ∈ l,
      Matrix.single op₁.1.2 op₁.1.1 (1 : ZMod 2) * Matrix.single op₂.1.2 op₂.1.1 1 = 0 := by
    intro op₁ h₁ op₂ h₂
    simp [hdisj op₁ h₁ op₂ h₂]
  have hmat : ∀ k : List (RowOp n), k.Nodup → (∀ op ∈ k, op ∈ l) →
      cnotMat k = 1 + ∑ op ∈ k.toFinset, Matrix.single op.1.2 op.1.1 1 := by
    intro k
    induction k with
    | nil => intro _ _; simp [cnotMat]
    | cons op rest ih =>
      intro hnd hsub
      rw [List.nodup_cons] at hnd
      have ih' := ih hnd.2 (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx))
      rw [cnotMat, ih', elemTransvection_eq, List.toFinset_cons,
        Finset.sum_insert (by simpa [List.mem_toFinset] using hnd.1)]
      set S : Matrix (Fin n) (Fin n) (ZMod 2) :=
        ∑ x ∈ rest.toFinset, Matrix.single x.1.2 x.1.1 1
      set E : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.single op.1.2 op.1.1 1
      have hcross : S * E = 0 := by
        simp only [S, E, Finset.sum_mul]
        refine Finset.sum_eq_zero fun x hx ↦ hprod_zero x
          (hsub x (List.mem_cons_of_mem _ (List.mem_toFinset.mp hx))) op
          (hsub op List.mem_cons_self)
      calc ((1 : Matrix (Fin n) (Fin n) (ZMod 2)) + S) * (1 + E)
          = 1 + E + S + S * E := by noncomm_ring
        _ = 1 + (E + S) := by rw [hcross, add_zero, add_assoc]
  have hE := hmat l hnodup (fun _ h ↦ h)
  refine ⟨hE, ?_⟩
  set A : Matrix (Fin n) (Fin n) (ZMod 2) := ∑ op ∈ l.toFinset, Matrix.single op.1.2 op.1.1 1
  have hAA : A * A = 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun y hy ↦
      hprod_zero x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)
  rw [hE]
  calc ((1 : Matrix (Fin n) (Fin n) (ZMod 2)) + A) * (1 + A)
      = 1 + (A + A) + A * A := by noncomm_ring
    _ = 1 := by rw [mat_add_self, hAA, add_zero, add_zero]

private def applyRowOps {n : ℕ} :
    List (RowOp n) → Matrix (Fin n) (Fin n) (ZMod 2) → Matrix (Fin n) (Fin n) (ZMod 2)
  | [], M => M
  | op :: rest, M => applyRowOps rest (elemTransvection op.1.1 op.1.2 * M)

private theorem applyRowOps_append {n : ℕ} (l₁ l₂ : List (RowOp n))
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    applyRowOps (l₁ ++ l₂) M = applyRowOps l₂ (applyRowOps l₁ M) := by
  induction l₁ generalizing M with
  | nil => rfl
  | cons op rest ih => exact ih _

private theorem cnotMat_reverse_mul_applyRowOps {n : ℕ} (ops : List (RowOp n))
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    cnotMat ops.reverse * applyRowOps ops M = M := by
  induction ops generalizing M with
  | nil => simp [cnotMat, applyRowOps]
  | cons op rest ih =>
    simp only [List.reverse_cons, cnotMat_append, cnotMat, Matrix.one_mul, applyRowOps]
    rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, elemTransvection_mul_self op.2, Matrix.one_mul]

private theorem isUnit_det_applyRowOps {n : ℕ} (ops : List (RowOp n))
    {M : Matrix (Fin n) (Fin n) (ZMod 2)} (hM : IsUnit M.det) :
    IsUnit (applyRowOps ops M).det := by
  induction ops generalizing M with
  | nil => exact hM
  | cons op rest ih =>
    exact ih (by rw [Matrix.det_mul]; exact (isUnit_det_elemTransvection op.2).mul hM)

private theorem elemTransvection_mul_apply {n : ℕ} (c t : Fin n) (h : c ≠ t)
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    (elemTransvection c t * M) i j = if i = t then M t j + M c j else M i j := by
  rw [elemTransvection_eq, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply,
    Finset.sum_eq_single c]
  · simp only [Matrix.single_apply, and_true]
    by_cases hit : i = t
    · subst hit; simp
    · simp [hit, Ne.symm hit]
  · intro x _ hx; simp [Ne.symm hx]
  · simp

/-- Prefix upper-triangularity: columns `< k` have `1` on the diagonal and `0` strictly below. -/
private def UpperTriUpTo {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  ∀ c : Fin n, c.1 < k → M c c = 1 ∧ ∀ i : Fin n, c.1 < i.1 → M i c = 0

/-- Lower-triangularity with unit diagonal. -/
private def UnitLowerTri {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  (∀ i : Fin n, M i i = 1) ∧ ∀ i j : Fin n, i.1 < j.1 → M i j = 0

private theorem applyRowOps_preserves_upperTriUpTo {n : ℕ} (s : ℕ) (ops : List (RowOp n))
    (hops : ∀ op ∈ ops, s ≤ op.1.1.1 ∧ s ≤ op.1.2.1)
    {M : Matrix (Fin n) (Fin n) (ZMod 2)} (hM : UpperTriUpTo s M) :
    UpperTriUpTo s (applyRowOps ops M) := by
  induction ops generalizing M with
  | nil => exact hM
  | cons op rest ih =>
    apply ih (fun x hx ↦ hops x (List.mem_cons_of_mem _ hx))
    obtain ⟨hc, ht⟩ := hops op List.mem_cons_self
    intro c hcs
    constructor
    · rw [elemTransvection_mul_apply _ _ op.2]
      have hne : c ≠ op.1.2 := fun h ↦ by omega
      simp [hne, (hM c hcs).1]
    · intro i hci
      rw [elemTransvection_mul_apply _ _ op.2]
      split_ifs with hi
      · subst hi
        rw [(hM c hcs).2 op.1.2 (by omega), (hM c hcs).2 op.1.1 (by omega), add_zero]
      · exact (hM c hcs).2 i hci

private theorem applyRowOps_preserves_unitLowerTri {n : ℕ} (ops : List (RowOp n))
    (hops : ∀ op ∈ ops, op.1.1.1 < op.1.2.1)
    {M : Matrix (Fin n) (Fin n) (ZMod 2)} (hM : UnitLowerTri M) :
    UnitLowerTri (applyRowOps ops M) := by
  induction ops generalizing M with
  | nil => exact hM
  | cons op rest ih =>
    apply ih (fun x hx ↦ hops x (List.mem_cons_of_mem _ hx))
    have hlt := hops op List.mem_cons_self
    constructor
    · intro i
      rw [elemTransvection_mul_apply _ _ op.2]
      split_ifs with hi
      · subst hi; rw [hM.1 op.1.2, hM.2 op.1.1 op.1.2 hlt, add_zero]
      · exact hM.1 i
    · intro i j hij
      rw [elemTransvection_mul_apply _ _ op.2]
      split_ifs with hi
      · subst hi; rw [hM.2 op.1.2 j hij, hM.2 op.1.1 j (lt_trans hlt hij), add_zero]
      · exact hM.2 i j hij

/-- Add source row `c` into every target row in `S` (`c ∉ S`). -/
private theorem exists_rowOps_add_to_finset {n : ℕ} (c : Fin n) (S : Finset (Fin n)) (hc : c ∉ S)
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    ∃ ops : List (RowOp n),
      ops.length = S.card ∧
      (∀ op ∈ ops, op.1.1 = c ∧ op.1.2 ∈ S) ∧
      ∀ i j : Fin n, applyRowOps ops M i j = if i ∈ S then M i j + M c j else M i j := by
  classical
  induction S using Finset.induction generalizing M with
  | empty =>
    exact ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil, fun _ _ ↦ by simp [applyRowOps]⟩
  | @insert t S ht ih =>
    have hcS : c ∉ S := fun h ↦ hc (Finset.mem_insert_of_mem h)
    have hct : c ≠ t := fun h ↦ hc (h ▸ Finset.mem_insert_self t S)
    obtain ⟨ops, hlen, hmem, happ⟩ := ih hcS (elemTransvection c t * M)
    refine ⟨⟨(c, t), hct⟩ :: ops, ?_, ?_, ?_⟩
    · simp [hlen, Finset.card_insert_of_notMem ht]
    · intro op hop
      rcases List.mem_cons.mp hop with rfl | h
      · exact ⟨rfl, Finset.mem_insert_self t S⟩
      · exact ⟨(hmem op h).1, Finset.mem_insert_of_mem (hmem op h).2⟩
    · intro i j
      rw [applyRowOps, happ i j, elemTransvection_mul_apply c t hct M i j,
        elemTransvection_mul_apply c t hct M c j]
      simp only [hct, ↓reduceIte, Finset.mem_insert]
      by_cases hiS : i ∈ S
      · have hit : i ≠ t := fun h ↦ ht (h ▸ hiS)
        simp [hiS, hit]
      · by_cases hit : i = t
        · subst hit; simp [hiS]
        · simp [hiS, hit]

/-- Every invertible matrix that is upper-triangular in columns `< j` has a pivot `M p j = 1`
with `j ≤ p`. -/
private theorem exists_pivot_of_upperTriUpTo {n : ℕ} {M : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hM : IsUnit M.det) (j : Fin n) (hU : UpperTriUpTo j.1 M) :
    ∃ p : Fin n, j.1 ≤ p.1 ∧ M p j = 1 := by
  by_contra hno
  push Not at hno
  have hzero : ∀ p : Fin n, j.1 ≤ p.1 → M p j = 0 := fun p hp ↦ by
    by_contra hne
    exact hno p hp (zmod2_eq_one_of_ne_zero hne)
  let S : Finset (Fin n) := Finset.univ.filter (·.1 < j.1)
  let T : Finset (Fin n) := Finset.univ.filter (·.1 ≤ j.1)
  have hST : S ⊂ T := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
    · simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      omega
    · have hjT : j ∈ T := by simp [T]
      rw [← heq] at hjT
      simp [S] at hjT
  have hcard_lt : Fintype.card (S → ZMod 2) < Fintype.card (T → ZMod 2) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe]
    exact Nat.pow_lt_pow_right (by decide) (Finset.card_lt_card hST)
  let f : (T → ZMod 2) → (S → ZMod 2) := fun u i ↦
    (M *ᵥ fun k ↦ if hk : k ∈ T then u ⟨k, hk⟩ else 0) i.1
  obtain ⟨u₁, u₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
  let v : Fin n → ZMod 2 := fun k ↦ if hk : k ∈ T then u₁ ⟨k, hk⟩ + u₂ ⟨k, hk⟩ else 0
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hne
    ext ⟨k, hk⟩
    have hvk := congrFun hv0 k
    simp only [v, hk, ↓reduceDIte, Pi.zero_apply] at hvk
    have := congrArg (· + u₂ ⟨k, hk⟩) hvk
    simpa [add_assoc, zmod2_add_self] using this
  have hMv : M *ᵥ v = 0 := by
    ext i
    by_cases hiS : i ∈ S
    · have hv_eq : v = (fun k ↦ if hk : k ∈ T then u₁ ⟨k, hk⟩ else 0) +
          (fun k ↦ if hk : k ∈ T then u₂ ⟨k, hk⟩ else 0) := by
        ext k; by_cases hk : k ∈ T <;> simp [v, hk]
      rw [hv_eq, Matrix.mulVec_add, Pi.add_apply]
      change f u₁ ⟨i, hiS⟩ + f u₂ ⟨i, hiS⟩ = 0
      rw [hfeq]
      exact zmod2_add_self _
    · have hij : j.1 ≤ i.1 := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiS
        exact hiS
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkT : k ∈ T
      · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hkT
        by_cases hkj : k.1 = j.1
        · have hk_eq : k = j := Fin.ext hkj
          rw [hk_eq, hzero i hij, zero_mul]
        · have hlt : k.1 < j.1 := by omega
          rw [(hU k hlt).2 i (by omega), zero_mul]
      · simp [v, hkT]
  have hv0 : v = 0 := by
    calc v = (M⁻¹ * M) *ᵥ v := by rw [Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec]
      _ = M⁻¹ *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hMv, Matrix.mulVec_zero]
  exact hv_ne hv0

/-- Active rows `≥ r` with at least one nonzero entry in column block `[s, e)`. -/
private noncomputable def activeRows {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (r s e : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n ↦
    r ≤ i.1 ∧ ∃ k : Fin n, s ≤ k.1 ∧ k.1 < e ∧ M i k ≠ 0

/-- Four-Russians row deduplication on a column block `[s, e)`. -/
private theorem dedup_block_rows {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (s e : ℕ) (hse : s ≤ e) (hen : e ≤ n) :
    ∃ ops : List (RowOp n),
      ops.length ≤ n ∧
      (∀ op ∈ ops, s ≤ op.1.1.1 ∧ op.1.1.1 < op.1.2.1) ∧
      (activeRows (applyRowOps ops M) s s e).card ≤ 2 ^ (e - s) := by
  classical
  let slice (A : Matrix (Fin n) (Fin n) (ZMod 2)) (i : Fin n) : Fin (e - s) → ZMod 2 :=
    fun k ↦ A i ⟨s + k.1, by omega⟩
  let fiber (p : Fin (e - s) → ZMod 2) : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ s ≤ i.1 ∧ slice M i = p
  have hfiber_disj : ∀ p q : Fin (e - s) → ZMod 2, p ≠ q → Disjoint (fiber p) (fiber q) := by
    intro p q hpq
    rw [Finset.disjoint_left]
    intro i hip hiq
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hip hiq
    exact hpq (hip.2.symm.trans hiq.2)
  have hstep : ∀ Q : Finset (Fin (e - s) → ZMod 2), (0 : Fin (e - s) → ZMod 2) ∉ Q →
      ∃ ops : List (RowOp n),
        ops.length ≤ ∑ p ∈ Q, (fiber p).card ∧
        (∀ op ∈ ops, s ≤ op.1.1.1 ∧ op.1.1.1 < op.1.2.1) ∧
        (∀ i : Fin n,
          (∀ p ∈ Q, (hp : (fiber p).Nonempty) → i ∉ (fiber p).erase ((fiber p).min' hp)) →
            applyRowOps ops M i = M i) ∧
        (∀ p ∈ Q, ∀ (hp : (fiber p).Nonempty), ∀ i ∈ (fiber p).erase ((fiber p).min' hp),
          slice (applyRowOps ops M) i = 0) := by
    intro Q
    induction Q using Finset.induction with
    | empty =>
      intro _
      refine ⟨[], by simp, fun _ h ↦ absurd h List.not_mem_nil, fun _ _ ↦ rfl,
        fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | @insert p Q hpQ ih =>
      intro h0_not
      have h0Q : (0 : Fin (e - s) → ZMod 2) ∉ Q := fun h ↦ h0_not (Finset.mem_insert_of_mem h)
      obtain ⟨ops, hlen, hord, hkeep, hzero⟩ := ih h0Q
      by_cases hfp : (fiber p).Nonempty
      · set r := (fiber p).min' hfp
        set S := (fiber p).erase r
        obtain ⟨ops_p, hlen_p, hmem_p, happ_p⟩ :=
          exists_rowOps_add_to_finset r S (Finset.notMem_erase r _) (applyRowOps ops M)
        refine ⟨ops ++ ops_p, ?_, ?_, ?_, ?_⟩
        · rw [List.length_append, hlen_p, Finset.sum_insert hpQ]
          have hScard : S.card ≤ (fiber p).card := Finset.card_le_card (Finset.erase_subset _ _)
          omega
        · intro op hop
          rcases List.mem_append.mp hop with h | h
          · exact hord op h
          · obtain ⟨hr_eq, htS⟩ := hmem_p op h
            have hr_mem : r ∈ fiber p := Finset.min'_mem _ hfp
            have hrs : s ≤ r.1 := (Finset.mem_filter.mp hr_mem).2.1
            have hle : r ≤ op.1.2 := Finset.min'_le _ _ (Finset.mem_of_mem_erase htS)
            have hne : op.1.2 ≠ r := (Finset.mem_erase.mp htS).1
            rw [hr_eq]
            exact ⟨hrs, Fin.lt_def.mp (lt_of_le_of_ne hle hne.symm)⟩
        · intro i hi
          rw [applyRowOps_append]
          have hiS : i ∉ S := hi p (Finset.mem_insert_self p Q) hfp
          have hiQ : ∀ q ∈ Q, (hq : (fiber q).Nonempty) →
              i ∉ (fiber q).erase ((fiber q).min' hq) := fun q hq hqne ↦
            hi q (Finset.mem_insert_of_mem hq) hqne
          ext j
          rw [happ_p i j, ite_eq_right hiS, hkeep i hiQ]
        · intro q hq hqne i hi
          rw [applyRowOps_append]
          rcases Finset.mem_insert.mp hq with hqp | hqQ
          · subst hqp
            have hi_out : ∀ q' ∈ Q, (hq' : (fiber q').Nonempty) →
                i ∉ (fiber q').erase ((fiber q').min' hq') := fun q' hq' _ hmem ↦
              Finset.disjoint_left.mp (hfiber_disj q q' (fun h ↦ hpQ (h ▸ hq')))
                (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hmem)
            have hr_out : ∀ q' ∈ Q, (hq' : (fiber q').Nonempty) →
                r ∉ (fiber q').erase ((fiber q').min' hq') := fun q' hq' _ hmem ↦
              Finset.disjoint_left.mp (hfiber_disj q q' (fun h ↦ hpQ (h ▸ hq')))
                (Finset.min'_mem _ hfp) (Finset.mem_of_mem_erase hmem)
            ext k
            have hiS : i ∈ S := hi
            simp only [slice, happ_p i _, Pi.zero_apply]
            rw [ite_eq_left hiS]
            have hi_eq := congrFun (hkeep i hi_out) ⟨s + k.1, by omega⟩
            have hr_eq := congrFun (hkeep r hr_out) ⟨s + k.1, by omega⟩
            rw [hi_eq, hr_eq]
            have hsi : slice M i = q := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2.2
            have hsr : slice M r = q := (Finset.mem_filter.mp (Finset.min'_mem _ hfp)).2.2
            have h1 := congrFun hsi k
            have h2 := congrFun hsr k
            simp only [slice] at h1 h2
            rw [h1, h2, zmod2_add_self]
          · have hi_notS : i ∉ S := fun hmem ↦
              Finset.disjoint_left.mp (hfiber_disj p q (fun h ↦ hpQ (h ▸ hqQ)))
                (Finset.mem_of_mem_erase hmem) (Finset.mem_of_mem_erase hi)
            ext k
            simp only [slice, happ_p i _, ite_eq_right hi_notS]
            exact congrFun (hzero q hqQ hqne i hi) k
      · refine ⟨ops, ?_, hord, ?_, ?_⟩
        · rw [Finset.sum_insert hpQ]; omega
        · intro i hi
          exact hkeep i fun q hq hqne ↦ hi q (Finset.mem_insert_of_mem hq) hqne
        · intro q hq hqne i hi
          rcases Finset.mem_insert.mp hq with rfl | hqQ
          · exact absurd hqne hfp
          · exact hzero q hqQ hqne i hi
  let Q : Finset (Fin (e - s) → ZMod 2) := Finset.univ.erase 0
  obtain ⟨ops, hlen, hord, hkeep, hzero⟩ := hstep Q (Finset.notMem_erase 0 _)
  refine ⟨ops, ?_, hord, ?_⟩
  · have hsum_le : ∑ p ∈ Q, (fiber p).card ≤ n := by
      have hbi : (Q.biUnion fiber).card = ∑ p ∈ Q, (fiber p).card :=
        Finset.card_biUnion fun p _ q _ hpq ↦ hfiber_disj p q hpq
      calc ∑ p ∈ Q, (fiber p).card = (Q.biUnion fiber).card := hbi.symm
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    exact hlen.trans hsum_le
  · set active := activeRows (applyRowOps ops M) s s e
    have hinj : Set.InjOn (slice M) (active : Set (Fin n)) := by
      intro i hi j hj hij
      have hact (x : Fin n) (hx : x ∈ active) :
          ∃ hp : (fiber (slice M x)).Nonempty, x = (fiber (slice M x)).min' hp := by
        simp only [active, activeRows, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨hxs, k, hsk, hke, hne⟩ := hx
        have hslice_ne : slice (applyRowOps ops M) x ≠ 0 := by
          intro h0
          have hk0 := congrFun h0 ⟨k.1 - s, by omega⟩
          have hidx : (⟨s + (k.1 - s), by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
          simp only [slice, hidx, Pi.zero_apply] at hk0
          exact hne hk0
        have hx_in_fib : x ∈ fiber (slice M x) := by simp [fiber, hxs]
        have hne_fib : (fiber (slice M x)).Nonempty := ⟨x, hx_in_fib⟩
        have hsliceM_ne : slice M x ≠ 0 := by
          intro h0
          have hx_out : ∀ p ∈ Q, (hp : (fiber p).Nonempty) →
              x ∉ (fiber p).erase ((fiber p).min' hp) := fun p hp _ hmem ↦ by
            have hxp : slice M x = p := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hmem)).2.2
            exact (Finset.mem_erase.mp hp).1 (hxp.symm.trans h0)
          have hkeepx := hkeep x hx_out
          apply hslice_ne
          ext t
          simp only [slice, hkeepx]
          exact congrFun h0 t
        have hpQ : slice M x ∈ Q := Finset.mem_erase.mpr ⟨hsliceM_ne, Finset.mem_univ _⟩
        refine ⟨hne_fib, ?_⟩
        by_contra hne_min
        have hx_er : x ∈ (fiber (slice M x)).erase ((fiber (slice M x)).min' hne_fib) :=
          Finset.mem_erase.mpr ⟨hne_min, hx_in_fib⟩
        exact hslice_ne (hzero (slice M x) hpQ hne_fib x hx_er)
      obtain ⟨hpi, hxi⟩ := hact i (Finset.mem_coe.mp hi)
      obtain ⟨hpj, hxj⟩ := hact j (Finset.mem_coe.mp hj)
      simp only [hij] at hxi
      exact hxi.trans hxj.symm
    calc active.card
        = (active.image (slice M)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin (e - s) → ZMod 2)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ (e - s) := by simp [ZMod.card]

/-- Gaussian elimination across columns `[s, e)` once at most `2 ^ (e - s)` rows `≥ s` are active
in `[s, e)`. Preserves `UnitLowerTri` when it holds initially. -/
private theorem elim_block_cols {n : ℕ} (s e : ℕ) (hse : s ≤ e) (hen : e ≤ n)
    {M : Matrix (Fin n) (Fin n) (ZMod 2)} (hM : IsUnit M.det) (hU : UpperTriUpTo s M)
    (hact : (activeRows M s s e).card ≤ 2 ^ (e - s)) :
    ∃ ops : List (RowOp n),
      ops.length ≤ (e - s) * (1 + 2 ^ (e - s)) ∧
      (∀ op ∈ ops, s ≤ op.1.1.1 ∧ s ≤ op.1.2.1) ∧
      UpperTriUpTo e (applyRowOps ops M) ∧
      (UnitLowerTri M → UnitLowerTri (applyRowOps ops M)) := by
  classical
  suffices hgen : ∀ d : ℕ, d ≤ e - s →
      ∃ ops : List (RowOp n),
        ops.length ≤ d * (1 + 2 ^ (e - s)) ∧
        (∀ op ∈ ops, s ≤ op.1.1.1 ∧ s ≤ op.1.2.1) ∧
        UpperTriUpTo (s + d) (applyRowOps ops M) ∧
        (activeRows (applyRowOps ops M) (s + d) s e).card ≤ 2 ^ (e - s) ∧
        (UnitLowerTri M → UnitLowerTri (applyRowOps ops M)) by
    obtain ⟨ops, hlen, hord, hUe, _, hlow⟩ := hgen (e - s) le_rfl
    have heq : s + (e - s) = e := by omega
    rw [heq] at hUe
    exact ⟨ops, hlen, hord, hUe, hlow⟩
  intro d
  induction d with
  | zero =>
    intro _
    exact ⟨[], by simp, fun _ h ↦ absurd h List.not_mem_nil, by simpa [applyRowOps] using hU,
      by simpa [applyRowOps] using hact, id⟩
  | succ d ih =>
    intro hd
    obtain ⟨ops, hlen, hord, hUd, hactd, hlowd⟩ := ih (by omega)
    set M₁ := applyRowOps ops M
    have hM₁ : IsUnit M₁.det := isUnit_det_applyRowOps ops hM
    let j : Fin n := ⟨s + d, by omega⟩
    have hpiv : ∃ ops_piv : List (RowOp n),
        ops_piv.length ≤ 1 ∧
        (∀ op ∈ ops_piv, s ≤ op.1.1.1 ∧ s ≤ op.1.2.1) ∧
        applyRowOps ops_piv M₁ j j = 1 ∧
        UpperTriUpTo (s + d) (applyRowOps ops_piv M₁) ∧
        (∀ i : Fin n, j.1 < i.1 → applyRowOps ops_piv M₁ i = M₁ i) ∧
        (UnitLowerTri M₁ → UnitLowerTri (applyRowOps ops_piv M₁)) := by
      by_cases hjj : M₁ j j = 1
      · exact ⟨[], by simp, fun _ h ↦ absurd h List.not_mem_nil, hjj, hUd, fun _ _ ↦ rfl, id⟩
      · obtain ⟨p, hjp, hp1⟩ := exists_pivot_of_upperTriUpTo hM₁ j hUd
        have hpne : p ≠ j := fun h ↦ hjj (h ▸ hp1)
        refine ⟨[⟨(p, j), hpne⟩], by simp, ?_, ?_, ?_, ?_, ?_⟩
        · intro op hop
          simp only [List.mem_singleton] at hop; subst hop
          exact ⟨by dsimp only; simp only [j] at hjp; omega, by dsimp only; simp [j]⟩
        · simp only [applyRowOps, elemTransvection_mul_apply p j hpne M₁ j j, ↓reduceIte, hp1]
          have hjj0 : M₁ j j = 0 := by
            by_contra hne; exact hjj (zmod2_eq_one_of_ne_zero hne)
          rw [hjj0, zero_add]
        · apply applyRowOps_preserves_upperTriUpTo (s + d)
          · intro op hop
            simp only [List.mem_singleton] at hop; subst hop
            exact ⟨hjp, le_rfl⟩
          · exact hUd
        · intro i hij
          ext col
          have hne : i ≠ j := fun h ↦ by omega
          simp [applyRowOps, elemTransvection_mul_apply p j hpne M₁ i col, hne]
        · intro hlow
          exfalso
          exact hjj (hlow.1 j)
    obtain ⟨ops_piv, hlen_piv, hord_piv, hM₂jj, hUd₂, hrows₂, hlow₂⟩ := hpiv
    set M₂ := applyRowOps ops_piv M₁
    let elimSet : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ j.1 < i.1 ∧ M₂ i j = 1
    have hj_not : j ∉ elimSet := by simp [elimSet]
    obtain ⟨ops_el, hlen_el, hmem_el, happ_el⟩ := exists_rowOps_add_to_finset j elimSet hj_not M₂
    have helim_sub : elimSet ⊆ activeRows M₁ (s + d) s e := by
      intro i hi
      simp only [elimSet, activeRows, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      refine ⟨by simp only [j] at hi; omega, j, by simp [j], by simp only [j]; omega, ?_⟩
      have hrow := congrFun (hrows₂ i hi.1) j
      rw [← hrow, hi.2]
      decide
    have helim_card : elimSet.card ≤ 2 ^ (e - s) :=
      (Finset.card_le_card helim_sub).trans hactd
    refine ⟨ops ++ ops_piv ++ ops_el, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_append, hlen_el]
      have h1 : (d + 1) * (1 + 2 ^ (e - s)) = d * (1 + 2 ^ (e - s)) + (1 + 2 ^ (e - s)) := by ring
      omega
    · intro op hop
      rcases List.mem_append.mp hop with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact hord op h1
        · exact hord_piv op h2
      · obtain ⟨hc, ht⟩ := hmem_el op h3
        simp only [elimSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rw [hc]
        exact ⟨by simp [j], by simp only [j] at ht; omega⟩
    · rw [applyRowOps_append, applyRowOps_append]
      intro c hc
      by_cases hcj : c.1 = s + d
      · have hceq : c = j := Fin.ext hcj
        subst hceq
        constructor
        · rw [happ_el j j, ite_eq_right hj_not, hM₂jj]
        · intro i hij
          rw [happ_el i j]
          by_cases h1 : M₂ i j = 1
          · have hi_mem : i ∈ elimSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, h1⟩
            rw [ite_eq_left hi_mem, h1, hM₂jj, zmod2_add_self]
          · have hi_not : i ∉ elimSet := by simp [elimSet, h1]
            rw [ite_eq_right hi_not]
            by_contra hne; exact h1 (zmod2_eq_one_of_ne_zero hne)
      · have hlt : c.1 < s + d := by omega
        have hpres : UpperTriUpTo (s + d) (applyRowOps ops_el M₂) := by
          apply applyRowOps_preserves_upperTriUpTo (s + d) ops_el _ hUd₂
          intro op hop
          obtain ⟨hc1, ht1⟩ := hmem_el op hop
          simp only [elimSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht1
          rw [hc1]
          exact ⟨by simp [j], by simp only [j] at ht1; omega⟩
        exact hpres c hlt
    · rw [applyRowOps_append, applyRowOps_append]
      have hsub : activeRows (applyRowOps ops_el M₂) (s + (d + 1)) s e ⊆
          activeRows M₁ (s + d) s e := by
        intro i hi
        simp only [activeRows, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        obtain ⟨hid, k, hsk, hke, hne⟩ := hi
        refine ⟨by omega, ?_⟩
        by_cases hi_el : i ∈ elimSet
        · exact (Finset.mem_filter.mp (helim_sub hi_el)).2.2
        · rw [happ_el i k, ite_eq_right hi_el, congrFun (hrows₂ i (by simp only [j]; omega)) k]
            at hne
          exact ⟨k, hsk, hke, hne⟩
      exact (Finset.card_le_card hsub).trans hactd
    · intro hlow
      rw [applyRowOps_append, applyRowOps_append]
      apply applyRowOps_preserves_unitLowerTri ops_el _ (hlow₂ (hlowd hlow))
      intro op hop
      obtain ⟨hc, ht⟩ := hmem_el op hop
      simp only [elimSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rw [hc]
      exact ht.1

/-- Reduce any invertible matrix `E` to upper-triangular form with unit diagonal in at most
`(n / m + 1) * (n + m + m * 2 ^ m)` row operations. If `E` is already unit lower-triangular, the
result is `1`. -/
private theorem reduce_to_upperTri {n : ℕ} (E : Matrix (Fin n) (Fin n) (ZMod 2))
    (hE : IsUnit E.det) (m : ℕ) (hm : 0 < m) :
    ∃ ops : List (RowOp n),
      ops.length ≤ (n / m + 1) * (n + m + m * 2 ^ m) ∧
      UpperTriUpTo n (applyRowOps ops E) ∧
      (UnitLowerTri E → applyRowOps ops E = 1) := by
  have hblocks : ∀ b : ℕ,
      ∃ ops : List (RowOp n),
        ops.length ≤ b * (n + m + m * 2 ^ m) ∧
        UpperTriUpTo (min (b * m) n) (applyRowOps ops E) ∧
        (UnitLowerTri E → UnitLowerTri (applyRowOps ops E)) := by
    intro b
    induction b with
    | zero =>
      refine ⟨[], by simp, fun c hc ↦ by simp at hc, id⟩
    | succ b ih =>
      obtain ⟨ops, hlen, hU, hlow⟩ := ih
      set M₁ := applyRowOps ops E
      have hM₁ : IsUnit M₁.det := isUnit_det_applyRowOps ops hE
      set s := min (b * m) n
      set e := min ((b + 1) * m) n
      have hbm : (b + 1) * m = b * m + m := by ring
      have hse : s ≤ e := min_le_min_right n (by omega)
      have hen : e ≤ n := min_le_right _ _
      have hw : e - s ≤ m := by
        simp only [s, e, hbm]
        omega
      obtain ⟨ops_d, hlen_d, hord_d, hact_d⟩ := dedup_block_rows M₁ s e hse hen
      set M₂ := applyRowOps ops_d M₁
      have hM₂ : IsUnit M₂.det := isUnit_det_applyRowOps ops_d hM₁
      have hU₂ : UpperTriUpTo s M₂ :=
        applyRowOps_preserves_upperTriUpTo s ops_d
          (fun op hop ↦ ⟨(hord_d op hop).1, by have := hord_d op hop; omega⟩) hU
      have hlow₂ : UnitLowerTri E → UnitLowerTri M₂ := fun h ↦
        applyRowOps_preserves_unitLowerTri ops_d (fun op hop ↦ (hord_d op hop).2) (hlow h)
      obtain ⟨ops_e, hlen_e, _, hUe, hlow_e⟩ := elim_block_cols s e hse hen hM₂ hU₂ hact_d
      refine ⟨ops ++ ops_d ++ ops_e, ?_, ?_, ?_⟩
      · rw [List.length_append, List.length_append]
        have hpow : 2 ^ (e - s) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hw
        have hmul : (e - s) * (1 + 2 ^ (e - s)) ≤ m * (1 + 2 ^ m) :=
          Nat.mul_le_mul hw (Nat.add_le_add_left hpow 1)
        have hexp : m * (1 + 2 ^ m) = m + m * 2 ^ m := by ring
        have hstep : (b + 1) * (n + m + m * 2 ^ m) =
            b * (n + m + m * 2 ^ m) + (n + m + m * 2 ^ m) := by ring
        omega
      · rw [applyRowOps_append, applyRowOps_append]
        exact hUe
      · intro h
        rw [applyRowOps_append, applyRowOps_append]
        exact hlow_e (hlow₂ h)
  obtain ⟨ops, hlen, hU, hlow⟩ := hblocks (n / m + 1)
  have hcover : min ((n / m + 1) * m) n = n := by
    apply min_eq_right
    have := Nat.lt_div_mul_add hm (a := n)
    nlinarith
  rw [hcover] at hU
  refine ⟨ops, hlen, hU, fun h ↦ ?_⟩
  have hlt := hlow h
  ext i j
  rw [Matrix.one_apply]
  rcases lt_trichotomy i.1 j.1 with hij | hij | hij
  · rw [hlt.2 i j hij]
    have hne : i ≠ j := fun heq ↦ by omega
    simp [hne]
  · have heq : i = j := Fin.ext hij
    subst heq
    simp [hlt.1 i]
  · rw [(hU j j.2).2 i hij]
    have hne : i ≠ j := fun heq ↦ by omega
    simp [hne]

private def revRowOp {n : ℕ} (op : RowOp n) : RowOp n :=
  ⟨(op.1.1.rev, op.1.2.rev), fun h ↦ op.2 (Fin.rev_injective h)⟩

private theorem applyRowOps_rev {n : ℕ} (ops : List (RowOp n))
    (U : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (applyRowOps (ops.map revRowOp) U).submatrix Fin.rev Fin.rev =
      applyRowOps ops (U.submatrix Fin.rev Fin.rev) := by
  induction ops generalizing U with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.map_cons, applyRowOps]
    rw [ih]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply]
    change (elemTransvection op.1.1.rev op.1.2.rev * U) i.rev j.rev =
      (elemTransvection op.1.1 op.1.2 * U.submatrix Fin.rev Fin.rev) i j
    rw [elemTransvection_mul_apply _ _ (fun h ↦ op.2 (Fin.rev_injective h)),
      elemTransvection_mul_apply _ _ op.2]
    have hiff : i.rev = op.1.2.rev ↔ i = op.1.2 := Fin.rev_injective.eq_iff
    rw [if_congr hiff rfl rfl]
    split_ifs <;> rfl

/-- Four-Russians CNOT synthesis: every invertible `E ∈ GL(n, 𝔽₂)` is realized as
`fromBlocks (E⁻¹)ᵀ 0 0 E` by an `{H, S, CNOT}` circuit of length at most
`2 * (n / m + 1) * (n + m + m * 2 ^ m)`. -/
theorem exists_cnotCircuit {n : ℕ} (E : Matrix (Fin n) (Fin n) (ZMod 2))
    (hE : IsUnit E.det) (m : ℕ) (hm : 0 < m) :
    ∃ C : Circuit n,
      C.IsOver cliffordGateSet ∧
      C.length ≤ 2 * (n / m + 1) * (n + m + m * 2 ^ m) ∧
      sympOfCircuit C = Matrix.fromBlocks (E⁻¹)ᵀ 0 0 E := by
  obtain ⟨ops₁, hlen₁, hU₁, _⟩ := reduce_to_upperTri E hE m hm
  set U := applyRowOps ops₁ E
  have hU_unit : IsUnit U.det := isUnit_det_applyRowOps ops₁ hE
  let revEquiv : Equiv.Perm (Fin n) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  set Urev := U.submatrix Fin.rev Fin.rev
  have hUrev_det : IsUnit Urev.det := by
    have hdet : Urev.det = U.det := Matrix.det_submatrix_equiv_self revEquiv U
    rwa [hdet]
  have hUrev_low : UnitLowerTri Urev := by
    constructor
    · intro i
      exact (hU₁ i.rev i.rev.2).1
    · intro i j hij
      have hgt : j.rev.1 < i.rev.1 := by
        simp only [Fin.val_rev]
        omega
      exact (hU₁ j.rev j.rev.2).2 i.rev hgt
  obtain ⟨ops₂, hlen₂, _, hUrev_one⟩ := reduce_to_upperTri Urev hUrev_det m hm
  have h1_rev : applyRowOps (ops₂.map revRowOp) U = 1 := by
    have hsub := applyRowOps_rev ops₂ U
    rw [hUrev_one hUrev_low] at hsub
    ext i j
    have hij := congrFun (congrFun hsub i.rev) j.rev
    simp only [Matrix.submatrix_apply, Fin.rev_rev, Matrix.one_apply,
      Fin.rev_injective.eq_iff] at hij
    exact hij
  set ops := ops₁ ++ ops₂.map revRowOp
  have hE_eq : cnotMat ops.reverse = E := by
    have h := cnotMat_reverse_mul_applyRowOps ops E
    rw [applyRowOps_append, h1_rev, Matrix.mul_one] at h
    exact h
  refine ⟨cnotCircuit ops.reverse, cnotCircuit_isOver _, ?_, ?_⟩
  · rw [cnotCircuit_length, List.length_reverse, List.length_append, List.length_map]
    have h2 : 2 * (n / m + 1) * (n + m + m * 2 ^ m) =
        (n / m + 1) * (n + m + m * 2 ^ m) + (n / m + 1) * (n + m + m * 2 ^ m) := by ring
    omega
  · rw [sympOfCircuit_cnotCircuit, hE_eq]

end Papers.arxiv_2505_08069
