module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sowmitra Das, "Measurement-Assisted
   Clifford Synthesis", arXiv:2511.19732, https://arxiv.org/abs/2511.19732. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19732.TableauInversion
public import Papers.arxiv_2511_19732.QuantumFilter
public import CslibFrontier.Computability.Circuit.Quantum.Basic

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Measurement-Assisted Clifford Synthesis: Construction and Proof

Formalizes Section 3 ("Construction", `main.tex:137-153`, Figure 1) and Section 4 ("Proof",
`main.tex:154-436`, Figure 2) of Sowmitra Das, *"Measurement-Assisted Clifford Synthesis"*
(`arXiv:2511.19732`).

## Main definitions

* `Papers.arxiv_2511_19732.invConjZ`, `Papers.arxiv_2511_19732.invConjX`: the inverse-tableau
  operators `Z̃_i = Cᴴ Z_i C` and `X̃_i = Cᴴ X_i C` (`main.tex:140-143`).
* `Papers.arxiv_2511_19732.stageCPn`, `Papers.arxiv_2511_19732.stageCPnOfTableau`: the `CP_n`
  stage of `2n` controlled `n`-qubit Paulis (`main.tex:147`, Figure 1).
* `Papers.arxiv_2511_19732.stageCP1`: the `CP_1` stage of `2n` controlled single-qubit Paulis
  (`main.tex:148`, Figure 1).
* `Papers.arxiv_2511_19732.synthesisPreMeasureUnitary`,
  `Papers.arxiv_2511_19732.synthesisJointChannel`,
  `Papers.arxiv_2511_19732.synthesisChannel`,
  `Papers.arxiv_2511_19732.synthesisPreMeasureState`: the full `A - CP_n - CP_1 - M_A - P_1`
  synthesis protocol on mixed and pure states (`main.tex:151`).

## Main results

* `Papers.arxiv_2511_19732.stageFilterPre_eq_filterPreUnitary`,
  `Papers.arxiv_2511_19732.stageCP1_eq_filterPostUnitary`: exact agreement of the sequential
  `Fin n` gate layers with `filterPreUnitary` and `filterPostUnitary`.
* `Papers.arxiv_2511_19732.stageCPn_eq_conj_stageFilterPre`,
  `Papers.arxiv_2511_19732.synthesisPreMeasureUnitary_eq_filterUnitary_mul`,
  `Papers.arxiv_2511_19732.twoQubit_equiv_circuit`: exact circuit equivalence reducing
  Figure 2(a) to Figure 2(b) for arbitrary `n` and specifically `n = 2` (`main.tex:351-375`).
* `Papers.arxiv_2511_19732.synthesisJointChannel_eq`,
  `Papers.arxiv_2511_19732.synthesisChannel_eq_conj`: the synthesis circuit implements
  `ρ ↦ C ρ Cᴴ` identically for every `n`-qubit unitary (in particular every Clifford) and every
  mixed state `ρ` (`main.tex:435`).
* `Papers.arxiv_2511_19732.synthesis_condState_corrected`,
  `Papers.arxiv_2511_19732.synthesis_measure_ancilla_prob`,
  `Papers.arxiv_2511_19732.synthesis_postMeasure_corrected`: pure-state synthesis, outcome
  probabilities independent of `|ψ⟩`, and deterministic post-measurement recovery of `C |ψ⟩` up to
  a global unit-modulus phase (`main.tex:144`).
* `Papers.arxiv_2511_19732.synthesisChannelOfTableau_eq_conj`: end-to-end synthesis of any
  Clifford unitary `C` driven directly by its inverted stabilizer tableau from Appendix A.
-/

public section

namespace Papers.arxiv_2511_19732

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker

private theorem unitary_conjTranspose_mul {α : Type*} [Fintype α] [DecidableEq α]
    (C : unitaryGroup α ℂ) : (C : Matrix α α ℂ)ᴴ * (C : Matrix α α ℂ) = 1 := by
  simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp C.2

private theorem unitary_mul_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    (C : unitaryGroup α ℂ) : (C : Matrix α α ℂ) * (C : Matrix α α ℂ)ᴴ = 1 := by
  simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp C.2

section SynthesisConstruction

variable {n : ℕ}

/-! ### Inverse conjugations and ordered circuit stages -/

/-- Inverse-tableau `Z`-operator `Z̃_i = Cᴴ Z_i C` (`main.tex:141`). -/
noncomputable def invConjZ (C : unitaryGroup (Fin n → Bool) ℂ) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (C : Matrix _ _ ℂ)ᴴ * siteZ i * (C : Matrix _ _ ℂ)

/-- Inverse-tableau `X`-operator `X̃_i = Cᴴ X_i C` (`main.tex:142`). -/
noncomputable def invConjX (C : unitaryGroup (Fin n → Bool) ℂ) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (C : Matrix _ _ ℂ)ᴴ * siteX i * (C : Matrix _ _ ℂ)

theorem invConjZ_mem_unitaryGroup (C : unitaryGroup (Fin n → Bool) ℂ) (i : Fin n) :
    invConjZ C i ∈ unitaryGroup (Fin n → Bool) ℂ :=
  (unitaryGroup _ ℂ).mul_mem
    ((unitaryGroup _ ℂ).mul_mem C⁻¹.2 (siteZ_mem_unitaryGroup i)) C.2

theorem invConjX_mem_unitaryGroup (C : unitaryGroup (Fin n → Bool) ℂ) (i : Fin n) :
    invConjX C i ∈ unitaryGroup (Fin n → Bool) ℂ :=
  (unitaryGroup _ ℂ).mul_mem
    ((unitaryGroup _ ℂ).mul_mem C⁻¹.2 (siteX_mem_unitaryGroup i)) C.2

/-- For a Clifford unitary `C`, `invConjZ C i` agrees with row `i` of the `Z`-block of the inverse
stabilizer tableau `tableauOfClifford C⁻¹`. -/
theorem invConjZ_eq_invTableau_zRowOp (C : unitaryGroup (Fin n → Bool) ℂ) (hC : IsClifford C)
    (i : Fin n) :
    invConjZ C i = (tableauOfClifford C⁻¹ (isClifford_inv hC)).zRowOp i := by
  rw [tableauOfClifford_zRowOp]
  have hcoe : ((C⁻¹ : unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ := rfl
  rw [hcoe, conjTranspose_conjTranspose, invConjZ]

/-- For a Clifford unitary `C`, `invConjX C i` agrees with row `i` of the `X`-block of the inverse
stabilizer tableau `tableauOfClifford C⁻¹`. -/
theorem invConjX_eq_invTableau_xRowOp (C : unitaryGroup (Fin n → Bool) ℂ) (hC : IsClifford C)
    (i : Fin n) :
    invConjX C i = (tableauOfClifford C⁻¹ (isClifford_inv hC)).xRowOp i := by
  rw [tableauOfClifford_xRowOp]
  have hcoe : ((C⁻¹ : unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ := rfl
  rw [hcoe, conjTranspose_conjTranspose, invConjX]

/-- Sequential controlled-gate layer for a list of target qubits `L`, applying
`Ctrl_{a_{iz}}(U_Z i)` followed by `Ctrl_{a_{ix}}(U_X i)` for each `i ∈ L` in list order. -/
noncomputable def seqCtrlPairs (U_Z U_X : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (L : List (Fin n)) :
    Matrix (AncillaBasis (Fin n) × (Fin n → Bool))
      (AncillaBasis (Fin n) × (Fin n → Bool)) ℂ :=
  L.foldl
    (fun acc i =>
      ctrlOp (fun a => a.2 i) (U_X i) * ctrlOp (fun a => a.1 i) (U_Z i) * acc)
    1

/-- Stage 2 (`CP_n`) of the synthesis circuit (`main.tex:147`, Figure 1): applies
`Ctrl_{a_{1z}}(Z̃_1), Ctrl_{a_{1x}}(X̃_1), ..., Ctrl_{a_{nz}}(Z̃_n),
  Ctrl_{a_{nx}}(X̃_n)` in order. -/
noncomputable def stageCPn (C : unitaryGroup (Fin n → Bool) ℂ) :
    Matrix (AncillaBasis (Fin n) × (Fin n → Bool))
      (AncillaBasis (Fin n) × (Fin n → Bool)) ℂ :=
  seqCtrlPairs (invConjZ C) (invConjX C) (List.finRange n)

/-- Tableau-driven Stage 2 (`CP_n`) constructed directly from a stabilizer tableau `T`
(`main.tex:144-147`). -/
noncomputable def stageCPnOfTableau (T : StabilizerTableau (Fin n)) :
    Matrix (AncillaBasis (Fin n) × (Fin n → Bool))
      (AncillaBasis (Fin n) × (Fin n → Bool)) ℂ :=
  seqCtrlPairs T.zRowOp T.xRowOp (List.finRange n)

theorem stageCPnOfTableau_eq_foldl (T : StabilizerTableau (Fin n)) :
    stageCPnOfTableau T =
      (List.finRange n).foldl
        (fun acc i =>
          ctrlOp (fun a => a.2 i) (T.xRowOp i) * ctrlOp (fun a => a.1 i) (T.zRowOp i) * acc)
        1 := by
  rfl

theorem stageCPnOfTableau_invTableau (C : unitaryGroup (Fin n → Bool) ℂ) (hC : IsClifford C) :
    stageCPnOfTableau (tableauOfClifford C⁻¹ (isClifford_inv hC)) = stageCPn C := by
  simp only [stageCPnOfTableau, stageCPn, seqCtrlPairs]
  congr 1
  funext acc i
  rw [invConjZ_eq_invTableau_zRowOp C hC i, invConjX_eq_invTableau_xRowOp C hC i]

/-- Pre-encoding layer of the `n`-qubit filter in sequential `Fin n` order
(`fig:equiv-circuit`(b), `main.tex:317-321`). -/
noncomputable def stageFilterPre (n : ℕ) :
    Matrix (AncillaBasis (Fin n) × (Fin n → Bool))
      (AncillaBasis (Fin n) × (Fin n → Bool)) ℂ :=
  seqCtrlPairs siteZ siteX (List.finRange n)

/-- Reverse sequential controlled-gate layer for `L`, applying `Ctrl_{a_{ix}}(X_i)` followed by
`Ctrl_{a_{iz}}(Z_i)` from the last element of `L` down to the first. -/
noncomputable def seqCtrlPairsRev (L : List (Fin n)) :
    Matrix (AncillaBasis (Fin n) × (Fin n → Bool))
      (AncillaBasis (Fin n) × (Fin n → Bool)) ℂ :=
  L.foldr
    (fun i acc =>
      ctrlOp (fun a => a.1 i) (siteZ i) * ctrlOp (fun a => a.2 i) (siteX i) * acc)
    1

theorem seqCtrlPairsRev_nil : seqCtrlPairsRev ([] : List (Fin n)) = 1 := by
  rfl

theorem seqCtrlPairsRev_cons (i : Fin n) (L : List (Fin n)) :
    seqCtrlPairsRev (i :: L) =
      ctrlOp (fun a => a.1 i) (siteZ i) * ctrlOp (fun a => a.2 i) (siteX i) *
        seqCtrlPairsRev L := by
  rfl

/-- Stage 3 (`CP_1`) of the synthesis circuit (`main.tex:148`, Figure 1): applies
`Ctrl_{a_{nx}}(X_n), Ctrl_{a_{nz}}(Z_n), ..., Ctrl_{a_{1x}}(X_1), Ctrl_{a_{1z}}(Z_1)` in order. -/
noncomputable def stageCP1 (n : ℕ) :
    Matrix (AncillaBasis (Fin n) × (Fin n → Bool))
      (AncillaBasis (Fin n) × (Fin n → Bool)) ℂ :=
  seqCtrlPairsRev (List.finRange n)

theorem stageCP1_eq_seqCtrlPairsRev (n : ℕ) :
    stageCP1 n = seqCtrlPairsRev (List.finRange n) := by
  rfl

private theorem prod_siteZ_comm_siteX {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s)
    (aZ : Fin n → Bool) :
    s.noncommProd (fun j => if aZ j then siteZ j else 1) (siteZ_ite_commute aZ s) * siteX i =
      siteX i *
        s.noncommProd (fun j => if aZ j then siteZ j else 1) (siteZ_ite_commute aZ s) := by
  induction s using Finset.induction with
  | empty => simp
  | insert b t hbt ih =>
    have hib : i ≠ b := fun h => hi (h ▸ Finset.mem_insert_self b t)
    have hit : i ∉ t := fun h => hi (Finset.mem_insert_of_mem h)
    rw [Finset.noncommProd_insert_of_notMem t b _ _ hbt, Matrix.mul_assoc, ih hit,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    by_cases hzb : aZ b
    · simp only [hzb, ↓reduceIte]; exact (siteX_mul_siteZ_comm hib).symm
    · simp [hzb]

/-- Exact agreement of the sequential `Fin n` pre-encoding layer `stageFilterPre n` with
`filterPreUnitary (Fin n)`. -/
theorem stageFilterPre_eq_filterPreUnitary (n : ℕ) :
    stageFilterPre n = filterPreUnitary (Fin n) := by
  have hfold : ∀ (L : List (Fin n)), L.Nodup →
      ∀ (B : AncillaBasis (Fin n) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
        L.foldl
            (fun acc i =>
              ctrlOp (fun a => a.2 i) (siteX i) * ctrlOp (fun a => a.1 i) (siteZ i) * acc)
            (blockDiagAncilla B) =
          blockDiagAncilla fun a =>
            L.toFinset.noncommProd (fun j => if a.2 j then siteX j else 1)
                (siteX_ite_commute a.2 L.toFinset) *
              L.toFinset.noncommProd (fun j => if a.1 j then siteZ j else 1)
                (siteZ_ite_commute a.1 L.toFinset) * B a := by
    intro L hnd
    induction L with
    | nil =>
      intro B
      simp
    | cons i L ih =>
      intro B
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hiL, hndL⟩
      rw [List.foldl_cons]
      have hacc : ctrlOp (fun a => a.2 i) (siteX i) * ctrlOp (fun a => a.1 i) (siteZ i) *
          blockDiagAncilla B =
          blockDiagAncilla fun a =>
            (if a.2 i then siteX i else 1) * (if a.1 i then siteZ i else 1) * B a := by
        simp only [ctrlOp_eq_blockDiagAncilla, blockDiagAncilla_mul]
      rw [hacc, ih hndL]
      congr 1
      funext a
      have hi_not : i ∉ L.toFinset := by simpa using hiL
      have hset : (i :: L).toFinset = insert i L.toFinset := by simp
      have hprodX :
          (i :: L).toFinset.noncommProd (fun j => if a.2 j then siteX j else 1)
              (siteX_ite_commute a.2 (i :: L).toFinset) =
            (if a.2 i then siteX i else 1) *
              L.toFinset.noncommProd (fun j => if a.2 j then siteX j else 1)
                (siteX_ite_commute a.2 L.toFinset) := by
        simpa [hset] using
          Finset.noncommProd_insert_of_notMem L.toFinset i
            (fun j => if a.2 j then siteX j else 1)
            (siteX_ite_commute a.2 (insert i L.toFinset)) hi_not
      have hprodZ :
          (i :: L).toFinset.noncommProd (fun j => if a.1 j then siteZ j else 1)
              (siteZ_ite_commute a.1 (i :: L).toFinset) =
            (if a.1 i then siteZ i else 1) *
              L.toFinset.noncommProd (fun j => if a.1 j then siteZ j else 1)
                (siteZ_ite_commute a.1 L.toFinset) := by
        simpa [hset] using
          Finset.noncommProd_insert_of_notMem L.toFinset i
            (fun j => if a.1 j then siteZ j else 1)
            (siteZ_ite_commute a.1 (insert i L.toFinset)) hi_not
      rw [hprodX, hprodZ]
      have hcommX :
          L.toFinset.noncommProd (fun j => if a.2 j then siteX j else 1)
              (siteX_ite_commute a.2 L.toFinset) * (if a.2 i then siteX i else 1) =
            (if a.2 i then siteX i else 1) *
              L.toFinset.noncommProd (fun j => if a.2 j then siteX j else 1)
                (siteX_ite_commute a.2 L.toFinset) := by
        by_cases hxi : a.2 i
        · simp only [hxi, ↓reduceIte]
          clear hxi
          induction L.toFinset using Finset.induction with
          | empty => simp
          | insert b t hbt ih2 =>
            rw [Finset.noncommProd_insert_of_notMem t b _ _ hbt, Matrix.mul_assoc, ih2,
              ← Matrix.mul_assoc, ← Matrix.mul_assoc]
            congr 1
            by_cases hxb : a.2 b
            · simp only [hxb, ↓reduceIte]; exact siteX_mul_siteX_comm b i
            · simp [hxb]
        · simp [hxi]
      have hcommZ :
          L.toFinset.noncommProd (fun j => if a.1 j then siteZ j else 1)
              (siteZ_ite_commute a.1 L.toFinset) * (if a.2 i then siteX i else 1) =
            (if a.2 i then siteX i else 1) *
              L.toFinset.noncommProd (fun j => if a.1 j then siteZ j else 1)
                (siteZ_ite_commute a.1 L.toFinset) := by
        by_cases hxi : a.2 i
        · simp only [hxi, ↓reduceIte]; exact prod_siteZ_comm_siteX hi_not a.1
        · simp [hxi]
      have hcommZ2 :
          L.toFinset.noncommProd (fun j => if a.1 j then siteZ j else 1)
              (siteZ_ite_commute a.1 L.toFinset) * (if a.1 i then siteZ i else 1) =
            (if a.1 i then siteZ i else 1) *
              L.toFinset.noncommProd (fun j => if a.1 j then siteZ j else 1)
                (siteZ_ite_commute a.1 L.toFinset) := by
        by_cases hzi : a.1 i
        · simp only [hzi, ↓reduceIte]
          clear hzi
          induction L.toFinset using Finset.induction with
          | empty => simp
          | insert b t hbt ih2 =>
            rw [Finset.noncommProd_insert_of_notMem t b _ _ hbt, Matrix.mul_assoc, ih2,
              ← Matrix.mul_assoc, ← Matrix.mul_assoc]
            congr 1
            by_cases hzb : a.1 b
            · simp only [hzb, ↓reduceIte]; exact siteZ_mul_siteZ_comm b i
            · simp [hzb]
        · simp [hzi]
      calc
        L.toFinset.noncommProd (fun j => if a.2 j then siteX j else 1)
              (siteX_ite_commute a.2 L.toFinset) *
            L.toFinset.noncommProd (fun j => if a.1 j then siteZ j else 1)
              (siteZ_ite_commute a.1 L.toFinset) *
            ((if a.2 i then siteX i else 1) * (if a.1 i then siteZ i else 1) * B a)
            = L.toFinset.noncommProd (fun j => if a.2 j then siteX j else 1)
                (siteX_ite_commute a.2 L.toFinset) *
                (L.toFinset.noncommProd (fun j => if a.1 j then siteZ j else 1)
                  (siteZ_ite_commute a.1 L.toFinset) *
                  (if a.2 i then siteX i else 1)) *
                ((if a.1 i then siteZ i else 1) * B a) := by simp [Matrix.mul_assoc]
        _ = (L.toFinset.noncommProd (fun j => if a.2 j then siteX j else 1)
              (siteX_ite_commute a.2 L.toFinset) *
              (if a.2 i then siteX i else 1)) *
              (L.toFinset.noncommProd (fun j => if a.1 j then siteZ j else 1)
                (siteZ_ite_commute a.1 L.toFinset) *
                (if a.1 i then siteZ i else 1)) * B a := by
              rw [hcommZ]; simp [Matrix.mul_assoc]
        _ = (if a.2 i then siteX i else 1) *
              L.toFinset.noncommProd (fun j => if a.2 j then siteX j else 1)
                (siteX_ite_commute a.2 L.toFinset) *
              ((if a.1 i then siteZ i else 1) *
                L.toFinset.noncommProd (fun j => if a.1 j then siteZ j else 1)
                  (siteZ_ite_commute a.1 L.toFinset)) * B a := by
              rw [hcommX, hcommZ2]
  have h1 := hfold (List.finRange n) (List.nodup_finRange n) (fun _ => 1)
  rw [blockDiagAncilla_one] at h1
  rw [stageFilterPre, seqCtrlPairs, h1, filterPreUnitary_eq_blockDiagAncilla]
  congr 1
  funext a
  have htoFinset : (List.finRange n).toFinset = Finset.univ := by
    ext i; simp
  simp only [htoFinset, Matrix.mul_one, ← pauliXPow_eq_prod_siteX, ← pauliZPow_eq_prod_siteZ]

/-- Exact agreement of Stage 3 (`stageCP1 n`) with `filterPostUnitary (Fin n)`. -/
theorem stageCP1_eq_filterPostUnitary (n : ℕ) :
    stageCP1 n = filterPostUnitary (Fin n) := by
  have hfold : ∀ (L : List (Fin n)), L.Nodup →
      seqCtrlPairsRev L =
        blockDiagAncilla fun a =>
          L.toFinset.noncommProd (fun j => if a.1 j then siteZ j else 1)
              (siteZ_ite_commute a.1 L.toFinset) *
            L.toFinset.noncommProd (fun j => if a.2 j then siteX j else 1)
              (siteX_ite_commute a.2 L.toFinset) := by
    intro L hnd
    induction L with
    | nil =>
      simp [seqCtrlPairsRev]
    | cons i L ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hiL, hndL⟩
      simp only [seqCtrlPairsRev, List.foldr_cons]
      change ctrlOp (fun a => a.1 i) (siteZ i) * ctrlOp (fun a => a.2 i) (siteX i) *
        seqCtrlPairsRev L = _
      rw [ih hndL, ctrlOp_eq_blockDiagAncilla, ctrlOp_eq_blockDiagAncilla, blockDiagAncilla_mul,
        blockDiagAncilla_mul]
      congr 1
      funext a
      have hi_not : i ∉ L.toFinset := by simpa using hiL
      have hset : (i :: L).toFinset = insert i L.toFinset := by simp
      have hprodZ :
          (i :: L).toFinset.noncommProd (fun j => if a.1 j then siteZ j else 1)
              (siteZ_ite_commute a.1 (i :: L).toFinset) =
            (if a.1 i then siteZ i else 1) *
              L.toFinset.noncommProd (fun j => if a.1 j then siteZ j else 1)
                (siteZ_ite_commute a.1 L.toFinset) := by
        simpa [hset] using
          Finset.noncommProd_insert_of_notMem L.toFinset i
            (fun j => if a.1 j then siteZ j else 1)
            (siteZ_ite_commute a.1 (insert i L.toFinset)) hi_not
      have hprodX :
          (i :: L).toFinset.noncommProd (fun j => if a.2 j then siteX j else 1)
              (siteX_ite_commute a.2 (i :: L).toFinset) =
            (if a.2 i then siteX i else 1) *
              L.toFinset.noncommProd (fun j => if a.2 j then siteX j else 1)
                (siteX_ite_commute a.2 L.toFinset) := by
        simpa [hset] using
          Finset.noncommProd_insert_of_notMem L.toFinset i
            (fun j => if a.2 j then siteX j else 1)
            (siteX_ite_commute a.2 (insert i L.toFinset)) hi_not
      rw [hprodZ, hprodX]
      have hcomm :
          (if a.2 i then siteX i else 1) *
              L.toFinset.noncommProd (fun j => if a.1 j then siteZ j else 1)
                (siteZ_ite_commute a.1 L.toFinset) =
            L.toFinset.noncommProd (fun j => if a.1 j then siteZ j else 1)
              (siteZ_ite_commute a.1 L.toFinset) * (if a.2 i then siteX i else 1) := by
        by_cases hxi : a.2 i
        · simp only [hxi, ↓reduceIte]; exact (prod_siteZ_comm_siteX hi_not a.1).symm
        · simp [hxi]
      calc
        (if a.1 i then siteZ i else 1) * (if a.2 i then siteX i else 1) *
            (L.toFinset.noncommProd (fun j => if a.1 j then siteZ j else 1)
              (siteZ_ite_commute a.1 L.toFinset) *
              L.toFinset.noncommProd (fun j => if a.2 j then siteX j else 1)
                (siteX_ite_commute a.2 L.toFinset))
            = (if a.1 i then siteZ i else 1) *
                ((if a.2 i then siteX i else 1) *
                  L.toFinset.noncommProd (fun j => if a.1 j then siteZ j else 1)
                    (siteZ_ite_commute a.1 L.toFinset)) *
                L.toFinset.noncommProd (fun j => if a.2 j then siteX j else 1)
                  (siteX_ite_commute a.2 L.toFinset) := by
              simp [Matrix.mul_assoc]
        _ = (if a.1 i then siteZ i else 1) *
              L.toFinset.noncommProd (fun j => if a.1 j then siteZ j else 1)
                (siteZ_ite_commute a.1 L.toFinset) *
              ((if a.2 i then siteX i else 1) *
                L.toFinset.noncommProd (fun j => if a.2 j then siteX j else 1)
                  (siteX_ite_commute a.2 L.toFinset)) := by
              rw [hcomm]; simp [Matrix.mul_assoc]
  rw [stageCP1, hfold (List.finRange n) (List.nodup_finRange n),
    filterPostUnitary_eq_blockDiagAncilla]
  congr 1
  funext a
  have htoFinset : (List.finRange n).toFinset = Finset.univ := by
    ext i; simp
  simp only [htoFinset, ← pauliZPow_eq_prod_siteZ, ← pauliXPow_eq_prod_siteX]

/-! ### Section 4 Circuit Reduction (Figure 2(a) ≡ Figure 2(b)) -/

/-- **Telescoping reduction of Stage `CP_n`** (Section 4, `main.tex:351-375`):
applying the controlled-conjugation identity `Ctrl(Cᴴ P C) = (I ⊗ Cᴴ) Ctrl(P) (I ⊗ C)` to all
`2n` gates telescopes adjacent `(I ⊗ C)(I ⊗ Cᴴ) = I`, yielding
`stageCPn C = (I ⊗ Cᴴ) · stageFilterPre n · (I ⊗ C)`. -/
theorem stageCPn_eq_conj_stageFilterPre (C : unitaryGroup (Fin n → Bool) ℂ) :
    stageCPn C =
      ((1 : Matrix (AncillaBasis (Fin n)) (AncillaBasis (Fin n)) ℂ) ⊗ₖ (C : Matrix _ _ ℂ)ᴴ) *
        stageFilterPre n *
        ((1 : Matrix (AncillaBasis (Fin n)) (AncillaBasis (Fin n)) ℂ) ⊗ₖ (C : Matrix _ _ ℂ)) := by
  let IC : Matrix (AncillaBasis (Fin n) × (Fin n → Bool))
      (AncillaBasis (Fin n) × (Fin n → Bool)) ℂ :=
    (1 : Matrix (AncillaBasis (Fin n)) (AncillaBasis (Fin n)) ℂ) ⊗ₖ (C : Matrix _ _ ℂ)
  let ICh : Matrix (AncillaBasis (Fin n) × (Fin n → Bool))
      (AncillaBasis (Fin n) × (Fin n → Bool)) ℂ :=
    (1 : Matrix (AncillaBasis (Fin n)) (AncillaBasis (Fin n)) ℂ) ⊗ₖ (C : Matrix _ _ ℂ)ᴴ
  have hCC : IC * ICh = 1 := by
    simp [IC, ICh, ← mul_kronecker_mul, unitary_mul_conjTranspose]
  have hChC : ICh * IC = 1 := by
    simp [IC, ICh, ← mul_kronecker_mul, unitary_conjTranspose_mul]
  have hfold : ∀ (L : List (Fin n))
      (A : Matrix (AncillaBasis (Fin n) × (Fin n → Bool))
        (AncillaBasis (Fin n) × (Fin n → Bool)) ℂ),
      L.foldl
          (fun acc i =>
            ctrlOp (fun a => a.2 i) (invConjX C i) *
              ctrlOp (fun a => a.1 i) (invConjZ C i) * acc)
          (ICh * A * IC) =
        ICh *
          (L.foldl
            (fun acc i =>
              ctrlOp (fun a => a.2 i) (siteX i) *
                ctrlOp (fun a => a.1 i) (siteZ i) * acc)
            A) * IC := by
    intro L
    induction L with
    | nil => intro A; rfl
    | cons i L ih =>
      intro A
      simp only [List.foldl_cons]
      have hstep :
          ctrlOp (fun a => a.2 i) (invConjX C i) *
              ctrlOp (fun a => a.1 i) (invConjZ C i) * (ICh * A * IC) =
            ICh *
              (ctrlOp (fun a => a.2 i) (siteX i) *
                ctrlOp (fun a => a.1 i) (siteZ i) * A) * IC := by
        rw [invConjX, invConjZ, ctrlOp_conj, ctrlOp_conj]
        change (ICh * ctrlOp (fun a => a.2 i) (siteX i) * IC) *
            (ICh * ctrlOp (fun a => a.1 i) (siteZ i) * IC) * (ICh * A * IC) = _
        calc
          (ICh * ctrlOp (fun a => a.2 i) (siteX i) * IC) *
              (ICh * ctrlOp (fun a => a.1 i) (siteZ i) * IC) * (ICh * A * IC)
              = ICh * ctrlOp (fun a => a.2 i) (siteX i) * (IC * ICh) *
                  ctrlOp (fun a => a.1 i) (siteZ i) * (IC * ICh) * A * IC := by
                simp [Matrix.mul_assoc]
          _ = ICh * (ctrlOp (fun a => a.2 i) (siteX i) *
                ctrlOp (fun a => a.1 i) (siteZ i) * A) * IC := by
                rw [hCC]; simp [Matrix.mul_assoc]
      rw [hstep, ih]
  have h1 := hfold (List.finRange n) 1
  rw [Matrix.mul_one, hChC] at h1
  exact h1

/-- Full pre-measurement unitary of the synthesis circuit `A - CP_n - CP_1 - H_A`
(`main.tex:145-152`, Figure 1). -/
noncomputable def synthesisPreMeasureUnitary (C : unitaryGroup (Fin n → Bool) ℂ) :
    Matrix (AncillaBasis (Fin n) × (Fin n → Bool))
      (AncillaBasis (Fin n) × (Fin n → Bool)) ℂ :=
  (ancillaHadamard (Fin n) ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *
    stageCP1 n * stageCPn C *
    (ancillaHadamard (Fin n) ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))

/-- **Circuit equivalence theorem** (Figure 2(a) ≡ Figure 2(b), `main.tex:375`):
for every `n`-qubit unitary `C`, the pre-measurement synthesis unitary equals the `n`-qubit
quantum filter with middle operator `Cᴴ` preceded by applying `C` to the data register. -/
theorem synthesisPreMeasureUnitary_eq_filterUnitary_mul (C : unitaryGroup (Fin n → Bool) ℂ) :
    synthesisPreMeasureUnitary C =
      filterUnitary (C : Matrix _ _ ℂ)ᴴ *
        ((1 : Matrix (AncillaBasis (Fin n)) (AncillaBasis (Fin n)) ℂ) ⊗ₖ (C : Matrix _ _ ℂ)) := by
  have hcomm :
      ((1 : Matrix (AncillaBasis (Fin n)) (AncillaBasis (Fin n)) ℂ) ⊗ₖ (C : Matrix _ _ ℂ)) *
          (ancillaHadamard (Fin n) ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) =
        (ancillaHadamard (Fin n) ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *
          ((1 : Matrix (AncillaBasis (Fin n)) (AncillaBasis (Fin n)) ℂ) ⊗ₖ (C : Matrix _ _ ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_one, Matrix.one_mul]
  rw [synthesisPreMeasureUnitary, stageCPn_eq_conj_stageFilterPre,
    stageFilterPre_eq_filterPreUnitary, stageCP1_eq_filterPostUnitary, filterUnitary_eq]
  calc
    (ancillaHadamard (Fin n) ⊗ₖ 1) * filterPostUnitary (Fin n) *
        (((1 ⊗ₖ (C : Matrix _ _ ℂ)ᴴ) * filterPreUnitary (Fin n)) * (1 ⊗ₖ (C : Matrix _ _ ℂ))) *
        (ancillaHadamard (Fin n) ⊗ₖ 1)
        = (ancillaHadamard (Fin n) ⊗ₖ 1) * filterPostUnitary (Fin n) *
            (1 ⊗ₖ (C : Matrix _ _ ℂ)ᴴ) * filterPreUnitary (Fin n) *
            ((1 ⊗ₖ (C : Matrix _ _ ℂ)) * (ancillaHadamard (Fin n) ⊗ₖ 1)) := by
          simp [Matrix.mul_assoc]
    _ = (ancillaHadamard (Fin n) ⊗ₖ 1) * filterPostUnitary (Fin n) *
          (1 ⊗ₖ (C : Matrix _ _ ℂ)ᴴ) * filterPreUnitary (Fin n) *
          (ancillaHadamard (Fin n) ⊗ₖ 1) * (1 ⊗ₖ (C : Matrix _ _ ℂ)) := by
          rw [hcomm]; simp [Matrix.mul_assoc]

theorem synthesisPreMeasureUnitary_mem_unitaryGroup (C : unitaryGroup (Fin n → Bool) ℂ) :
    synthesisPreMeasureUnitary C ∈ unitaryGroup (AncillaBasis (Fin n) × (Fin n → Bool)) ℂ := by
  rw [synthesisPreMeasureUnitary_eq_filterUnitary_mul]
  exact (unitaryGroup _ ℂ).mul_mem (filterUnitary_mem_unitaryGroup C⁻¹.2)
    (kronecker_mem_unitary (one_mem _) C.2)

/-- Explicit 2-qubit circuit equivalence matching Figure 2 (`fig:equiv-circuit`,
`main.tex:251-350`). -/
theorem twoQubit_equiv_circuit (C : unitaryGroup (Fin 2 → Bool) ℂ) :
    synthesisPreMeasureUnitary C =
      filterUnitary (C : Matrix _ _ ℂ)ᴴ *
        ((1 : Matrix (AncillaBasis (Fin 2)) (AncillaBasis (Fin 2)) ℂ) ⊗ₖ (C : Matrix _ _ ℂ)) :=
  synthesisPreMeasureUnitary_eq_filterUnitary_mul C

/-! ### Main Measurement-Assisted Clifford Synthesis Theorems (Mixed & Pure States) -/

/-- Joint ancilla-plus-data output density matrix after the measurement and single-qubit Pauli
correction stage `M_A - P_1` (`main.tex:149-152`). -/
noncomputable def synthesisJointChannel (C : unitaryGroup (Fin n → Bool) ℂ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (AncillaBasis (Fin n) × (Fin n → Bool))
      (AncillaBasis (Fin n) × (Fin n → Bool)) ℂ :=
  recoveryChannel
    (synthesisPreMeasureUnitary C *
      (Matrix.single (0, 0) (0, 0) (1 : ℂ) ⊗ₖ ρ) *
      (synthesisPreMeasureUnitary C)ᴴ)

/-- Effective reduced system channel of the measurement-assisted Clifford synthesis circuit after
discarding the `2n` ancilla qubits via `Cslib.Quantum.partialTraceLeft`. -/
noncomputable def synthesisChannel (C : unitaryGroup (Fin n → Bool) ℂ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  partialTraceLeft (synthesisJointChannel C ρ)

/-- **Post-recovery joint product state** of the synthesis circuit: the ancillas decouple into a
diagonal classical mixture with weights `|α_u(Cᴴ)|²`, while the data register holds `C ρ Cᴴ`. -/
theorem synthesisJointChannel_eq (C : unitaryGroup (Fin n → Bool) ℂ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    synthesisJointChannel C ρ =
      (∑ u : AncillaBasis (Fin n),
          ((‖pauliCoeff (C : Matrix _ _ ℂ)ᴴ u.1 u.2‖ ^ 2 : ℝ) : ℂ) •
            Matrix.single u u (1 : ℂ)) ⊗ₖ
        ((C : Matrix _ _ ℂ) * ρ * (C : Matrix _ _ ℂ)ᴴ) := by
  let Cm : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := C
  have hconj :
      synthesisPreMeasureUnitary C *
          (Matrix.single (0, 0) (0, 0) (1 : ℂ) ⊗ₖ ρ) *
          (synthesisPreMeasureUnitary C)ᴴ =
        filterUnitary Cmᴴ *
          (Matrix.single (0, 0) (0, 0) (1 : ℂ) ⊗ₖ (Cm * ρ * Cmᴴ)) *
          (filterUnitary Cmᴴ)ᴴ := by
    rw [synthesisPreMeasureUnitary_eq_filterUnitary_mul, conjTranspose_mul,
      conjTranspose_kronecker, conjTranspose_one]
    have hmid :
        ((1 : Matrix (AncillaBasis (Fin n)) (AncillaBasis (Fin n)) ℂ) ⊗ₖ Cm) *
            (Matrix.single (0, 0) (0, 0) (1 : ℂ) ⊗ₖ ρ) *
            ((1 : Matrix (AncillaBasis (Fin n)) (AncillaBasis (Fin n)) ℂ) ⊗ₖ Cmᴴ) =
          Matrix.single (0, 0) (0, 0) (1 : ℂ) ⊗ₖ (Cm * ρ * Cmᴴ) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    calc
      filterUnitary Cmᴴ * (1 ⊗ₖ Cm) *
          (Matrix.single (0, 0) (0, 0) (1 : ℂ) ⊗ₖ ρ) *
          ((1 ⊗ₖ Cmᴴ) * (filterUnitary Cmᴴ)ᴴ)
          = filterUnitary Cmᴴ *
              ((1 ⊗ₖ Cm) *
                (Matrix.single (0, 0) (0, 0) (1 : ℂ) ⊗ₖ ρ) *
                (1 ⊗ₖ Cmᴴ)) *
              (filterUnitary Cmᴴ)ᴴ := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hmid]
  rw [synthesisJointChannel, hconj, ← filterOutputDensity_unit]
  simpa [Cm] using
    recoveryChannel_filterOutputDensity (fun _ : Unit => Cmᴴ) (Cm * ρ * Cmᴴ)

/-- **Main Clifford Synthesis Theorem (mixed-state form)** (Abstract `main.tex:42`, Section 3
`main.tex:144`, Section 4 `main.tex:435`): for any `n`-qubit unitary (in particular any Clifford)
`C` and any input state `ρ`, the measurement-assisted synthesis circuit implements `ρ ↦ C ρ Cᴴ`
exactly. -/
theorem synthesisChannel_eq_conj (C : unitaryGroup (Fin n → Bool) ℂ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    synthesisChannel C ρ = (C : Matrix _ _ ℂ) * ρ * (C : Matrix _ _ ℂ)ᴴ := by
  rw [synthesisChannel, synthesisJointChannel_eq, partialTraceLeft_kronecker]
  have htr :
      (∑ u : AncillaBasis (Fin n),
          ((‖pauliCoeff (C : Matrix _ _ ℂ)ᴴ u.1 u.2‖ ^ 2 : ℝ) : ℂ) •
            Matrix.single u u (1 : ℂ)).trace = 1 := by
    rw [trace_sum, Fintype.sum_prod_type]
    have hinner : ∀ x : Fin n → Bool,
        (∑ z : Fin n → Bool,
            (((‖pauliCoeff (C : Matrix _ _ ℂ)ᴴ x z‖ ^ 2 : ℝ) : ℂ) •
              Matrix.single (x, z) (x, z) (1 : ℂ)).trace) =
          ∑ z : Fin n → Bool, ((‖pauliCoeff (C : Matrix _ _ ℂ)ᴴ x z‖ ^ 2 : ℝ) : ℂ) := fun x => by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [trace_smul, Matrix.trace_single_eq_same, smul_eq_mul, mul_one]
    simp_rw [hinner]
    have hTP : ∑ _ : Unit,
        ((C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ)ᴴ *
          (C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ = 1 := by
      rw [Finset.univ_unique, Finset.sum_singleton, conjTranspose_conjTranspose]
      exact unitary_mul_conjTranspose C
    have hkraus :=
      sum_kraus_normSq_pauliCoeff
        (fun _ : Unit => (C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ) hTP
    simpa [Finset.univ_unique, Finset.sum_singleton] using hkraus
  rw [htr, one_smul]

/-- The synthesized output of a valid density matrix is a valid density matrix. -/
theorem isDensityMatrix_synthesisChannel (C : unitaryGroup (Fin n → Bool) ℂ)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (synthesisChannel C ρ) := by
  rw [synthesisChannel_eq_conj]
  exact hρ.conj_unitary C.2

/-- **End-to-end Clifford synthesis from the inverted stabilizer tableau** (combining Appendix A
with Sections 3–4): building `CP_n` directly from `tableauOfClifford C⁻¹` synthesizes `C`. -/
theorem synthesisChannelOfTableau_eq_conj (C : unitaryGroup (Fin n → Bool) ℂ) (hC : IsClifford C)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    let T_inv := tableauOfClifford C⁻¹ (isClifford_inv hC)
    let U := (ancillaHadamard (Fin n) ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *
      stageCP1 n * stageCPnOfTableau T_inv *
      (ancillaHadamard (Fin n) ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
    partialTraceLeft (recoveryChannel (U * (Matrix.single (0, 0) (0, 0) (1 : ℂ) ⊗ₖ ρ) * Uᴴ)) =
      (C : Matrix _ _ ℂ) * ρ * (C : Matrix _ _ ℂ)ᴴ := by
  intro T_inv U
  have hCPn : stageCPnOfTableau T_inv = stageCPn C := by
    simp only [stageCPnOfTableau, stageCPn, seqCtrlPairs, T_inv]
    congr 1
    funext acc i
    rw [invConjZ_eq_invTableau_zRowOp C hC i, invConjX_eq_invTableau_xRowOp C hC i]
  have hU : U = synthesisPreMeasureUnitary C := by
    simp only [U, synthesisPreMeasureUnitary, hCPn]
  rw [hU]
  exact synthesisChannel_eq_conj C ρ

/-! ### Pure-state synthesis, ancilla outcome distribution, and post-measurement state -/

/-- The joint pure state `U_synth(C) (|0^{2n}⟩ ⊗ |ψ⟩)` immediately before computational-basis
measurement of the `2n` ancillas (`X`-basis measurement before the final `H^{⊗ 2n}`). -/
noncomputable def synthesisPreMeasureState (C : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) :
    EuclideanSpace ℂ (AncillaBasis (Fin n) × (Fin n → Bool)) :=
  unitaryEquiv ⟨synthesisPreMeasureUnitary C, synthesisPreMeasureUnitary_mem_unitaryGroup C⟩
    (prodState (ket (0, 0)) ψ)

theorem norm_synthesisPreMeasureState (C : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) :
    ‖synthesisPreMeasureState C ψ‖ = ‖ψ‖ := by
  rw [synthesisPreMeasureState, LinearIsometryEquiv.norm_map, norm_prodState, norm_ket, one_mul]

/-- Exact expansion of the pre-measurement pure state:
`U_synth(C) (|0^{2n}⟩ ⊗ |ψ⟩) = ∑_u α_u(Cᴴ) · |u⟩ ⊗ (P_u C |ψ⟩)`. -/
theorem synthesisPreMeasureState_eq_sum (C : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) :
    synthesisPreMeasureState C ψ =
      ∑ u : AncillaBasis (Fin n),
        pauliCoeff (C : Matrix _ _ ℂ)ᴴ u.1 u.2 •
          prodState (ket u)
            (WithLp.toLp 2 (hermPauliString u.1 u.2 *ᵥ (unitaryEquiv C ψ).ofLp)) := by
  have h1 :
      synthesisPreMeasureState C ψ =
        WithLp.toLp 2
          (filterUnitary (C : Matrix _ _ ℂ)ᴴ *ᵥ
            (prodState (ket (0, 0)) (unitaryEquiv C ψ)).ofLp) := by
    ext ⟨u, y⟩
    simp only [synthesisPreMeasureState, unitaryEquiv_apply,
      synthesisPreMeasureUnitary_eq_filterUnitary_mul, ← Matrix.mulVec_mulVec,
      kronecker_mulVec_prodState, Matrix.one_mulVec]
    congr 1
    funext ⟨a, b⟩
    simp [prodState_apply, unitaryEquiv_apply]
  rw [h1]
  exact filterUnitary_apply_ketZero (C : Matrix _ _ ℂ)ᴴ (unitaryEquiv C ψ)

/-- Conditional state on the data register for ancilla outcome `u` after applying the Pauli
correction `pauliCorrection u`: equals `i^{yCount u} · α_u(Cᴴ) · (C |ψ⟩)`. -/
theorem synthesis_condState_corrected (C : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n)
    (u : AncillaBasis (Fin n)) :
    unitaryEquiv ⟨pauliCorrection u, pauliCorrection_mem_unitaryGroup u⟩
        (condState u (synthesisPreMeasureState C ψ)) =
      (Complex.I ^ yCount u.1 u.2 * pauliCoeff (C : Matrix _ _ ℂ)ᴴ u.1 u.2) •
        unitaryEquiv C ψ := by
  have hcond :
      condState u (synthesisPreMeasureState C ψ) =
        pauliCoeff (C : Matrix _ _ ℂ)ᴴ u.1 u.2 •
          WithLp.toLp 2 (hermPauliString u.1 u.2 *ᵥ (unitaryEquiv C ψ).ofLp) := by
    rw [synthesisPreMeasureState_eq_sum, map_sum, Finset.sum_eq_single u]
    · simp only [map_smul, condState_prodState, ket_apply, ↓reduceIte, one_smul]
    · intro v _ hv
      simp only [map_smul, condState_prodState, ket_apply, hv.symm, ↓reduceIte, zero_smul,
        smul_zero]
    · simp
  rw [hcond, LinearIsometryEquiv.map_smul]
  ext y
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, unitaryEquiv_apply,
    Matrix.mulVec_mulVec, ← Matrix.mul_assoc, pauliCorrection_mul_hermPauliString,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec]
  ring

theorem norm_condState_synthesisPreMeasureState (C : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n)
    (u : AncillaBasis (Fin n)) :
    ‖condState u (synthesisPreMeasureState C ψ)‖ =
      ‖pauliCoeff (C : Matrix _ _ ℂ)ᴴ u.1 u.2‖ * ‖ψ‖ := by
  rw [← LinearIsometryEquiv.norm_map
        (unitaryEquiv ⟨pauliCorrection u, pauliCorrection_mem_unitaryGroup u⟩),
    synthesis_condState_corrected, norm_smul, norm_mul, norm_pow, Complex.norm_I, one_pow,
    one_mul, LinearIsometryEquiv.norm_map]

/-- **Ancilla measurement outcome distribution**: for any unit state `|ψ⟩`, the `X`-basis
measurement outcome `u` occurs with probability `|α_u(Cᴴ)|²`, completely independent of `|ψ⟩`. -/
theorem synthesis_measure_ancilla_prob (C : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n)
    (hψ : ‖ψ‖ = 1) (u : AncillaBasis (Fin n)) :
    (Cslib.Quantum.measure (synthesisPreMeasureState C ψ)
        ((norm_synthesisPreMeasureState C ψ).trans hψ)).map Prod.fst u =
      ENNReal.ofReal (‖pauliCoeff (C : Matrix _ _ ℂ)ᴴ u.1 u.2‖ ^ 2) := by
  rw [measure_map_fst_apply _ ((norm_synthesisPreMeasureState C ψ).trans hψ),
    norm_condState_synthesisPreMeasureState, hψ, mul_one]

/-- **Main Clifford Synthesis Theorem (pure-state post-measurement form)** (`main.tex:144`):
for any unit state `|ψ⟩` and every positive-probability ancilla outcome `u` (`α_u(Cᴴ) ≠ 0`),
the Pauli-corrected post-measurement state equals `C |ψ⟩` up to a unit-modulus global phase `ω`,
and its pure-state density matrix equals `pureState (C |ψ⟩)` identically. -/
theorem synthesis_postMeasure_corrected (C : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n)
    (hψ : ‖ψ‖ = 1) (u : AncillaBasis (Fin n))
    (hu : pauliCoeff (C : Matrix _ _ ℂ)ᴴ u.1 u.2 ≠ 0) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      unitaryEquiv ⟨pauliCorrection u, pauliCorrection_mem_unitaryGroup u⟩
          (postMeasure u (synthesisPreMeasureState C ψ)) = ω • unitaryEquiv C ψ ∧
      pureState
          (unitaryEquiv ⟨pauliCorrection u, pauliCorrection_mem_unitaryGroup u⟩
            (postMeasure u (synthesisPreMeasureState C ψ))) =
        pureState (unitaryEquiv C ψ) := by
  let α := pauliCoeff (C : Matrix _ _ ℂ)ᴴ u.1 u.2
  let ω : ℂ := ((‖α‖⁻¹ : ℝ) : ℂ) * (Complex.I ^ yCount u.1 u.2 * α)
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hu
  have hω_norm : ‖ω‖ = 1 := by
    simp only [ω, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (le_of_lt hα_pos)), norm_pow, Complex.norm_I, one_pow,
      one_mul]
    exact inv_mul_cancel₀ (ne_of_gt hα_pos)
  have hstate :
      unitaryEquiv ⟨pauliCorrection u, pauliCorrection_mem_unitaryGroup u⟩
          (postMeasure u (synthesisPreMeasureState C ψ)) = ω • unitaryEquiv C ψ := by
    rw [postMeasure_def, LinearIsometryEquiv.map_smul, synthesis_condState_corrected,
      norm_condState_synthesisPreMeasureState, hψ, mul_one, smul_smul]
  refine ⟨ω, hω_norm, hstate, ?_⟩
  rw [hstate]
  ext y w
  simp only [pureState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, star_mul']
  have hω_mul : ω * star ω = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm]
    norm_num
  linear_combination (unitaryEquiv C ψ).ofLp y * star ((unitaryEquiv C ψ).ofLp w) * hω_mul

end SynthesisConstruction

end Papers.arxiv_2511_19732
