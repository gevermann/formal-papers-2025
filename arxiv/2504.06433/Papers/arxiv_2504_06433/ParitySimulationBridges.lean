module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Padé, Stephen Fenner, Daniel Grier,
   Thomas Thierauf, "Tight bounds on depth-2 QAC-circuits computing parity", arXiv:2504.06433
   (v1), https://arxiv.org/abs/2504.06433. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06433.QubitRegisters
public import Papers.arxiv_2504_06433.CircuitLayers
public import Papers.arxiv_2504_06433.QuantumCircuits
public import Papers.arxiv_2504_06433.TargetProjectionBridges

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Basic

/-!
# Clean Simulation Bridges Between Fanout, Parity Gates, and Parity Computation

Formalizes the Section 2.2 clean-simulation bridges for `QACCircuit`:
- `cleanlySimulates_parityGate_implies_computes`: cleanly simulating the $k$-input parity gate
  $\oplus_k$ implies `Computes parityBool` (and hence `WeaklyComputes parityBool`).
- `cleanlySimulates_fanoutGate_iff_parityGate`: Hadamard conjugation equivalence between clean
  simulation of the $k$-target fanout gate $F_k$ and clean simulation of $\oplus_k$ at the same
  depth $d$.

## Source correspondence

- `main.tex` (`arXiv:2504.06433v1`): Section 2.2 (lines 351–353,
  line 404).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2504_06433

private def reindexQACCircuit {d r₁ r₂ : ℕ} (e : Fin r₁ ≃ Fin r₂) (C : QACCircuit d r₁) :
    QACCircuit d r₂ where
  singleLayers ℓ j := C.singleLayers ℓ (e.symm j)
  czLayers ℓ :=
    { gates := (C.czLayers ℓ).gates.map (Equiv.finsetCongr e).toEmbedding
      disjoint := by
        intro S₁ hS₁ S₂ hS₂ hne
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hS₁) with ⟨T₁, hT₁, rfl⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hS₂) with ⟨T₂, hT₂, rfl⟩
        have hTne : T₁ ≠ T₂ := fun h ↦ hne (congrArg (Equiv.finsetCongr e) h)
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        simp only [Equiv.finsetCongr_apply, Finset.mem_map, Equiv.coe_toEmbedding] at hy₁ hy₂
        rcases hy₁ with ⟨x₁, hx₁, rfl⟩
        rcases hy₂ with ⟨x₂, hx₂, hx⟩
        exact Finset.disjoint_left.mp ((C.czLayers ℓ).disjoint hT₁ hT₂ hTne)
          hx₁ (e.injective hx ▸ hx₂)
      nonempty := fun S hS ↦ by
        rcases Finset.mem_map.mp hS with ⟨T, hT, rfl⟩
        rcases (C.czLayers ℓ).nonempty T hT with ⟨q, hq⟩
        refine ⟨e q, ?_⟩
        change e q ∈ T.map e.toEmbedding
        exact Finset.mem_map.mpr ⟨q, hq, rfl⟩ }

private lemma reindexQACCircuit_singleLayer {d r₁ r₂ : ℕ} (e : Fin r₁ ≃ Fin r₂)
    (C : QACCircuit d r₁) (ℓ : Fin (d + 1)) (φ : QuantumInformation.QubitSpace r₁) :
    singleQubitLayerOp ((reindexQACCircuit e C).singleLayers ℓ) (bitstringIso e φ) =
      bitstringIso e (singleQubitLayerOp (C.singleLayers ℓ) φ) := by
  have hsub : ∀ S : Finset (Fin r₁),
      singleQubitLayerSubsetOp ((reindexQACCircuit e C).singleLayers ℓ) (S.map e.toEmbedding)
          (bitstringIso e φ) =
        bitstringIso e (singleQubitLayerSubsetOp (C.singleLayers ℓ) S φ) := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | insert j S hj ih =>
        rw [Finset.map_insert, singleQubitLayerSubsetOp_insert _ (by simpa using hj),
          singleQubitLayerSubsetOp_insert _ hj, LinearMap.comp_apply, LinearMap.comp_apply, ih]
        ext z
        simp_rw [singleQubitOp_apply, bitstringIso_apply]
        dsimp [reindexQACCircuit]
        rw [Equiv.symm_apply_apply]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        congr 1
        refine congrArg (singleQubitLayerSubsetOp (C.singleLayers ℓ) S φ).ofLp (funext fun i ↦ ?_)
        by_cases hij : i = j
        · subst hij; simp
        · simp [Function.update_of_ne hij, Function.update_of_ne (fun h ↦ hij (e.injective h))]
  have hmap : (Finset.univ : Finset (Fin r₁)).map e.toEmbedding = Finset.univ := by
    ext k
    rw [Finset.mem_map]
    exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ⟨e.symm k, Finset.mem_univ _, e.apply_symm_apply k⟩⟩
  change singleQubitLayerSubsetOp ((reindexQACCircuit e C).singleLayers ℓ) Finset.univ
      (bitstringIso e φ) =
    bitstringIso e (singleQubitLayerSubsetOp (C.singleLayers ℓ) Finset.univ φ)
  rw [← hmap]
  exact hsub Finset.univ

private lemma reindexQACCircuit_qacEval {d r₁ r₂ : ℕ} (e : Fin r₁ ≃ Fin r₂)
    (C : QACCircuit d r₁) (ψ : QuantumInformation.QubitSpace r₁) (y : Fin r₂ → Bool) :
    ((reindexQACCircuit e C).qacEval (bitstringIso e ψ)).ofLp y =
      (C.qacEval ψ).ofLp (fun i ↦ y (e i)) := by
  have hiso : ∀ {d'} (C' : QACCircuit d' r₁) (φ : QuantumInformation.QubitSpace r₁),
      (reindexQACCircuit e C').qacEval (bitstringIso e φ) = bitstringIso e (C'.qacEval φ) := by
    intro d'
    induction d' with
    | zero =>
        intro C' φ
        rw [QACCircuit.qacEval_zero, QACCircuit.qacEval_zero]
        exact reindexQACCircuit_singleLayer e C' 0 φ
    | succ d' ih =>
        intro C' φ
        rw [QACCircuit.qacEval_succ, QACCircuit.qacEval_succ, LinearMap.comp_apply,
          LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          reindexQACCircuit_singleLayer e C' 0 φ]
        have hcz : ((reindexQACCircuit e C').czLayers 0).op
            (bitstringIso e (singleQubitLayerOp (C'.singleLayers 0) φ)) =
            bitstringIso e ((C'.czLayers 0).op (singleQubitLayerOp (C'.singleLayers 0) φ)) := by
          let ψ' := singleQubitLayerOp (C'.singleLayers 0) φ
          have hgen : ∀ (G : Finset (Finset (Fin r₁))) h1 h2
              (ξ : QuantumInformation.QubitSpace r₁),
              (G.map (Equiv.finsetCongr e).toEmbedding).noncommProd
                  (fun S ↦ cPhaseGate (-1) S) h1 (bitstringIso e ξ) =
                bitstringIso e (G.noncommProd (fun T ↦ cPhaseGate (-1) T) h2 ξ) := by
            intro G h1 h2 ξ
            induction G using Finset.induction with
            | empty => simp
            | insert T G hT ihG =>
                have hTmap : (Equiv.finsetCongr e) T ∉
                    G.map (Equiv.finsetCongr e).toEmbedding := by
                  intro hm
                  rcases Finset.mem_map.mp hm with ⟨U, hUG, hU⟩
                  exact hT (((Equiv.finsetCongr e).injective hU) ▸ hUG)
                have hm : ((insert T G).map (Equiv.finsetCongr e).toEmbedding).noncommProd
                    (fun S ↦ cPhaseGate (-1) S) h1 =
                    (insert ((Equiv.finsetCongr e) T)
                      (G.map (Equiv.finsetCongr e).toEmbedding)).noncommProd
                      (fun S ↦ cPhaseGate (-1) S)
                      (by simpa [Finset.map_insert] using h1) := by
                  refine Finset.noncommProd_congr (Finset.map_insert _ _ _) (fun _ _ ↦ rfl) _
                rw [hm, Finset.noncommProd_insert_of_notMem _ _ _ _ hTmap,
                  Finset.noncommProd_insert_of_notMem _ _ _ _ hT]
                change cPhaseGate (-1) (e.finsetCongr T)
                    ((G.map (Equiv.finsetCongr e).toEmbedding).noncommProd
                      (fun S ↦ cPhaseGate (-1) S) _ (bitstringIso e ξ)) =
                  bitstringIso e (cPhaseGate (-1) T
                    (G.noncommProd (fun T ↦ cPhaseGate (-1) T) _ ξ))
                rw [ihG
                  (fun S₁ _ S₂ _ _ ↦ cPhaseGate_comm (-1) (-1) S₁ S₂)
                  (fun T₁ _ T₂ _ _ ↦ cPhaseGate_comm (-1) (-1) T₁ T₂)]
                ext z
                rw [cPhaseGate_apply, bitstringIso_apply e _ z, bitstringIso_apply e _ _,
                  cPhaseGate_apply]
                have hiff : (∀ j ∈ e.finsetCongr T, z j = true) ↔ ∀ j ∈ T, z (e j) = true := by
                  simp only [Equiv.finsetCongr_apply, Finset.mem_map, Equiv.coe_toEmbedding]
                  constructor
                  · intro h j hj
                    exact h (e j) ⟨j, hj, rfl⟩
                  · rintro h k ⟨j, hj, rfl⟩
                    exact h j hj
                split_ifs with h1' h2' h2'
                · ring
                · exact absurd (hiff.mp h1') h2'
                · exact absurd (hiff.mpr h2') h1'
                · ring
          exact hgen (C'.czLayers 0).gates
            (fun S₁ _ S₂ _ _ ↦ cPhaseGate_comm (-1) (-1) S₁ S₂)
            (fun T₁ _ T₂ _ _ ↦ cPhaseGate_comm (-1) (-1) T₁ T₂) ψ'
        have htail : (reindexQACCircuit e C').tail = reindexQACCircuit e C'.tail := rfl
        rw [hcz, htail, ih C'.tail]
  rw [hiso C ψ, bitstringIso_apply e _ y]

/-- Clean simulation of the $k$-input parity gate $\oplus_k$ implies `Computes parityBool` (after
associating $(k + 1) + m$ to $1 + k + m$). -/
theorem cleanlySimulates_parityGate_implies_computes {d k m : ℕ}
    {C : QACCircuit d ((k + 1) + m)} (hC : CleanlySimulates C (parityGate k)) :
    ∃ C' : QACCircuit d (1 + k + m), Computes C' parityBool := by
  let e : Fin ((k + 1) + m) ≃ Fin (1 + k + m) := finCongr (by omega)
  let C' : QACCircuit d (1 + k + m) := reindexQACCircuit e C
  refine ⟨C', QuantumInformation.isNormalizedState_ket _, fun x ↦ ?_⟩
  let x' : Fin (k + 1) → Bool := Fin.cons false x
  have hsim := hC x'
  let ψInit : QuantumInformation.QubitSpace ((k + 1) + m) :=
    QuantumInformation.ket (Fin.append x' (fun _ : Fin m ↦ false))
  have he0 : e (Fin.castAdd m (0 : Fin (k + 1))) = (0 : Fin (1 + k + m)) := Fin.ext rfl
  have hei : ∀ i : Fin k, e (Fin.castAdd m i.succ) = ⟨1 + i.1, by omega⟩ :=
    fun i ↦ Fin.ext (by dsimp [e]; omega)
  have hej : ∀ j : Fin m, e (Fin.natAdd (k + 1) j) = ⟨1 + k + j.1, by omega⟩ :=
    fun j ↦ Fin.ext (by dsimp [e]; omega)
  have hcast : bitstringIso e ψInit =
      circuitInitState false (QuantumInformation.ket x)
        (QuantumInformation.ket (fun _ ↦ false)) := by
    ext z
    rw [bitstringIso_apply, circuitInitState_apply, QuantumInformation.ket_apply,
      QuantumInformation.ket_apply, QuantumInformation.ket_apply]
    have hiff : (fun p : Fin ((k + 1) + m) ↦ z (e p)) = Fin.append x' (fun _ ↦ false) ↔
        z 0 = false ∧ (fun i : Fin k ↦ z ⟨1 + i.1, by omega⟩) = x ∧
        (fun j : Fin m ↦ z ⟨1 + k + j.1, by omega⟩) = fun _ ↦ false := by
      constructor
      · intro h
        refine ⟨?_, ?_, ?_⟩
        · have h0 := congrFun h (Fin.castAdd m 0)
          rw [he0, Fin.append_left] at h0
          simpa [x'] using h0
        · ext i
          have hi := congrFun h (Fin.castAdd m i.succ)
          rw [hei i, Fin.append_left] at hi
          simpa [x'] using hi
        · ext j
          have hj := congrFun h (Fin.natAdd (k + 1) j)
          rw [hej j, Fin.append_right] at hj
          exact hj
      · rintro ⟨h0, hx, ha⟩
        ext p
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) p
        · rw [Fin.append_left]
          refine Fin.cases ?_ (fun i' ↦ ?_) i
          · rw [he0]; simpa [x'] using h0
          · rw [hei i']; simpa [x'] using congrFun hx i'
        · rw [Fin.append_right, hej j]; exact congrFun ha j
    by_cases hz0 : z 0 = false <;>
      by_cases hzx : (fun i : Fin k ↦ z ⟨1 + i.1, by omega⟩) = x <;>
      by_cases hza : (fun j : Fin m ↦ z ⟨1 + k + j.1, by omega⟩) = fun _ ↦ false
    · rw [ite_eq_left (hiff.mpr ⟨hz0, hzx, hza⟩), ite_eq_left hz0, ite_eq_left hzx,
        ite_eq_left hza]
      ring
    · rw [ite_eq_right (fun h ↦ hza (hiff.mp h).2.2), ite_eq_right hza]; ring
    · rw [ite_eq_right (fun h ↦ hzx (hiff.mp h).2.1), ite_eq_right hzx]; ring
    · rw [ite_eq_right (fun h ↦ hza (hiff.mp h).2.2), ite_eq_right hza]; ring
    · rw [ite_eq_right (fun h ↦ hz0 (hiff.mp h).1), ite_eq_right hz0]; ring
    · rw [ite_eq_right (fun h ↦ hz0 (hiff.mp h).1), ite_eq_right hz0]; ring
    · rw [ite_eq_right (fun h ↦ hz0 (hiff.mp h).1), ite_eq_right hz0]; ring
    · rw [ite_eq_right (fun h ↦ hz0 (hiff.mp h).1), ite_eq_right hz0]; ring
  let φ : SubQubitSpace (Finset.univ.erase (0 : Fin (1 + k + m))) :=
    WithLp.toLp 2 fun y : (Finset.univ.erase (0 : Fin (1 + k + m)) : Finset _) → Bool ↦
      (appendAncillaZeros (parityGate k (QuantumInformation.ket x'))).ofLp
        (fun i ↦ if hi : e i = 0 then parityBool x
          else y ⟨e i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩)
  refine ⟨φ, ?_⟩
  ext z
  change (C'.qacEval (circuitInitState false (QuantumInformation.ket x)
    (QuantumInformation.ket (fun _ ↦ false)))).ofLp z =
    (subKet ({0} : Finset (Fin (1 + k + m))) (fun _ ↦ parityBool x)).ofLp (fun i ↦ z i.1) *
      φ.ofLp (fun j ↦ z j.1)
  rw [← hcast, reindexQACCircuit_qacEval e C ψInit z, hsim, subKet_apply]
  have hparx : parityBool x = bitParity x' := by
    rw [parityBool_def, bitParity_cons, Bool.false_xor]
  by_cases hz0 : z 0 = parityBool x
  · have hsub : (fun i : ({0} : Finset (Fin (1 + k + m))) ↦ z i.1) = fun _ ↦ parityBool x :=
      funext fun ⟨i, hi⟩ ↦ (Finset.mem_singleton.mp hi) ▸ hz0
    rw [ite_eq_left hsub, one_mul]
    dsimp only [φ]
    refine congrArg (appendAncillaZeros (parityGate k (QuantumInformation.ket x'))).ofLp
      (funext fun i ↦ ?_)
    by_cases hi : e i = 0
    · rw [dite_eq_left hi, hi, hz0]
    · rw [dite_eq_right hi]
  · have hne : (fun i : ({0} : Finset (Fin (1 + k + m))) ↦ z i.1) ≠ fun _ ↦ parityBool x :=
      fun h ↦ hz0 (congrFun h ⟨0, Finset.mem_singleton_self 0⟩)
    rw [ite_eq_right hne, zero_mul, appendAncillaZeros_apply]
    split_ifs with ha
    · rw [parityGate_apply, QuantumInformation.ket_apply]
      have hne0 : (fun j ↦ if j = 0 then bitParity (fun i ↦ z (e (Fin.castAdd m i)))
          else z (e (Fin.castAdd m j))) ≠ x' := by
        intro h
        have h0 := congrFun h 0
        have he0' : e (Fin.castAdd m 0) = 0 := Fin.ext rfl
        have hx'0 : x' 0 = false := rfl
        have htail : ∀ j : Fin k, z (e (Fin.castAdd m j.succ)) = x j := fun j ↦ by
          have hj := congrFun h j.succ
          simpa [x'] using hj
        have hpar_eq : bitParity (fun i ↦ z (e (Fin.castAdd m i))) = xor (z 0) (parityBool x) := by
          have hfun : (fun i : Fin (k + 1) ↦ z (e (Fin.castAdd m i))) = Fin.cons (z 0) x := by
            ext i
            refine Fin.cases ?_ (fun j ↦ ?_) i
            · simp [he0']
            · simpa using htail j
          rw [hfun, bitParity_cons, parityBool_def]
        simp only [↓reduceIte, hpar_eq, hx'0] at h0
        cases hz0_val : z 0 <;> cases hpx : parityBool x <;> simp_all
      rw [ite_eq_right hne0]
    · rfl

private def precomposeSingleLayer {d r : ℕ} (U₀ : SingleQubitLayer r) :
    QACCircuit d r → QACCircuit d r :=
  match d with
  | 0 => fun C ↦
      { singleLayers := fun _ j ↦ (C.singleLayers 0 j).gateComp (U₀ j)
        czLayers := C.czLayers }
  | _ + 1 => fun C ↦
      { singleLayers := fun i j ↦
          if i = 0 then (C.singleLayers 0 j).gateComp (U₀ j) else C.singleLayers i j
        czLayers := C.czLayers }

private def postcomposeSingleLayer {d r : ℕ} (U₁ : SingleQubitLayer r) :
    QACCircuit d r → QACCircuit d r :=
  match d with
  | 0 => fun C ↦
      { singleLayers := fun _ j ↦ (U₁ j).gateComp (C.singleLayers 0 j)
        czLayers := C.czLayers }
  | d + 1 => fun C ↦
      { singleLayers := fun i j ↦
          if i = ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ then
            (U₁ j).gateComp (C.singleLayers i j)
          else C.singleLayers i j
        czLayers := C.czLayers }

private lemma singleQubitLayerOp_gateComp {r : ℕ} (A B : SingleQubitLayer r) :
    singleQubitLayerOp (fun j ↦ (A j).gateComp (B j)) =
      singleQubitLayerOp A ∘ₗ singleQubitLayerOp B := by
  have hsub : ∀ S : Finset (Fin r),
      singleQubitLayerSubsetOp (fun j ↦ (A j).gateComp (B j)) S =
        singleQubitLayerSubsetOp A S ∘ₗ singleQubitLayerSubsetOp B S := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | insert j S hj ih =>
        have hcomm : singleQubitOp j (B j) ∘ₗ singleQubitLayerSubsetOp A S =
            singleQubitLayerSubsetOp A S ∘ₗ singleQubitOp j (B j) :=
          (singleQubitLayerSubsetOp_comm_singleQubitOp A hj (B j)).symm
        rw [singleQubitLayerSubsetOp_insert _ hj, singleQubitLayerSubsetOp_insert A hj,
          singleQubitLayerSubsetOp_insert B hj, ih, ← singleQubitOp_comp]
        calc
          (singleQubitOp j (A j) ∘ₗ singleQubitOp j (B j)) ∘ₗ
              (singleQubitLayerSubsetOp A S ∘ₗ singleQubitLayerSubsetOp B S)
              = singleQubitOp j (A j) ∘ₗ (singleQubitOp j (B j) ∘ₗ
                  singleQubitLayerSubsetOp A S) ∘ₗ singleQubitLayerSubsetOp B S := by
                simp only [LinearMap.comp_assoc]
          _ = singleQubitOp j (A j) ∘ₗ (singleQubitLayerSubsetOp A S ∘ₗ
                  singleQubitOp j (B j)) ∘ₗ singleQubitLayerSubsetOp B S := by
                rw [hcomm]
          _ = (singleQubitOp j (A j) ∘ₗ singleQubitLayerSubsetOp A S) ∘ₗ
                (singleQubitOp j (B j) ∘ₗ singleQubitLayerSubsetOp B S) := by
                simp only [LinearMap.comp_assoc]
  exact hsub Finset.univ

private lemma precomposeSingleLayer_qacEval :
    ∀ {d r : ℕ} (U₀ : SingleQubitLayer r) (C : QACCircuit d r),
      (precomposeSingleLayer U₀ C).qacEval = C.qacEval ∘ₗ singleQubitLayerOp U₀
  | 0, _, U₀, C => by
      rw [QACCircuit.qacEval_zero, QACCircuit.qacEval_zero]
      exact singleQubitLayerOp_gateComp (C.singleLayers 0) U₀
  | _ + 1, _, U₀, C => by
      rw [QACCircuit.qacEval_succ, QACCircuit.qacEval_succ]
      have htail : (precomposeSingleLayer U₀ C).tail = C.tail := by
        refine QACCircuit.ext (funext fun i ↦ funext fun j ↦ ?_) (funext fun _ ↦ rfl)
        simp [precomposeSingleLayer]
      have hcz : (precomposeSingleLayer U₀ C).czLayers 0 = C.czLayers 0 := rfl
      have h0 : (precomposeSingleLayer U₀ C).singleLayers 0 =
          fun j ↦ (C.singleLayers 0 j).gateComp (U₀ j) := rfl
      rw [htail, hcz, h0, singleQubitLayerOp_gateComp]
      simp only [LinearMap.comp_assoc]

private lemma postcomposeSingleLayer_qacEval :
    ∀ {d r : ℕ} (U₁ : SingleQubitLayer r) (C : QACCircuit d r),
      (postcomposeSingleLayer U₁ C).qacEval = singleQubitLayerOp U₁ ∘ₗ C.qacEval
  | 0, _, U₁, C => by
      rw [QACCircuit.qacEval_zero, QACCircuit.qacEval_zero]
      exact singleQubitLayerOp_gateComp U₁ (C.singleLayers 0)
  | d + 1, _, U₁, C => by
      rw [QACCircuit.qacEval_succ, QACCircuit.qacEval_succ]
      have htail : (postcomposeSingleLayer U₁ C).tail = postcomposeSingleLayer U₁ C.tail := by
        cases d with
        | zero =>
            refine QACCircuit.ext (funext fun i ↦ funext fun j ↦ ?_) (funext fun _ ↦ rfl)
            have hi : i = 0 := Fin.eq_zero i
            subst hi
            rfl
        | succ d' =>
            refine QACCircuit.ext (funext fun i ↦ funext fun j ↦ ?_) (funext fun _ ↦ rfl)
            simp [postcomposeSingleLayer, Fin.ext_iff]
      have hcz : (postcomposeSingleLayer U₁ C).czLayers 0 = C.czLayers 0 := rfl
      have h0 : (postcomposeSingleLayer U₁ C).singleLayers 0 = C.singleLayers 0 := by
        ext j
        have hne : (0 : Fin (d + 2)) ≠ ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
        simp [postcomposeSingleLayer, hne]
      rw [htail, hcz, h0, postcomposeSingleLayer_qacEval U₁ C.tail]
      simp only [LinearMap.comp_assoc]

private lemma appendAncillaZeros_eq_ketTensorUniv {k m : ℕ}
    (Sin : Finset (Fin ((k + 1) + m))) (hSin : Sin = Finset.univ.filter (fun p ↦ p.1 < k + 1))
    (ein : Sin ≃ Fin (k + 1))
    (hein : ∀ i : Fin (k + 1), (ein.symm i).1 = Fin.castAdd m i)
    (ψ : QuantumInformation.QubitSpace (k + 1)) :
    appendAncillaZeros (m := m) ψ =
      ketTensorUniv disjoint_sdiff_self_right
        (Finset.union_sdiff_of_subset (Finset.subset_univ Sin))
        ((bitstringIso ein).symm ψ) (subKet (Finset.univ \ Sin) (fun _ ↦ false)) := by
  ext z
  rw [ketTensorUniv_apply, appendAncillaZeros_apply, bitstringIso_symm_apply ein ψ _, subKet_apply]
  have hiff : (∀ j : Fin m, z (Fin.natAdd (k + 1) j) = false) ↔
      (fun j : (Finset.univ \ Sin : Finset (Fin ((k + 1) + m))) ↦ z j.1) = fun _ ↦ false := by
    constructor
    · intro h
      ext ⟨p, hp⟩
      have hge : k + 1 ≤ p.1 := by
        have hp' := (Finset.mem_sdiff.mp hp).2
        rw [hSin] at hp'
        simpa using hp'
      have hpeq : p = Fin.natAdd (k + 1) ⟨p.1 - (k + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      have h' := h ⟨p.1 - (k + 1), by omega⟩
      rwa [← hpeq] at h'
    · intro h j
      have hjmem : Fin.natAdd (k + 1) j ∈ Finset.univ \ Sin := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hSin, Finset.mem_filter, not_and_or]
        right
        dsimp
        omega
      exact congrFun h ⟨Fin.natAdd (k + 1) j, hjmem⟩
  have hsub : (fun i : Fin (k + 1) ↦ z (ein.symm i).1) =
      fun i : Fin (k + 1) ↦ z (Fin.castAdd m i) :=
    funext fun i ↦ by rw [hein i]
  by_cases h1 : ∀ j : Fin m, z (Fin.natAdd (k + 1) j) = false
  · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1), hsub, mul_one]
  · have h2 : (fun j : (Finset.univ \ Sin : Finset (Fin ((k + 1) + m))) ↦ z j.1) ≠
        fun _ ↦ false := fun h ↦ h1 (hiff.mpr h)
    rw [ite_eq_right h1, ite_eq_right h2, mul_zero]

private lemma hadamardLayer_appendAncilla {k m : ℕ}
    (HL : SingleQubitLayer ((k + 1) + m))
    (hHL_in : ∀ i : Fin (k + 1), HL (Fin.castAdd m i) = SingleQubitGate.gateHadamard)
    (hHL_anc : ∀ j : Fin m, HL (Fin.natAdd (k + 1) j) = SingleQubitGate.gateId)
    (ψ : QuantumInformation.QubitSpace (k + 1)) :
    singleQubitLayerOp HL (appendAncillaZeros ψ) =
      appendAncillaZeros (singleQubitLayerOp (fun _ ↦ SingleQubitGate.gateHadamard) ψ) := by
  let Sin : Finset (Fin ((k + 1) + m)) := Finset.univ.filter (fun p ↦ p.1 < k + 1)
  let Sanc : Finset (Fin ((k + 1) + m)) := Finset.univ \ Sin
  let ein : Sin ≃ Fin (k + 1) :=
    { toFun := fun p ↦ ⟨p.1.1, (Finset.mem_filter.mp p.2).2⟩
      invFun := fun i ↦ ⟨Fin.castAdd m i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Fin.ext rfl }
  have hein : ∀ i : Fin (k + 1), (ein.symm i).1 = Fin.castAdd m i := fun _ ↦ rfl
  let ψin : SubQubitSpace Sin := (bitstringIso ein).symm ψ
  let ψanc : SubQubitSpace Sanc := subKet Sanc (fun _ ↦ false)
  let Hfull := singleQubitLayerOp (fun _ : Fin (k + 1) ↦ SingleQubitGate.gateHadamard)
  rw [appendAncillaZeros_eq_ketTensorUniv Sin rfl ein hein ψ,
    appendAncillaZeros_eq_ketTensorUniv Sin rfl ein hein (Hfull ψ),
    singleQubitLayerOp_ketTensorUniv disjoint_sdiff_self_right
      (Finset.union_sdiff_of_subset (Finset.subset_univ Sin)) HL ψin ψanc]
  have hL :
      subSingleQubitLayerOp (fun i : Sin ↦ HL i.1) ψin = (bitstringIso ein).symm (Hfull ψ) := by
    have hin_eq : (fun p : Sin ↦ HL p.1) = fun _ ↦ SingleQubitGate.gateHadamard := by
      ext ⟨p, hp⟩
      have hp' : p = Fin.castAdd m ⟨p.1, (Finset.mem_filter.mp hp).2⟩ := Fin.ext rfl
      have hval : HL p = SingleQubitGate.gateHadamard := by
        rw [hp']
        exact hHL_in ⟨p.1, (Finset.mem_filter.mp hp).2⟩
      exact congrArg (fun g : SingleQubitGate ↦ g.mat _ _) hval
    rw [hin_eq]
    have hsub : ∀ S : Finset Sin,
        subSingleQubitLayerSubsetOp (fun _ : Sin ↦ SingleQubitGate.gateHadamard) S
            ((bitstringIso ein).symm ψ) =
          (bitstringIso ein).symm (singleQubitLayerSubsetOp
            (fun _ : Fin (k + 1) ↦ SingleQubitGate.gateHadamard)
            (S.map ein.toEmbedding) ψ) := by
      intro S
      induction S using Finset.induction with
      | empty => simp
      | insert p S hp ih =>
          rw [Finset.map_insert, subSingleQubitLayerSubsetOp_insert _ hp,
            singleQubitLayerSubsetOp_insert _ (by simpa using hp),
            LinearMap.comp_apply, LinearMap.comp_apply, ih]
          ext y
          simp_rw [subSingleQubitOp_apply, bitstringIso_symm_apply, singleQubitOp_apply]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          congr 1
          refine congrArg (singleQubitLayerSubsetOp
            (fun _ : Fin (k + 1) ↦ SingleQubitGate.gateHadamard)
            (S.map ein.toEmbedding) ψ).ofLp (funext fun i ↦ ?_)
          by_cases hie : i = ein p
          · subst hie; simp
          · have hne' : ein.symm i ≠ p := fun h ↦
              hie (by simpa [ein.apply_symm_apply] using congrArg ein h)
            simp [Function.update_of_ne hie, Function.update_of_ne hne']
    have hmap : (Finset.univ : Finset Sin).map ein.toEmbedding = Finset.univ := by
      ext i
      rw [Finset.mem_map]
      exact ⟨fun _ ↦ Finset.mem_univ _,
        fun _ ↦ ⟨ein.symm i, Finset.mem_univ _, ein.apply_symm_apply i⟩⟩
    change subSingleQubitLayerSubsetOp (fun _ : Sin ↦ SingleQubitGate.gateHadamard) Finset.univ
        ((bitstringIso ein).symm ψ) =
      (bitstringIso ein).symm
        (singleQubitLayerSubsetOp (fun _ : Fin (k + 1) ↦ SingleQubitGate.gateHadamard)
          Finset.univ ψ)
    rw [← hmap]
    exact hsub Finset.univ
  have hR : subSingleQubitLayerOp (fun j : Sanc ↦ HL j.1) ψanc = ψanc := by
    have hanc_eq : (fun p : Sanc ↦ HL p.1) = fun _ ↦ SingleQubitGate.gateId := by
      ext ⟨p, hp⟩
      have hge : k + 1 ≤ p.1 := by
        have := (Finset.mem_sdiff.mp hp).2
        simpa [Sin] using this
      have hpeq : p = Fin.natAdd (k + 1) ⟨p.1 - (k + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      have hval : HL p = SingleQubitGate.gateId := by
        rw [hpeq]
        exact hHL_anc ⟨p.1 - (k + 1), by omega⟩
      exact congrArg (fun g : SingleQubitGate ↦ g.mat _ _) hval
    rw [hanc_eq]
    have hid : ∀ S : Finset Sanc,
        subSingleQubitLayerSubsetOp (fun _ : Sanc ↦ SingleQubitGate.gateId) S = LinearMap.id := by
      intro S
      induction S using Finset.induction with
      | empty => simp
      | insert p S hp ih =>
          rw [subSingleQubitLayerSubsetOp_insert _ hp, subSingleQubitOp_gateId, LinearMap.id_comp,
            ih]
    exact DFunLike.congr_fun (hid Finset.univ) ψanc
  rw [hL, hR]

/-- Hadamard conjugation equivalence between clean simulation of $F_k$ (`fanoutGate k`) and
$\oplus_k$ (`parityGate k`) at the same circuit depth. -/
theorem cleanlySimulates_fanoutGate_iff_parityGate {d k m : ℕ} :
    (∃ C : QACCircuit d ((k + 1) + m), CleanlySimulates C (fanoutGate k)) ↔
      ∃ C' : QACCircuit d ((k + 1) + m), CleanlySimulates C' (parityGate k) := by
  let HL : SingleQubitLayer ((k + 1) + m) :=
    fun p ↦ if p.1 < k + 1 then SingleQubitGate.gateHadamard else SingleQubitGate.gateId
  have hHL_in : ∀ i : Fin (k + 1), HL (Fin.castAdd m i) = SingleQubitGate.gateHadamard :=
    fun i ↦ ite_eq_left i.2
  have hHL_anc : ∀ j : Fin m, HL (Fin.natAdd (k + 1) j) = SingleQubitGate.gateId := fun j ↦ by
    have hn : ¬ (Fin.natAdd (k + 1) j).1 < k + 1 := by dsimp; omega
    exact ite_eq_right hn
  let Hfull := singleQubitLayerOp (fun _ : Fin (k + 1) ↦ SingleQubitGate.gateHadamard)
  have hHsq : Hfull ∘ₗ Hfull = LinearMap.id := by
    rw [← singleQubitLayerOp_gateComp]
    simp only [SingleQubitGate.gateHadamard_gateComp_self]
    have hid : ∀ S : Finset (Fin (k + 1)),
        singleQubitLayerSubsetOp (fun _ : Fin (k + 1) ↦ SingleQubitGate.gateId) S =
          LinearMap.id := by
      intro S
      induction S using Finset.induction with
      | empty => simp
      | insert j S hj ih =>
          rw [singleQubitLayerSubsetOp_insert _ hj, singleQubitOp_gateId, LinearMap.id_comp, ih]
    exact hid Finset.univ
  have hket_app : ∀ x : Fin (k + 1) → Bool,
      QuantumInformation.ket (Fin.append x (fun _ : Fin m ↦ false)) =
        appendAncillaZeros (QuantumInformation.ket x) := fun x ↦ (appendAncillaZeros_ket x).symm
  have hstep : ∀ (G₁ G₂ : QuantumInformation.QubitSpace (k + 1) →ₗ[ℂ]
      QuantumInformation.QubitSpace (k + 1)),
      G₂ = Hfull ∘ₗ G₁ ∘ₗ Hfull →
      (∃ C : QACCircuit d ((k + 1) + m), CleanlySimulates C G₁) →
      ∃ C' : QACCircuit d ((k + 1) + m), CleanlySimulates C' G₂ := by
    rintro G₁ G₂ hG ⟨C, hC⟩
    refine ⟨postcomposeSingleLayer HL (precomposeSingleLayer HL C), fun x ↦ ?_⟩
    rw [postcomposeSingleLayer_qacEval, precomposeSingleLayer_qacEval, LinearMap.comp_apply,
      LinearMap.comp_apply, hket_app x,
      hadamardLayer_appendAncilla HL hHL_in hHL_anc (QuantumInformation.ket x)]
    have hexp : Hfull (QuantumInformation.ket x) =
        ∑ y : Fin (k + 1) → Bool, (Hfull (QuantumInformation.ket x)).ofLp y •
          QuantumInformation.ket y := by
      ext z; simp
    have happ_lin :
        C.qacEval (appendAncillaZeros (Hfull (QuantumInformation.ket x))) =
          appendAncillaZeros (G₁ (Hfull (QuantumInformation.ket x))) := by
      let T₁ : QuantumInformation.QubitSpace (k + 1) →ₗ[ℂ]
          QuantumInformation.QubitSpace ((k + 1) + m) :=
        { toFun ψ := C.qacEval (appendAncillaZeros ψ)
          map_add' u v := by rw [appendAncillaZeros_add, map_add]
          map_smul' c u := by rw [appendAncillaZeros_smul, map_smul]; rfl }
      let T₂ : QuantumInformation.QubitSpace (k + 1) →ₗ[ℂ]
          QuantumInformation.QubitSpace ((k + 1) + m) :=
        { toFun ψ := appendAncillaZeros (G₁ ψ)
          map_add' u v := by rw [map_add, appendAncillaZeros_add]
          map_smul' c u := by rw [map_smul, appendAncillaZeros_smul]; rfl }
      change T₁ (Hfull (QuantumInformation.ket x)) = T₂ (Hfull (QuantumInformation.ket x))
      rw [hexp, map_sum, map_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [map_smul, map_smul]
      congr 1
      change C.qacEval (appendAncillaZeros (QuantumInformation.ket y)) =
        appendAncillaZeros (G₁ (QuantumInformation.ket y))
      rw [← hket_app y, hC y]
    rw [happ_lin,
      hadamardLayer_appendAncilla HL hHL_in hHL_anc (G₁ (Hfull (QuantumInformation.ket x))), hG]
    rfl
  constructor
  · exact hstep (fanoutGate k) (parityGate k) (parityGate_eq_hadamard_fanoutGate k)
  · refine hstep (parityGate k) (fanoutGate k) ?_
    rw [parityGate_eq_hadamard_fanoutGate k]
    calc
      fanoutGate k = LinearMap.id ∘ₗ fanoutGate k ∘ₗ LinearMap.id := rfl
      _ = (Hfull ∘ₗ Hfull) ∘ₗ fanoutGate k ∘ₗ (Hfull ∘ₗ Hfull) := by rw [hHsq]
      _ = Hfull ∘ₗ (Hfull ∘ₗ fanoutGate k ∘ₗ Hfull) ∘ₗ Hfull := by
          simp only [LinearMap.comp_assoc]

end Papers.arxiv_2504_06433
