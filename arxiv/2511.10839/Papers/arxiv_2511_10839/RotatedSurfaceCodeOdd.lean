module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan H. C. Shum, Angela Capel, "Efficient
   quantum Gibbs sampling of stabilizer codes using hybrid computation", arXiv:2511.10839,
   https://arxiv.org/abs/2511.10839. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10839.RotatedSurfaceCodeOddSetup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odd-L and Unified Rotated Surface Code Decoupling and Gibbs Sampling (Section 3, Theorem 1)

This module completes Section 3 (`main.tex:66-68, 211-236`) for all odd `L = 2 * m + 1`
(including `L = 1`) and unifies even and odd lattice sizes into Theorem 1 for the rotated surface
code:
1. `rscOneCircuit`: depth-5 Manhattan-distance-1 decoupling circuit for `L = 1`.
2. `rscOddFullCircuit_conj_hamiltonian`: Stages 3–5 for odd `L = 2 * m + 1` (`m ≥ 1`), showing
   total depth `≤ 5 * m + 12` and Manhattan locality `rscDist ≤ 2`.
3. Unified Theorem 1 (`rsc_local_decoupling_to_magnetic_field`, `rsc_local_gibbs_sampling`) for
   all `L ≥ 1` and inverse temperatures `β : ℝ`.

## Main definitions

* `Papers.arxiv_2511_10839.rscOneCircuit`, `rscLogicalQubit`, `rscFullCircuit`:
  `L = 1` and unified rotated surface code decoupling circuits for all `L ≥ 1`.

## Main results

* `Papers.arxiv_2511_10839.rsc_local_decoupling_to_magnetic_field`: for every `L ≥ 1`,
  `rscFullCircuit L` is valid, has depth `≤ 3 * L + 9` and locality `rscDist ≤ 2`, and conjugates
  `rscHamiltonian L` to `uniformMagneticField (Finset.univ.erase (rscLogicalQubit L))`.
* `Papers.arxiv_2511_10839.rsc_local_gibbs_sampling`: exact local hybrid Gibbs sampling of the
  `L × L` rotated surface code for every `L ≥ 1` and `β : ℝ`.
-/

public section

namespace Papers.arxiv_2511_10839

open Matrix Finset Cslib.Quantum Cslib.BitString

section BaseCaseL1

/-- Depth-5 Manhattan-distance-1 decoupling circuit for the `1 × 1` rotated surface code
(`RscQubit 1 = Fin 2 × Fin 2`). -/
noncomputable def rscOneCircuit : LayeredCircuit (RscQubit 1) :=
  starOutCircuit ((0 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (0 : Fin 2))
    ((0 : Fin 2), (1 : Fin 2)) ((1 : Fin 2), (1 : Fin 2))
    (by decide) (by decide) (by decide) ++
  [[cxGate ((1 : Fin 2), (1 : Fin 2)) ((0 : Fin 2), (1 : Fin 2)) (by decide)],
   [hadamardGate ((0 : Fin 2), (0 : Fin 2))]]

theorem rscOneCircuit_conj_hamiltonian :
    IsValidLayeredCircuit rscOneCircuit ∧
    rscOneCircuit.depth = 5 ∧
    IsLocalLayeredCircuit rscDist 1 rscOneCircuit ∧
    rscOneCircuit.matrix * rscHamiltonian 1 * rscOneCircuit.matrixᴴ =
      uniformMagneticField (Finset.univ.erase ((1 : Fin 2), (1 : Fin 2))) := by
  let q00 : RscQubit 1 := (0, 0)
  let q10 : RscQubit 1 := (1, 0)
  let q01 : RscQubit 1 := (0, 1)
  let q11 : RscQubit 1 := (1, 1)
  have hv1 :
      IsValidLayeredCircuit (starOutCircuit q00 q10 q01 q11 (by decide) (by decide) (by decide)) :=
    isValidLayeredCircuit_starOutCircuit (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  have hv2 : IsValidLayeredCircuit [[cxGate q11 q01 (by decide)], [hadamardGate q00]] := by
    rw [isValidLayeredCircuit_iff]; intro L hL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl <;> simp [isDisjointLayer_iff]
  have hl1 : IsLocalLayeredCircuit rscDist 1
      (starOutCircuit q00 q10 q01 q11 (by decide) (by decide) (by decide)) :=
    isLocalLayeredCircuit_starOutCircuit _ _ _
      (by rw [rscDist_eq]; decide) (by rw [rscDist_eq]; decide) (by rw [rscDist_eq]; decide)
  have hl2 :
      IsLocalLayeredCircuit rscDist 1 [[cxGate q11 q01 (by decide)], [hadamardGate q00]] := by
    rw [isLocalLayeredCircuit_iff]; intro L hL g hg q₁ q₂ _ U hEq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · rw [List.mem_singleton] at hg; subst hg; rw [cxGate_eq] at hEq; cases hEq
      rw [rscDist_eq]; decide
    · rw [List.mem_singleton] at hg; subst hg; rw [hadamardGate_eq] at hEq; cases hEq
  refine ⟨hv1.append hv2, by simp [rscOneCircuit], hl1.append hl2, ?_⟩
  let cx1 : CXLayer (RscQubit 1) := [(q00, q10), (q00, q01), (q00, q11), (q11, q01)]
  have hMat : rscOneCircuit.matrix = (hadamardGate q00).matrix * cxLayerMatrix cx1 := by
    have hstar : (starOutCircuit q00 q10 q01 q11 (by decide) (by decide) (by decide)).matrix =
        cxLayerMatrix [(q00, q10), (q00, q01), (q00, q11)] :=
      starOutCircuit_matrix (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hcx1 : cxLayerMatrix cx1 =
        (cxGate q11 q01 (by decide)).matrix *
          cxLayerMatrix [(q00, q10), (q00, q01), (q00, q11)] := by
      have hsplit : cx1 = [(q00, q10), (q00, q01), (q00, q11)] ++ [(q11, q01)] := rfl
      rw [hsplit, cxLayerMatrix_append, cxLayerMatrix_cons, cxLayerMatrix_nil,
        dite_eq_left (by decide), Matrix.one_mul]
    rw [rscOneCircuit, LayeredCircuit.matrix_append, LayeredCircuit.matrix_cons,
      LayeredCircuit.matrix_cons, LayeredCircuit.matrix_nil, GateLayer.matrix_cons,
      GateLayer.matrix_nil, GateLayer.matrix_cons, GateLayer.matrix_nil,
      Matrix.one_mul, Matrix.one_mul, Matrix.one_mul, hstar, hcx1, Matrix.mul_assoc]
  have hHam : rscHamiltonian 1 =
      -(pauliXPow (sqMask (0 : Fin 1) (0 : Fin 1)) +
        pauliZPow (hEdgeMask (0 : Fin 1) (0 : Fin 2)) +
        pauliZPow (hEdgeMask (0 : Fin 1) (1 : Fin 2))) := by
    rw [rscHamiltonian_eq, rscXHam_eq, rscZHam_eq]
    have hBX : rscBulkXIdx 1 = {(0, 0)} := by
      ext ⟨x, y⟩; fin_cases x; fin_cases y; simp [mem_rscBulkXIdx]
    have hLX : rscLeftXIdx 1 = ∅ := by ext y; fin_cases y; simp [mem_rscLeftXIdx]
    have hRX : rscRightXIdx 1 = ∅ := by ext y; fin_cases y; simp [mem_rscRightXIdx]
    have hBZ : rscBulkZIdx 1 = ∅ := by
      ext ⟨x, y⟩; fin_cases x; fin_cases y; simp [mem_rscBulkZIdx]
    have hBoZ : rscBotZIdx 1 = {0} := by ext x; fin_cases x; simp [mem_rscBotZIdx]
    have hTZ : rscTopZIdx 1 = {0} := by ext x; fin_cases x; simp [mem_rscTopZIdx]
    rw [hBX, hLX, hRX, hBZ, hBoZ, hTZ]; simp; abel
  have hX1 : cxLayerXAction cx1 (sqMask (0 : Fin 1) (0 : Fin 1)) = Pi.single q00 true := by
    funext ⟨x, y⟩
    simp only [cx1, cxLayerXAction_cons, cxLayerXAction_nil, q00, q10, q01, q11,
      dite_eq_left (show ((0 : Fin 2), (0 : Fin 2)) ≠ (1, 0) by decide),
      dite_eq_left (show ((0 : Fin 2), (0 : Fin 2)) ≠ (0, 1) by decide),
      dite_eq_left (show ((0 : Fin 2), (0 : Fin 2)) ≠ (1, 1) by decide),
      dite_eq_left (show ((1 : Fin 2), (1 : Fin 2)) ≠ (0, 1) by decide),
      cxPerm_apply]
    fin_cases x <;> fin_cases y <;> simp [sqMask_apply, show (0 : Bool) = false from rfl]
  have hZ1 : cxLayerZAction cx1 (hEdgeMask (0 : Fin 1) (0 : Fin 2)) = Pi.single q10 true := by
    funext ⟨x, y⟩
    simp only [cx1, cxLayerZAction_cons, cxLayerZAction_nil, q00, q10, q01, q11,
      dite_eq_left (show ((0 : Fin 2), (0 : Fin 2)) ≠ (1, 0) by decide),
      dite_eq_left (show ((0 : Fin 2), (0 : Fin 2)) ≠ (0, 1) by decide),
      dite_eq_left (show ((0 : Fin 2), (0 : Fin 2)) ≠ (1, 1) by decide),
      dite_eq_left (show ((1 : Fin 2), (1 : Fin 2)) ≠ (0, 1) by decide),
      cxPerm_apply]
    fin_cases x <;> fin_cases y <;> simp [hEdgeMask_apply, show (0 : Bool) = false from rfl]
  have hZ2 : cxLayerZAction cx1 (hEdgeMask (0 : Fin 1) (1 : Fin 2)) = Pi.single q01 true := by
    funext ⟨x, y⟩
    simp only [cx1, cxLayerZAction_cons, cxLayerZAction_nil, q00, q10, q01, q11,
      dite_eq_left (show ((0 : Fin 2), (0 : Fin 2)) ≠ (1, 0) by decide),
      dite_eq_left (show ((0 : Fin 2), (0 : Fin 2)) ≠ (0, 1) by decide),
      dite_eq_left (show ((0 : Fin 2), (0 : Fin 2)) ≠ (1, 1) by decide),
      dite_eq_left (show ((1 : Fin 2), (1 : Fin 2)) ≠ (0, 1) by decide),
      cxPerm_apply]
    fin_cases x <;> fin_cases y <;> simp [hEdgeMask_apply, show (0 : Bool) = false from rfl]
  rw [hMat, conjTranspose_mul, hHam]
  have hassoc : ∀ M : Matrix (RscQubit 1 → Bool) (RscQubit 1 → Bool) ℂ,
      (hadamardGate q00).matrix * cxLayerMatrix cx1 * M *
        ((cxLayerMatrix cx1)ᴴ * (hadamardGate q00).matrixᴴ) =
      (hadamardGate q00).matrix * (cxLayerMatrix cx1 * M * (cxLayerMatrix cx1)ᴴ) *
        (hadamardGate q00).matrixᴴ := fun _ ↦ by simp [Matrix.mul_assoc]
  rw [hassoc, cxLayerMatrix_conj_neg, cxLayerMatrix_conj_add, cxLayerMatrix_conj_add,
    cxLayerMatrix_conj_pauliXPow, cxLayerMatrix_conj_pauliZPow, cxLayerMatrix_conj_pauliZPow,
    hX1, hZ1, hZ2, ← pauliXAt_eq_pauliXPow, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, hadamardGate_conj_pauliXAt,
    hadamardGate_conj_pauliZPow_of_false q00 (by decide),
    hadamardGate_conj_pauliZPow_of_false q00 (by decide),
    ← pauliZAt_eq_pauliZPow, ← pauliZAt_eq_pauliZPow, uniformMagneticField_eq]
  congr 1
  have hset : (Finset.univ.erase q11 : Finset (RscQubit 1)) = {q00, q10, q01} := by decide
  rw [hset]; simp [q00, q10, q01]; abel

end BaseCaseL1

section OddRotatedSurfaceCode

/-- Stage 4 depth-1 cleanup `CXLayer` (`rscDist ≤ 2`) decoupling the `m` bottom dressed `Z`-pairs
and `m` left dressed `X`-pairs (`main.tex:225-236`). -/
def rscOddCleanupCX (m : ℕ) : CXLayer (RscQubit (2 * m + 1)) :=
  (List.ofFn fun r : Fin m ↦
    ((⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2))),
     (⟨2 * r.1 + 2, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))))) ++
  (List.ofFn fun s : Fin m ↦
    (rscOddShift m (rscEvenLeftXSite m ⟨2 * s.1 + 1, by omega⟩),
     ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩)))

theorem rscOddCleanupCX_eq (m : ℕ) :
    rscOddCleanupCX m =
      (List.ofFn fun r : Fin m ↦
        ((⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2))),
         (⟨2 * r.1 + 2, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))))) ++
      (List.ofFn fun s : Fin m ↦
        (rscOddShift m (rscEvenLeftXSite m ⟨2 * s.1 + 1, by omega⟩),
         ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩))) := by rfl

private theorem rscOddShift_leftXSite_x (m : ℕ) (s : Fin m) :
    (rscOddShift m (rscEvenLeftXSite m ⟨2 * s.1 + 1, by omega⟩)).1.1 = 1 := by
  simp [rscOddShift_apply, rscEvenLeftXSite_eq]

private theorem rscOddShift_leftXSite_y (m : ℕ) (s : Fin m) :
    (rscOddShift m (rscEvenLeftXSite m ⟨2 * s.1 + 1, by omega⟩)).2.1 =
      if 2 * s.1 + 1 < m then 2 * s.1 + 2 else 2 * s.1 + 3 := by
  simp only [rscOddShift_apply, rscEvenLeftXSite_eq, apply_ite Fin.val]; split_ifs <;> omega

/-- Stage 4 depth-1 disjoint-qubit gate layer implementing `rscOddCleanupCX m`. -/
noncomputable def rscOddCleanupLayer (m : ℕ) : GateLayer (RscQubit (2 * m + 1)) :=
  (List.ofFn fun r : Fin m ↦
    cxGate (⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2)))
      (⟨2 * r.1 + 2, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2)))
      (fun h ↦ by
        have := congr_arg (fun q : RscQubit (2 * m + 1) ↦ q.2.1) h
        simp only [Fin.val_zero] at this; omega)) ++
  (List.ofFn fun s : Fin m ↦
    cxGate (rscOddShift m (rscEvenLeftXSite m ⟨2 * s.1 + 1, by omega⟩))
      ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩)
      (fun h ↦ by
        have := congr_arg (fun q : RscQubit (2 * m + 1) ↦ q.1.1) h
        rw [rscOddShift_leftXSite_x] at this; simp only [Fin.val_zero] at this; omega))

theorem rscOddCleanupLayer_props (m : ℕ) :
    IsDisjointLayer (rscOddCleanupLayer m) ∧
    IsLocalLayeredCircuit rscDist 2 [rscOddCleanupLayer m] ∧
    (rscOddCleanupLayer m).matrix = cxLayerMatrix (rscOddCleanupCX m) := by
  let gBot : Fin m → LocalGate (RscQubit (2 * m + 1)) := fun r ↦
    cxGate (⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2)))
      (⟨2 * r.1 + 2, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2)))
      (fun h ↦ by
        have := congr_arg (fun q : RscQubit (2 * m + 1) ↦ q.2.1) h
        simp only [Fin.val_zero] at this; omega)
  let gLeft : Fin m → LocalGate (RscQubit (2 * m + 1)) := fun s ↦
    cxGate (rscOddShift m (rscEvenLeftXSite m ⟨2 * s.1 + 1, by omega⟩))
      ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩)
      (fun h ↦ by
        have := congr_arg (fun q : RscQubit (2 * m + 1) ↦ q.1.1) h
        rw [rscOddShift_leftXSite_x] at this; simp only [Fin.val_zero] at this; omega)
  have hdisj : IsDisjointLayer (rscOddCleanupLayer m) := by
    rw [isDisjointLayer_iff, rscOddCleanupLayer, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_ofFn]; intro r₁ r₂ hlt
      rw [Finset.disjoint_left]; intro q h1 h2
      simp only [cxGate_eq, LocalGate.support_two, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
      · have h1' := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
        have h2' := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
        simp only [Fin.val_zero] at h1' h2'; omega
    · rw [List.pairwise_ofFn]; intro s₁ s₂ hlt
      rw [Finset.disjoint_left]; intro q h1 h2
      simp only [cxGate_eq, LocalGate.support_two, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have hx1 := rscOddShift_leftXSite_x m s₁; have hx2 := rscOddShift_leftXSite_x m s₂
      have hy1 := rscOddShift_leftXSite_y m s₁; have hy2 := rscOddShift_leftXSite_y m s₂
      split_ifs at hy1 hy2 <;> rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
      · have h1' := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
        have h2' := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
        try simp only [Fin.val_zero] at h1' h2'
        omega
    · intro g₁ hg₁ g₂ hg₂
      rw [List.mem_ofFn] at hg₁ hg₂; obtain ⟨r, rfl⟩ := hg₁; obtain ⟨s, rfl⟩ := hg₂
      rw [Finset.disjoint_left]; intro q h1 h2
      simp only [cxGate_eq, LocalGate.support_two, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have hx2 := rscOddShift_leftXSite_x m s; have hy2 := rscOddShift_leftXSite_y m s
      split_ifs at hy2 <;> rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
      · have h1' := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
        have h2' := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
        simp only [Fin.val_zero] at h1' h2'; omega
  have hloc : IsLocalLayeredCircuit rscDist 2 [rscOddCleanupLayer m] := by
    rw [isLocalLayeredCircuit_iff]; intro L hL g hg q₁ q₂ _ U hEq
    rw [List.mem_singleton] at hL; subst hL
    rw [rscOddCleanupLayer, List.mem_append, List.mem_ofFn, List.mem_ofFn] at hg
    rcases hg with ⟨r, rfl⟩ | ⟨s, rfl⟩
    · rw [cxGate_eq] at hEq; cases hEq; rw [rscDist_eq]; simp only [Fin.val_zero]; omega
    · rw [cxGate_eq] at hEq; cases hEq
      have hx := rscOddShift_leftXSite_x m s; have hy := rscOddShift_leftXSite_y m s
      rw [rscDist_eq]; split_ifs at hy <;> (simp only [Fin.val_zero]; omega)
  have hmat : (rscOddCleanupLayer m).matrix = cxLayerMatrix (rscOddCleanupCX m) := by
    have hbot : ∀ n : ℕ, (hn : n ≤ m) →
        GateLayer.matrix (List.ofFn fun r : Fin n ↦ gBot ⟨r.1, by omega⟩) =
          cxLayerMatrix (List.ofFn fun r : Fin n ↦
            ((⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2))),
             (⟨2 * r.1 + 2, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))))) := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ihn =>
        intro hn
        rw [List.ofFn_succ', List.concat_eq_append, GateLayer.matrix_append,
          List.ofFn_succ', List.concat_eq_append, cxLayerMatrix_append]
        have h1 : (List.ofFn fun r : Fin n ↦ gBot ⟨(Fin.castSucc r).1, by omega⟩) =
            List.ofFn fun r : Fin n ↦ gBot ⟨r.1, by omega⟩ := rfl
        rw [h1, ihn (by omega)]; congr 1
        simp [gBot, cxLayerMatrix_cons]
    have hleft : ∀ n : ℕ, (hn : n ≤ m) →
        GateLayer.matrix (List.ofFn fun s : Fin n ↦ gLeft ⟨s.1, by omega⟩) =
          cxLayerMatrix (List.ofFn fun s : Fin n ↦
            (rscOddShift m (rscEvenLeftXSite m ⟨2 * s.1 + 1, by omega⟩),
             ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩))) := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ihn =>
        intro hn
        rw [List.ofFn_succ', List.concat_eq_append, GateLayer.matrix_append,
          List.ofFn_succ', List.concat_eq_append, cxLayerMatrix_append]
        have h1 : (List.ofFn fun s : Fin n ↦ gLeft ⟨(Fin.castSucc s).1, by omega⟩) =
            List.ofFn fun s : Fin n ↦ gLeft ⟨s.1, by omega⟩ := rfl
        rw [h1, ihn (by omega)]; congr 1
        have hne : rscOddShift m (rscEvenLeftXSite m ⟨2 * n + 1, by omega⟩) ≠
            ((0 : Fin (2 * m + 2)), ⟨2 * n + 2, by omega⟩) := fun h ↦ by
          have := congr_arg (fun q : RscQubit (2 * m + 1) ↦ q.1.1) h
          rw [rscOddShift_leftXSite_x m ⟨n, hn⟩] at this
          simp only [Fin.val_zero] at this; omega
        simp [gLeft, cxLayerMatrix_cons, hne]
    change GateLayer.matrix (List.ofFn gBot ++ List.ofFn gLeft) = _
    rw [GateLayer.matrix_append, rscOddCleanupCX, cxLayerMatrix_append, hbot m le_rfl,
      hleft m le_rfl]
  exact ⟨hdisj, hloc, hmat⟩

/-- Full decoupling-to-magnetic-field circuit for odd `L = 2 * m + 1` (`m ≥ 1`,
`main.tex:211-236`): depth `≤ 5 * m + 12`, Manhattan locality `rscDist ≤ 2`. -/
noncomputable def rscOddFullCircuit (m : ℕ) : LayeredCircuit (RscQubit (2 * m + 1)) :=
  rscOddBotCircuit m ++ rscOddLeftCircuit m ++
  LayeredCircuit.embed (rscOddShift m) (rscEvenPureCXCircuit m) ++
  [rscOddCleanupLayer m, hadamardLayerOfList (rscOddXSites m).toList]

theorem rscOddFullCircuit_eq (m : ℕ) :
    rscOddFullCircuit m =
      rscOddBotCircuit m ++ rscOddLeftCircuit m ++
      LayeredCircuit.embed (rscOddShift m) (rscEvenPureCXCircuit m) ++
      [rscOddCleanupLayer m, hadamardLayerOfList (rscOddXSites m).toList] := by rfl

private theorem rscOddStage3_X (m : ℕ) :
    let U12 := cxLayerMatrix (rscOddBotCX m ++ rscOddLeftCX m)
    let U3 := (LayeredCircuit.embed (rscOddShift m) (rscEvenPureCXCircuit m)).matrix
    U3 * (U12 * rscXHam (2 * m + 1) * U12ᴴ) * U3ᴴ =
      -(∑ r : Fin (m + 1), pauliXAt (⟨2 * r.1, by omega⟩, (0 : Fin (2 * m + 2))) +
        ∑ s : Fin m, pauliXAt ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩) +
        ∑ s : Fin m,
          pauliXAt ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩) *
            pauliXAt (rscOddShift m (rscEvenLeftXSite m ⟨2 * s.1 + 1, by omega⟩)) +
        (∑ q ∈ rscEvenXSites m, pauliXAt (rscOddShift m q) -
          ∑ s : Fin m,
            pauliXAt (rscOddShift m (rscEvenLeftXSite m ⟨2 * s.1 + 1, by omega⟩)))) := by
  intro U12 U3
  obtain ⟨_, _, _, hm3⟩ := rscEvenPureCXCircuit_props m
  obtain ⟨hStage12_X, _⟩ := rscOddStage12_conj m
  have hU3_not_y0 : ∀ x : Fin (2 * m + 2), ∀ q' : RscQubit (2 * m), rscOddShift m q' ≠ (x, 0) :=
    fun _ _ h ↦ by
      have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
      simp only [rscOddShift_apply, Fin.val_zero] at this; omega
  have hU3_not_x0 : ∀ y : Fin (2 * m + 2), ∀ q' : RscQubit (2 * m), rscOddShift m q' ≠ (0, y) :=
    fun _ _ h ↦ by
      have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
      simp only [rscOddShift_apply, Fin.val_zero] at this; omega
  rw [hStage12_X, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  have ht1 : ∑ r : Fin (m + 1), U3 * pauliXAt (⟨2 * r.1, by omega⟩, 0) * U3ᴴ =
      ∑ r : Fin (m + 1), pauliXAt (⟨2 * r.1, by omega⟩, 0) :=
    Finset.sum_congr rfl fun r _ ↦ embed_circuit_conj_pauliXAt_of_not_range _ _ (hU3_not_y0 _)
  have ht2 : ∑ s : Fin m, U3 * pauliXAt (0, ⟨2 * s.1 + 2, by omega⟩) * U3ᴴ =
      ∑ s : Fin m, pauliXAt (0, ⟨2 * s.1 + 2, by omega⟩) :=
    Finset.sum_congr rfl fun s _ ↦ embed_circuit_conj_pauliXAt_of_not_range _ _ (hU3_not_x0 _)
  have ht3 : ∑ s : Fin m,
      U3 * (pauliXAt (0, ⟨2 * s.1 + 2, by omega⟩) *
        embedMatrix (rscOddShift m) (pauliXPow (vEdgeMask 0 ⟨2 * s.1 + 1, by omega⟩))) * U3ᴴ =
      ∑ s : Fin m, pauliXAt (0, ⟨2 * s.1 + 2, by omega⟩) *
        pauliXAt (rscOddShift m (rscEvenLeftXSite m ⟨2 * s.1 + 1, by omega⟩)) :=
    Finset.sum_congr rfl fun s _ ↦ by
      rw [embed_circuit_conj_pauliXAt_mul _ _ _ (hU3_not_x0 _), hm3, cxLayerMatrix_conj_pauliXPow,
        rscEvenPureCX_xAction_left m (mem_rscLeftXIdx.mpr (by dsimp; omega)),
        ← pauliXAt_eq_pauliXPow, embedMatrix_pauliXAt]
  have ht4 : U3 * embedMatrix (rscOddShift m) (-rscXHam (2 * m)) * U3ᴴ =
      ∑ q ∈ rscEvenXSites m, pauliXAt (rscOddShift m q) := by
    rw [embed_circuit_conj_embedMatrix, hm3, cxLayerMatrix_conj_neg, rscEvenPureCX_conj_xHam,
      neg_neg, embedMatrix_sum]
    exact Finset.sum_congr rfl fun q _ ↦ embedMatrix_pauliXAt _ _
  have ht5 : ∑ y ∈ rscLeftXIdx (2 * m),
      U3 * embedMatrix (rscOddShift m) (pauliXPow (vEdgeMask 0 y)) * U3ᴴ =
      ∑ s : Fin m, pauliXAt (rscOddShift m (rscEvenLeftXSite m ⟨2 * s.1 + 1, by omega⟩)) := by
    refine Finset.sum_bij
      (fun y hy ↦ (⟨y.1 / 2, by have := mem_rscLeftXIdx.mp hy; have := y.2; omega⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun y₁ hy₁ y₂ hy₂ h ↦ by
        have h1 := mem_rscLeftXIdx.mp hy₁; have h2 := mem_rscLeftXIdx.mp hy₂
        have hv := congr_arg Fin.val h; dsimp at hv; ext; omega)
      (fun s _ ↦ ⟨⟨2 * s.1 + 1, by omega⟩, mem_rscLeftXIdx.mpr (by dsimp; omega),
        Fin.ext (by dsimp; omega)⟩)
      (fun y hy ↦ ?_)
    have hodd := mem_rscLeftXIdx.mp hy
    have hyeq : (⟨2 * (y.1 / 2) + 1, by omega⟩ : Fin (2 * m)) = y := Fin.ext (by dsimp; omega)
    rw [embed_circuit_conj_embedMatrix, hm3, cxLayerMatrix_conj_pauliXPow,
      rscEvenPureCX_xAction_left m hy, ← pauliXAt_eq_pauliXPow, embedMatrix_pauliXAt, hyeq]
  rw [ht1, ht2, ht3, ht4, ht5]

private theorem rscOddStage3_Z (m : ℕ) (hm : 1 ≤ m) :
    let U12 := cxLayerMatrix (rscOddBotCX m ++ rscOddLeftCX m)
    let U3 := (LayeredCircuit.embed (rscOddShift m) (rscEvenPureCXCircuit m)).matrix
    U3 * (U12 * rscZHam (2 * m + 1) * U12ᴴ) * U3ᴴ =
      -(∑ r : Fin (m + 1), pauliZAt (⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2))) +
        ∑ s : Fin m, pauliZAt ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩) +
        pauliZAt ((0 : Fin (2 * m + 2)), Fin.last (2 * m + 1)) +
        ∑ r : Fin m,
          pauliZAt (⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2))) *
            pauliZAt (⟨2 * r.1 + 2, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))) +
        (∑ q ∈ (rscEvenXSites m)ᶜ.erase (rscEvenCenter m), pauliZAt (rscOddShift m q) -
          ∑ r : Fin m,
            pauliZAt (⟨2 * r.1 + 2, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))))) := by
  intro U12 U3
  obtain ⟨_, _, _, hm3⟩ := rscEvenPureCXCircuit_props m
  obtain ⟨_, hStage12_Z⟩ := rscOddStage12_conj m
  have hU3_not_y0 : ∀ x : Fin (2 * m + 2), ∀ q' : RscQubit (2 * m), rscOddShift m q' ≠ (x, 0) :=
    fun _ _ h ↦ by
      have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
      simp only [rscOddShift_apply, Fin.val_zero] at this; omega
  have hU3_not_x0 : ∀ y : Fin (2 * m + 2), ∀ q' : RscQubit (2 * m), rscOddShift m q' ≠ (0, y) :=
    fun _ _ h ↦ by
      have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
      simp only [rscOddShift_apply, Fin.val_zero] at this; omega
  rw [hStage12_Z, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.sum_mul]
  congr 1
  have ht1 : ∑ r : Fin (m + 1), U3 * pauliZAt (⟨2 * r.1 + 1, by omega⟩, 0) * U3ᴴ =
      ∑ r : Fin (m + 1), pauliZAt (⟨2 * r.1 + 1, by omega⟩, 0) :=
    Finset.sum_congr rfl fun r _ ↦ embed_circuit_conj_pauliZAt_of_not_range _ _ (hU3_not_y0 _)
  have ht2 : ∑ s : Fin m, U3 * pauliZAt (0, ⟨2 * s.1 + 1, by omega⟩) * U3ᴴ =
      ∑ s : Fin m, pauliZAt (0, ⟨2 * s.1 + 1, by omega⟩) :=
    Finset.sum_congr rfl fun s _ ↦ embed_circuit_conj_pauliZAt_of_not_range _ _ (hU3_not_x0 _)
  have ht3 : U3 * pauliZAt (0, Fin.last (2 * m + 1)) * U3ᴴ =
      pauliZAt (0, Fin.last (2 * m + 1)) :=
    embed_circuit_conj_pauliZAt_of_not_range _ _ (hU3_not_x0 _)
  have ht4 : ∑ r : Fin m,
      U3 * (pauliZAt (⟨2 * r.1 + 1, by omega⟩, 0) *
        embedMatrix (rscOddShift m) (pauliZPow (hEdgeMask ⟨2 * r.1, by omega⟩ 0))) * U3ᴴ =
      ∑ r : Fin m, pauliZAt (⟨2 * r.1 + 1, by omega⟩, 0) *
        pauliZAt (⟨2 * r.1 + 2, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))) :=
    Finset.sum_congr rfl fun r _ ↦ by
      rw [embed_circuit_conj_pauliZAt_mul _ _ _ (hU3_not_y0 _), hm3, cxLayerMatrix_conj_pauliZPow,
        rscEvenPureCX_zAction_bot m hm (mem_rscBotZIdx.mpr (by dsimp; omega)),
        ← pauliZAt_eq_pauliZPow, embedMatrix_pauliZAt]
      congr 2; exact Prod.ext (Fin.ext (by simp only [rscOddShift_apply]))
        (Fin.ext (by simp only [rscOddShift_apply, Fin.val_zero]))
  have ht5 : U3 * embedMatrix (rscOddShift m) (-rscZHam (2 * m)) * U3ᴴ =
      ∑ q ∈ (rscEvenXSites m)ᶜ.erase (rscEvenCenter m), pauliZAt (rscOddShift m q) := by
    rw [embed_circuit_conj_embedMatrix, hm3, cxLayerMatrix_conj_neg,
      rscEvenPureCX_conj_zHam m hm, neg_neg, embedMatrix_sum]
    exact Finset.sum_congr rfl fun q _ ↦ embedMatrix_pauliZAt _ _
  have ht6 : ∑ x ∈ rscBotZIdx (2 * m),
      U3 * embedMatrix (rscOddShift m) (pauliZPow (hEdgeMask x 0)) * U3ᴴ =
      ∑ r : Fin m, pauliZAt (⟨2 * r.1 + 2, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))) := by
    refine Finset.sum_bij (fun x _ ↦ (⟨x.1 / 2, by have := x.2; omega⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ h ↦ by
        have h1 := mem_rscBotZIdx.mp hx₁; have h2 := mem_rscBotZIdx.mp hx₂
        have hv := congr_arg Fin.val h; dsimp at hv; ext; omega)
      (fun r _ ↦ ⟨⟨2 * r.1, by omega⟩, mem_rscBotZIdx.mpr (by dsimp; omega),
        Fin.ext (by dsimp; omega)⟩)
      (fun x hx ↦ ?_)
    have hxev := mem_rscBotZIdx.mp hx
    rw [embed_circuit_conj_embedMatrix, hm3, cxLayerMatrix_conj_pauliZPow,
      rscEvenPureCX_zAction_bot m hm hx, ← pauliZAt_eq_pauliZPow, embedMatrix_pauliZAt]
    congr 1; exact Prod.ext (Fin.ext (by simp only [rscOddShift_apply]; omega))
      (Fin.ext (by simp only [rscOddShift_apply, Fin.val_zero]))
  rw [ht1, ht2, ht3, ht4, ht5, ht6]

private theorem rscOddCleanupCX_comm (m : ℕ) : IsCommutingCXLayer (rscOddCleanupCX m) := by
  have hdisj : ∀ p ∈ rscOddCleanupCX m, ∀ q ∈ rscOddCleanupCX m, p.1 ≠ q.2 := by
    intro p hp q hq heq
    rw [rscOddCleanupCX_eq, List.mem_append, List.mem_ofFn, List.mem_ofFn] at hp hq
    rcases hp with ⟨r₁, rfl⟩ | ⟨s₁, rfl⟩ <;> rcases hq with ⟨r₂, rfl⟩ | ⟨s₂, rfl⟩
    · have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) heq
      simp only [Fin.val_zero] at this; omega
    · have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) heq
      simp only [Fin.val_zero] at this; omega
    · have hy := rscOddShift_leftXSite_y m s₁
      have h2 := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) heq
      dsimp only at h2; split_ifs at hy <;> omega
    · have hx := rscOddShift_leftXSite_x m s₁
      have h1 := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) heq
      simp only [Fin.val_zero] at h1; omega
  exact ⟨fun p hp ↦ hdisj p hp p hp, hdisj⟩

private theorem rscOddStage4_X (m : ℕ) :
    let U12 := cxLayerMatrix (rscOddBotCX m ++ rscOddLeftCX m)
    let U3 := (LayeredCircuit.embed (rscOddShift m) (rscEvenPureCXCircuit m)).matrix
    let U4 := cxLayerMatrix (rscOddCleanupCX m)
    U4 * (U3 * (U12 * rscXHam (2 * m + 1) * U12ᴴ) * U3ᴴ) * U4ᴴ =
      - ∑ q ∈ rscOddXSites m, pauliXAt q := by
  intro U12 U3 U4
  have hCleanComm := rscOddCleanupCX_comm m
  rw [rscOddStage3_X m, cxLayerMatrix_conj_neg, cxLayerMatrix_conj_add, cxLayerMatrix_conj_add,
    cxLayerMatrix_conj_add, cxLayerMatrix_conj_sub, cxLayerMatrix_conj_sum,
    cxLayerMatrix_conj_sum, cxLayerMatrix_conj_sum, cxLayerMatrix_conj_sum,
    cxLayerMatrix_conj_sum]
  congr 1
  have hXfix_not_ctrl : ∀ q : RscQubit (2 * m + 1),
      (∀ p ∈ rscOddCleanupCX m, p.1 ≠ q) → U4 * pauliXAt q * U4ᴴ = pauliXAt q := fun q hnc ↦ by
    rw [pauliXAt_eq_pauliXPow, cxLayerMatrix_conj_pauliXPow,
      cxLayerXAction_of_ctrl_false fun p hp ↦ bool_single_eq_false (hnc p hp)]
  have h1 : ∑ r : Fin (m + 1), U4 * pauliXAt (⟨2 * r.1, by omega⟩, 0) * U4ᴴ =
      ∑ r : Fin (m + 1), pauliXAt (⟨2 * r.1, by omega⟩, 0) :=
    Finset.sum_congr rfl fun r _ ↦ hXfix_not_ctrl _ fun p hp heq ↦ by
      rw [rscOddCleanupCX_eq, List.mem_append, List.mem_ofFn, List.mem_ofFn] at hp
      rcases hp with ⟨r', rfl⟩ | ⟨s', rfl⟩
      · have h1' := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) heq; dsimp only at h1'; omega
      · have hy := rscOddShift_leftXSite_y m s'
        have h2' := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) heq
        simp only [Fin.val_zero] at h2'; split_ifs at hy <;> omega
  have h2 : ∑ s : Fin m, U4 * pauliXAt (0, ⟨2 * s.1 + 2, by omega⟩) * U4ᴴ =
      ∑ s : Fin m, pauliXAt (0, ⟨2 * s.1 + 2, by omega⟩) :=
    Finset.sum_congr rfl fun s _ ↦ hXfix_not_ctrl _ fun p hp heq ↦ by
      rw [rscOddCleanupCX_eq, List.mem_append, List.mem_ofFn, List.mem_ofFn] at hp
      rcases hp with ⟨r', rfl⟩ | ⟨s', rfl⟩
      · have h1' := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) heq
        simp only [Fin.val_zero] at h1'; omega
      · have hx := rscOddShift_leftXSite_x m s'
        have h1' := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) heq
        simp only [Fin.val_zero] at h1'; omega
  have h3 : ∑ s : Fin m,
      U4 * (pauliXAt (0, ⟨2 * s.1 + 2, by omega⟩) *
        pauliXAt (rscOddShift m (rscEvenLeftXSite m ⟨2 * s.1 + 1, by omega⟩))) * U4ᴴ =
      ∑ s : Fin m, pauliXAt (rscOddShift m (rscEvenLeftXSite m ⟨2 * s.1 + 1, by omega⟩)) :=
    Finset.sum_congr rfl fun s _ ↦ by
      let qA : RscQubit (2 * m + 1) := (0, ⟨2 * s.1 + 2, by omega⟩)
      let qB : RscQubit (2 * m + 1) := rscOddShift m (rscEvenLeftXSite m ⟨2 * s.1 + 1, by omega⟩)
      rw [pauliXAt_eq_pauliXPow qA, pauliXAt_eq_pauliXPow qB, pauliXPow_mul,
        cxLayerMatrix_conj_pauliXPow]
      congr 1; funext q
      rw [cxLayerXAction_commuting_apply hCleanComm]
      let sA : RscQubit (2 * m + 1) → Bool := Pi.single qA true
      let sB : RscQubit (2 * m + 1) → Bool := Pi.single qB true
      have hfilter : ((rscOddCleanupCX m).filter fun p ↦ decide (p.2 = q)).foldr
          (fun p acc ↦ (sA + sB) p.1 + acc) false =
          if q = qA then true else false := by
        have h0 : ∀ l : CXLayer (RscQubit (2 * m + 1)),
            (∀ p ∈ l, p.2 ≠ q ∨ (p.1 ≠ qA ∧ p.1 ≠ qB)) →
            (l.filter fun p ↦ decide (p.2 = q)).foldr
              (fun p acc ↦ (sA + sB) p.1 + acc) false = false := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons p rest ih =>
            intro hl
            have ht := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
            rw [List.filter_cons]; by_cases hpq : p.2 = q
            · simp only [hpq, decide_true, ↓reduceIte, List.foldr_cons, ht]
              rcases hl p (List.mem_cons_self ..) with hne | ⟨ha, hb⟩
              · exact absurd hpq hne
              · change ((sA p.1 ^^ sB p.1) ^^ false) = false
                dsimp only [sA, sB]
                rw [bool_single_eq_false ha, bool_single_eq_false hb]; rfl
            · simp only [hpq, decide_false, Bool.false_eq_true, ↓reduceIte, ht]
        have hfold_app : ∀ l₁ l₂ : CXLayer (RscQubit (2 * m + 1)),
            ((l₁ ++ l₂).filter fun p ↦ decide (p.2 = q)).foldr
              (fun p acc ↦ (sA + sB) p.1 + acc) false =
            (l₁.filter fun p ↦ decide (p.2 = q)).foldr
              (fun p acc ↦ (sA + sB) p.1 + acc) false +
            (l₂.filter fun p ↦ decide (p.2 = q)).foldr
              (fun p acc ↦ (sA + sB) p.1 + acc) false := by
          intro l₁ l₂; rw [List.filter_append, List.foldr_append]
          generalize l₁.filter _ = u; generalize (l₂.filter _).foldr _ false = v
          induction u with
          | nil => simp only [List.foldr_nil]; cases v <;> rfl
          | cons x xs ih => simp only [List.foldr_cons, ih, add_assoc]
        rw [rscOddCleanupCX_eq, hfold_app]
        have hbot0 := h0 (List.ofFn fun r : Fin m ↦
          ((⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2))),
           (⟨2 * r.1 + 2, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))))) fun p hp ↦ Or.inr (by
          rw [List.mem_ofFn] at hp; obtain ⟨r, rfl⟩ := hp
          constructor <;> intro h <;>
          · have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
            have hy := rscOddShift_leftXSite_y m s
            dsimp only [qA, qB] at this; simp only [Fin.val_zero] at this
            split_ifs at hy <;> omega)
        rw [hbot0]; change false + _ = _
        rw [show ∀ b : Bool, false + b = b from fun b ↦ by cases b <;> decide]
        have hgen : ∀ l : List (Fin m), s ∈ l → l.Nodup →
            ((l.map fun s' ↦ (rscOddShift m (rscEvenLeftXSite m ⟨2 * s'.1 + 1, by omega⟩),
              ((0 : Fin (2 * m + 2)), ⟨2 * s'.1 + 2, by omega⟩))).filter fun p ↦
              decide (p.2 = q)).foldr
              (fun p acc ↦ (sA + sB) p.1 + acc) false =
            if q = qA then true else false := by
          intro l; induction l with
          | nil => intro h; cases h
          | cons s' rs ih =>
            intro hmem hnd; rw [List.nodup_cons] at hnd; rw [List.map_cons, List.filter_cons]
            rcases List.mem_cons.mp hmem with rfl | htail
            · have hrest0 := h0 (rs.map fun s'' ↦
                  (rscOddShift m (rscEvenLeftXSite m ⟨2 * s''.1 + 1, by omega⟩),
                   ((0 : Fin (2 * m + 2)), ⟨2 * s''.1 + 2, by omega⟩))) fun p hp ↦ Or.inr (by
                rw [List.mem_map] at hp; obtain ⟨s'', hs'', rfl⟩ := hp
                have hne : s''.1 ≠ s.1 := fun h ↦ hnd.1 (Fin.ext h ▸ hs'')
                refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
                · have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
                  rw [rscOddShift_leftXSite_x] at this; dsimp only [qA] at this
                  simp only [Fin.val_zero] at this; omega
                · have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
                  have hy1 := rscOddShift_leftXSite_y m s''
                  have hy2 := rscOddShift_leftXSite_y m s
                  dsimp only [qB] at this; split_ifs at hy1 hy2 <;> omega)
              by_cases hqqA : q = qA
              · subst hqqA
                have heq2 : ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩) = qA := rfl
                simp only [heq2, decide_true, ↓reduceIte, List.foldr_cons, hrest0]
                have hneAB : qB ≠ qA := fun h ↦ by
                  have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
                  dsimp only [qA, qB] at this; rw [rscOddShift_leftXSite_x] at this
                  simp only [Fin.val_zero] at this; omega
                change ((sA qB ^^ sB qB) ^^ false) = true
                dsimp only [sA, sB]
                rw [bool_single_eq_false hneAB, Pi.single_eq_same]; rfl
              · have hne2 : ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩) ≠ q :=
                  fun h ↦ hqqA h.symm
                simp only [hne2, decide_false, Bool.false_eq_true, ↓reduceIte, hrest0, hqqA]
            · have hne : s'.1 ≠ s.1 := fun h ↦ hnd.1 (Fin.ext h ▸ htail)
              have hnoA : rscOddShift m (rscEvenLeftXSite m ⟨2 * s'.1 + 1, by omega⟩) ≠ qA :=
                fun h ↦ by
                  have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
                  rw [rscOddShift_leftXSite_x] at this; dsimp only [qA] at this
                  simp only [Fin.val_zero] at this; omega
              have hnoB : rscOddShift m (rscEvenLeftXSite m ⟨2 * s'.1 + 1, by omega⟩) ≠ qB :=
                fun h ↦ by
                  have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
                  have hy1 := rscOddShift_leftXSite_y m s'
                  have hy2 := rscOddShift_leftXSite_y m s
                  dsimp only [qB] at this; split_ifs at hy1 hy2 <;> omega
              by_cases hpq : ((0 : Fin (2 * m + 2)), ⟨2 * s'.1 + 2, by omega⟩) = q
              · simp only [hpq, decide_true, ↓reduceIte, List.foldr_cons, ih htail hnd.2]
                change ((sA _ ^^ sB _) ^^ _) = _
                dsimp only [sA, sB]
                rw [bool_single_eq_false hnoA, bool_single_eq_false hnoB]; simp
              · simp only [hpq, decide_false, Bool.false_eq_true, ↓reduceIte, ih htail hnd.2]
        rw [List.ofFn_eq_map]
        exact hgen _ (List.mem_finRange s) (List.nodup_finRange _)
      rw [hfilter]
      have hneAB : qA ≠ qB := fun h ↦ by
        have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
        dsimp only [qA, qB] at this; rw [rscOddShift_leftXSite_x] at this
        simp only [Fin.val_zero] at this; omega
      by_cases hqA : q = qA
      · rw [hqA, ite_eq_left_of_eq_true _ _ (eq_true rfl), bool_single_eq_false hneAB]
        change ((sA qA ^^ sB qA) ^^ true) = false
        dsimp only [sA, sB]
        rw [Pi.single_eq_same, bool_single_eq_false hneAB]; rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hqA)]
        change ((sA q ^^ sB q) ^^ false) = sB q
        dsimp only [sA, sB]
        rw [bool_single_eq_false hqA]
        cases (Pi.single qB true : RscQubit (2 * m + 1) → Bool) q <;> decide
  have h4 : ∑ q ∈ rscEvenXSites m, U4 * pauliXAt (rscOddShift m q) * U4ᴴ -
      ∑ s : Fin m,
        U4 * pauliXAt (rscOddShift m (rscEvenLeftXSite m ⟨2 * s.1 + 1, by omega⟩)) * U4ᴴ =
      ∑ q ∈ rscEvenXSites m, pauliXAt (rscOddShift m q) -
      ∑ s : Fin m, pauliXAt (rscOddShift m (rscEvenLeftXSite m ⟨2 * s.1 + 1, by omega⟩)) := by
    let imgL : Finset (RscQubit (2 * m)) :=
      Finset.univ.image fun s : Fin m ↦ rscEvenLeftXSite m ⟨2 * s.1 + 1, by omega⟩
    have hsub : imgL ⊆ rscEvenXSites m := by
      intro q hq; rw [Finset.mem_image] at hq; obtain ⟨s, _, rfl⟩ := hq
      rw [mem_rscEvenXSites, rscEvenLeftXSite_eq]; dsimp only
      split_ifs <;> exact ⟨by simp only [Fin.val_zero], by dsimp only; omega⟩
    have hsum_img : ∀ g : RscQubit (2 * m) → Matrix (RscQubit (2 * m + 1) → Bool)
        (RscQubit (2 * m + 1) → Bool) ℂ,
        ∑ s : Fin m, g (rscEvenLeftXSite m ⟨2 * s.1 + 1, by omega⟩) = ∑ q ∈ imgL, g q :=
      fun g ↦ (Finset.sum_image fun s₁ _ s₂ _ h ↦ by
        have hy := congr_arg (fun z : RscQubit (2 * m) ↦ z.2.1) h
        simp only [rscEvenLeftXSite_eq] at hy
        split_ifs at hy <;> (dsimp only at hy; exact Fin.ext (by omega))).symm
    rw [hsum_img (fun q ↦ U4 * pauliXAt (rscOddShift m q) * U4ᴴ),
      hsum_img (fun q ↦ pauliXAt (rscOddShift m q)),
      ← Finset.sum_sdiff hsub, add_sub_cancel_right,
      ← Finset.sum_sdiff hsub, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun q hq ↦ hXfix_not_ctrl _ fun p hp heq ↦ ?_
    have ⟨hqX, hqNotL⟩ := Finset.mem_sdiff.mp hq
    rw [rscOddCleanupCX_eq, List.mem_append, List.mem_ofFn, List.mem_ofFn] at hp
    rcases hp with ⟨r, rfl⟩ | ⟨s, rfl⟩
    · have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) heq
      simp only [rscOddShift_apply, Fin.val_zero] at this; omega
    · exact hqNotL (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, (rscOddShift m).injective heq⟩)
  rw [h1, h2, h3, h4]
  have hcancel : ∀ {G : Type} [AddCommGroup G] (a b c d : G),
      a + b + c + (d - c) = a + b + d := by intros; abel
  rw [hcancel]
  let s1 : Finset (RscQubit (2 * m + 1)) :=
    Finset.univ.image fun r : Fin (m + 1) ↦ (⟨2 * r.1, by omega⟩, (0 : Fin (2 * m + 2)))
  let s2 : Finset (RscQubit (2 * m + 1)) :=
    Finset.univ.image fun s : Fin m ↦ ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩)
  let s3 : Finset (RscQubit (2 * m + 1)) := (rscEvenXSites m).image (rscOddShift m)
  have hS1 : ∑ r : Fin (m + 1), pauliXAt (⟨2 * r.1, by omega⟩, (0 : Fin (2 * m + 2))) =
      ∑ q ∈ s1, pauliXAt q :=
    (Finset.sum_image fun r₁ _ r₂ _ h ↦ Fin.ext (by
      have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h; dsimp at this; omega)).symm
  have hS2 : ∑ s : Fin m, pauliXAt ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩) =
      ∑ q ∈ s2, pauliXAt q :=
    (Finset.sum_image fun s₁ _ s₂ _ h ↦ Fin.ext (by
      have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h; dsimp at this; omega)).symm
  have hS3 : ∑ q ∈ rscEvenXSites m, pauliXAt (rscOddShift m q) = ∑ q ∈ s3, pauliXAt q :=
    (Finset.sum_image fun _ _ _ _ h ↦ (rscOddShift m).injective h).symm
  have hd12 : Disjoint s1 s2 := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨r, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨s, _, h⟩
    have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h; dsimp at this; omega
  have hd13 : Disjoint s1 s3 := Finset.disjoint_left.mpr fun q h1 h3 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨r, _, rfl⟩
    rcases Finset.mem_image.mp h3 with ⟨q', _, h⟩
    have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
    simp only [rscOddShift_apply, Fin.val_zero] at this; omega
  have hd23 : Disjoint s2 s3 := Finset.disjoint_left.mpr fun q h2 h3 ↦ by
    rcases Finset.mem_image.mp h2 with ⟨s, _, rfl⟩
    rcases Finset.mem_image.mp h3 with ⟨q', _, h⟩
    have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
    simp only [rscOddShift_apply, Fin.val_zero] at this; omega
  rw [hS1, hS2, hS3, ← Finset.sum_union hd12,
    ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩)]
  congr 1; ext q
  simp only [Finset.mem_union, s1, s2, s3, Finset.mem_image, Finset.mem_univ, true_and,
    mem_rscOddXSites, mem_rscEvenXSites]
  constructor
  · rintro ((⟨r, rfl⟩ | ⟨s, rfl⟩) | ⟨q', ⟨hx', hy'⟩, rfl⟩)
    · exact Or.inl ⟨rfl, by dsimp; omega⟩
    · exact Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
    · exact Or.inr (Or.inr ⟨by simp only [rscOddShift_apply]; omega,
        by simp only [rscOddShift_apply]; omega,
        by simp only [rscOddShift_apply]; omega,
        by simp only [rscOddShift_apply]; omega⟩)
  · rintro (⟨hy0, hxe⟩ | ⟨hx0, hye, hy2⟩ | ⟨hx1, hy1, hxe, hym⟩)
    · exact Or.inl (Or.inl ⟨⟨q.1.1 / 2, by omega⟩, Prod.ext (Fin.ext (by dsimp; omega))
        (Fin.ext hy0.symm)⟩)
    · exact Or.inl (Or.inr ⟨⟨(q.2.1 - 2) / 2, by omega⟩, Prod.ext (Fin.ext hx0.symm)
        (Fin.ext (by dsimp; omega))⟩)
    · exact Or.inr ⟨(⟨q.1.1 - 1, by omega⟩, ⟨q.2.1 - 1, by omega⟩), ⟨hxe, hym⟩,
        Prod.ext (Fin.ext (by simp only [rscOddShift_apply]; omega))
          (Fin.ext (by simp only [rscOddShift_apply]; omega))⟩

private theorem rscOddStage4_Z (m : ℕ) (hm : 1 ≤ m) :
    let U12 := cxLayerMatrix (rscOddBotCX m ++ rscOddLeftCX m)
    let U3 := (LayeredCircuit.embed (rscOddShift m) (rscEvenPureCXCircuit m)).matrix
    let U4 := cxLayerMatrix (rscOddCleanupCX m)
    U4 * (U3 * (U12 * rscZHam (2 * m + 1) * U12ᴴ) * U3ᴴ) * U4ᴴ =
      - ∑ q ∈ (rscOddXSites m)ᶜ.erase (rscOddCenter m), pauliZAt q := by
  intro U12 U3 U4
  have hCleanComm := rscOddCleanupCX_comm m
  rw [rscOddStage3_Z m hm, cxLayerMatrix_conj_neg, cxLayerMatrix_conj_add, cxLayerMatrix_conj_add,
    cxLayerMatrix_conj_add, cxLayerMatrix_conj_add, cxLayerMatrix_conj_sub,
    cxLayerMatrix_conj_sum, cxLayerMatrix_conj_sum, cxLayerMatrix_conj_sum,
    cxLayerMatrix_conj_sum, cxLayerMatrix_conj_sum]
  congr 1
  have hZfix_not_tgt : ∀ q : RscQubit (2 * m + 1),
      (∀ p ∈ rscOddCleanupCX m, p.2 ≠ q) → U4 * pauliZAt q * U4ᴴ = pauliZAt q := fun q hnt ↦ by
    rw [pauliZAt_eq_pauliZPow, cxLayerMatrix_conj_pauliZPow,
      cxLayerZAction_of_tgt_false fun p hp ↦ bool_single_eq_false (hnt p hp)]
  have h1 : ∑ r : Fin (m + 1), U4 * pauliZAt (⟨2 * r.1 + 1, by omega⟩, 0) * U4ᴴ =
      ∑ r : Fin (m + 1), pauliZAt (⟨2 * r.1 + 1, by omega⟩, 0) :=
    Finset.sum_congr rfl fun r _ ↦ hZfix_not_tgt _ fun p hp heq ↦ by
      rw [rscOddCleanupCX_eq, List.mem_append, List.mem_ofFn, List.mem_ofFn] at hp
      rcases hp with ⟨r', rfl⟩ | ⟨s', rfl⟩ <;>
      · have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) heq
        simp only [Fin.val_zero] at this; omega
  have h2 : ∑ s : Fin m, U4 * pauliZAt (0, ⟨2 * s.1 + 1, by omega⟩) * U4ᴴ =
      ∑ s : Fin m, pauliZAt (0, ⟨2 * s.1 + 1, by omega⟩) :=
    Finset.sum_congr rfl fun s _ ↦ hZfix_not_tgt _ fun p hp heq ↦ by
      rw [rscOddCleanupCX_eq, List.mem_append, List.mem_ofFn, List.mem_ofFn] at hp
      rcases hp with ⟨r', rfl⟩ | ⟨s', rfl⟩
      · have h1' := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) heq
        simp only [Fin.val_zero] at h1'; omega
      · have h2' := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) heq
        dsimp only at h2'; omega
  have h3 : U4 * pauliZAt (0, Fin.last (2 * m + 1)) * U4ᴴ =
      pauliZAt (0, Fin.last (2 * m + 1)) :=
    hZfix_not_tgt _ fun p hp heq ↦ by
      rw [rscOddCleanupCX_eq, List.mem_append, List.mem_ofFn, List.mem_ofFn] at hp
      rcases hp with ⟨r', rfl⟩ | ⟨s', rfl⟩
      · have h1' := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) heq
        simp only [Fin.val_zero] at h1'; omega
      · have h2' := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) heq
        simp only [Fin.val_last] at h2'; omega
  have h4 : ∑ r : Fin m,
      U4 * (pauliZAt (⟨2 * r.1 + 1, by omega⟩, 0) *
        pauliZAt (⟨2 * r.1 + 2, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2)))) * U4ᴴ =
      ∑ r : Fin m, pauliZAt (⟨2 * r.1 + 2, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))) :=
    Finset.sum_congr rfl fun r _ ↦ by
      let qA : RscQubit (2 * m + 1) := (⟨2 * r.1 + 1, by omega⟩, 0)
      let qB : RscQubit (2 * m + 1) := (⟨2 * r.1 + 2, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2)))
      rw [pauliZAt_eq_pauliZPow qA, pauliZAt_eq_pauliZPow qB, pauliZPow_mul,
        cxLayerMatrix_conj_pauliZPow]
      congr 1; funext q
      rw [cxLayerZAction_commuting_apply hCleanComm]
      let sA : RscQubit (2 * m + 1) → Bool := Pi.single qA true
      let sB : RscQubit (2 * m + 1) → Bool := Pi.single qB true
      have hfilter : ((rscOddCleanupCX m).filter fun p ↦ decide (p.1 = q)).foldr
          (fun p acc ↦ (sA + sB) p.2 + acc) false =
          if q = qA then true else false := by
        have h0 : ∀ l : CXLayer (RscQubit (2 * m + 1)),
            (∀ p ∈ l, p.1 ≠ q ∨ (p.2 ≠ qA ∧ p.2 ≠ qB)) →
            (l.filter fun p ↦ decide (p.1 = q)).foldr
              (fun p acc ↦ (sA + sB) p.2 + acc) false = false := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons p rest ih =>
            intro hl
            have ht := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
            rw [List.filter_cons]; by_cases hpq : p.1 = q
            · simp only [hpq, decide_true, ↓reduceIte, List.foldr_cons, ht]
              rcases hl p (List.mem_cons_self ..) with hne | ⟨ha, hb⟩
              · exact absurd hpq hne
              · change ((sA p.2 ^^ sB p.2) ^^ false) = false
                dsimp only [sA, sB]
                rw [bool_single_eq_false ha, bool_single_eq_false hb]; rfl
            · simp only [hpq, decide_false, Bool.false_eq_true, ↓reduceIte, ht]
        have hfold_app : ∀ l₁ l₂ : CXLayer (RscQubit (2 * m + 1)),
            ((l₁ ++ l₂).filter fun p ↦ decide (p.1 = q)).foldr
              (fun p acc ↦ (sA + sB) p.2 + acc) false =
            (l₁.filter fun p ↦ decide (p.1 = q)).foldr
              (fun p acc ↦ (sA + sB) p.2 + acc) false +
            (l₂.filter fun p ↦ decide (p.1 = q)).foldr
              (fun p acc ↦ (sA + sB) p.2 + acc) false := by
          intro l₁ l₂; rw [List.filter_append, List.foldr_append]
          generalize l₁.filter _ = u; generalize (l₂.filter _).foldr _ false = v
          induction u with
          | nil => simp only [List.foldr_nil]; cases v <;> rfl
          | cons x xs ih => simp only [List.foldr_cons, ih, add_assoc]
        rw [rscOddCleanupCX_eq, hfold_app]
        have hleft0 := h0 (List.ofFn fun s : Fin m ↦
          (rscOddShift m (rscEvenLeftXSite m ⟨2 * s.1 + 1, by omega⟩),
           ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩))) fun p hp ↦ Or.inr (by
          rw [List.mem_ofFn] at hp; obtain ⟨s, rfl⟩ := hp
          constructor <;> intro h <;>
          · have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
            dsimp only [qA, qB] at this; simp only [Fin.val_zero] at this; omega)
        rw [hleft0]; change _ + false = _
        rw [show ∀ b : Bool, b + false = b from fun b ↦ by cases b <;> decide]
        have hgen : ∀ l : List (Fin m), r ∈ l → l.Nodup →
            ((l.map fun r' ↦ ((⟨2 * r'.1 + 1, by omega⟩, (0 : Fin (2 * m + 2))),
              (⟨2 * r'.1 + 2, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))))).filter fun p ↦
              decide (p.1 = q)).foldr
              (fun p acc ↦ (sA + sB) p.2 + acc) false =
            if q = qA then true else false := by
          intro l; induction l with
          | nil => intro h; cases h
          | cons r' rs ih =>
            intro hmem hnd; rw [List.nodup_cons] at hnd; rw [List.map_cons, List.filter_cons]
            rcases List.mem_cons.mp hmem with rfl | htail
            · have hrest0 := h0 (rs.map fun r'' ↦
                  ((⟨2 * r''.1 + 1, by omega⟩, (0 : Fin (2 * m + 2))),
                   (⟨2 * r''.1 + 2, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2)))))
                  fun p hp ↦ Or.inr (by
                rw [List.mem_map] at hp; obtain ⟨r'', hr'', rfl⟩ := hp
                have hne : r''.1 ≠ r.1 := fun h ↦ hnd.1 (Fin.ext h ▸ hr'')
                refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
                · have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
                  dsimp only [qA] at this; simp only [Fin.val_zero] at this; omega
                · have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
                  dsimp only [qB] at this; omega)
              by_cases hqqA : q = qA
              · subst hqqA
                have heq1 : ((⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2))) :
                    RscQubit (2 * m + 1)) = qA := rfl
                simp only [heq1, decide_true, ↓reduceIte, List.foldr_cons, hrest0]
                have hneBA : qB ≠ qA := fun h ↦ by
                  have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
                  dsimp only [qA, qB] at this; simp only [Fin.val_zero] at this; omega
                change ((sA qB ^^ sB qB) ^^ false) = true
                dsimp only [sA, sB]
                rw [bool_single_eq_false hneBA, Pi.single_eq_same]; rfl
              · have hne1 : ((⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2))) :
                    RscQubit (2 * m + 1)) ≠ q := fun h ↦ hqqA h.symm
                simp only [hne1, decide_false, Bool.false_eq_true, ↓reduceIte, hrest0, hqqA]
            · have hne : r'.1 ≠ r.1 := fun h ↦ hnd.1 (Fin.ext h ▸ htail)
              have hnoA : ((⟨2 * r'.1 + 2, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))) :
                  RscQubit (2 * m + 1)) ≠ qA := fun h ↦ by
                have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
                dsimp only [qA] at this; simp only [Fin.val_zero] at this; omega
              have hnoB : ((⟨2 * r'.1 + 2, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))) :
                  RscQubit (2 * m + 1)) ≠ qB := fun h ↦ by
                have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
                dsimp only [qB] at this; omega
              by_cases hpq : ((⟨2 * r'.1 + 1, by omega⟩, (0 : Fin (2 * m + 2))) :
                  RscQubit (2 * m + 1)) = q
              · simp only [hpq, decide_true, ↓reduceIte, List.foldr_cons, ih htail hnd.2]
                change ((sA _ ^^ sB _) ^^ _) = _
                dsimp only [sA, sB]
                rw [bool_single_eq_false hnoA, bool_single_eq_false hnoB]; simp
              · simp only [hpq, decide_false, Bool.false_eq_true, ↓reduceIte, ih htail hnd.2]
        rw [List.ofFn_eq_map]
        exact hgen _ (List.mem_finRange r) (List.nodup_finRange _)
      rw [hfilter]
      have hneAB : qA ≠ qB := fun h ↦ by
        have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
        dsimp only [qA, qB] at this; simp only [Fin.val_zero] at this; omega
      by_cases hqA : q = qA
      · rw [hqA, ite_eq_left_of_eq_true _ _ (eq_true rfl), bool_single_eq_false hneAB]
        change ((sA qA ^^ sB qA) ^^ true) = false
        dsimp only [sA, sB]
        rw [Pi.single_eq_same, bool_single_eq_false hneAB]; rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hqA)]
        change ((sA q ^^ sB q) ^^ false) = sB q
        dsimp only [sA, sB]
        rw [bool_single_eq_false hqA]
        cases (Pi.single qB true : RscQubit (2 * m + 1) → Bool) q <;> decide
  have h5 :
      ∑ q ∈ (rscEvenXSites m)ᶜ.erase (rscEvenCenter m), U4 * pauliZAt (rscOddShift m q) * U4ᴴ -
      ∑ r : Fin m, U4 * pauliZAt (⟨2 * r.1 + 2, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))) *
        U4ᴴ =
      ∑ q ∈ (rscEvenXSites m)ᶜ.erase (rscEvenCenter m), pauliZAt (rscOddShift m q) -
      ∑ r : Fin m, pauliZAt (⟨2 * r.1 + 2, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))) := by
    let imgB : Finset (RscQubit (2 * m)) :=
      Finset.univ.image fun r : Fin m ↦ (⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 1)))
    have hsub : imgB ⊆ (rscEvenXSites m)ᶜ.erase (rscEvenCenter m) := by
      intro q hq; rw [Finset.mem_image] at hq; obtain ⟨r, _, rfl⟩ := hq
      rw [Finset.mem_erase, Finset.mem_compl, mem_rscEvenXSites, rscEvenCenter_eq]
      refine ⟨fun h ↦ by
        have := congr_arg (fun z : RscQubit (2 * m) ↦ z.2.1) h
        simp only [Fin.val_zero] at this; omega,
        fun ⟨hx, _⟩ ↦ by dsimp only at hx; omega⟩
    have hshiftB : ∀ r : Fin m, rscOddShift m (⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 1))) =
        (⟨2 * r.1 + 2, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))) := fun r ↦
      Prod.ext (Fin.ext (by simp only [rscOddShift_apply]))
        (Fin.ext (by simp only [rscOddShift_apply, Fin.val_zero]))
    have hsum_img : ∀ g : RscQubit (2 * m) → Matrix (RscQubit (2 * m + 1) → Bool)
        (RscQubit (2 * m + 1) → Bool) ℂ,
        ∑ r : Fin m, g (⟨2 * r.1 + 1, by omega⟩, 0) = ∑ q ∈ imgB, g q :=
      fun g ↦ (Finset.sum_image fun r₁ _ r₂ _ h ↦ Fin.ext (by
        have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) h; dsimp at this; omega)).symm
    simp_rw [← hshiftB]
    rw [hsum_img (fun q ↦ U4 * pauliZAt (rscOddShift m q) * U4ᴴ),
      hsum_img (fun q ↦ pauliZAt (rscOddShift m q)),
      ← Finset.sum_sdiff hsub, add_sub_cancel_right,
      ← Finset.sum_sdiff hsub, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun q hq ↦ hZfix_not_tgt _ fun p hp heq ↦ ?_
    have ⟨_, hqNotB⟩ := Finset.mem_sdiff.mp hq
    rw [rscOddCleanupCX_eq, List.mem_append, List.mem_ofFn, List.mem_ofFn] at hp
    rcases hp with ⟨r, rfl⟩ | ⟨s, rfl⟩
    · rw [← hshiftB r] at heq
      exact hqNotB (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, (rscOddShift m).injective heq⟩)
    · have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) heq
      simp only [rscOddShift_apply, Fin.val_zero] at this; omega
  rw [h1, h2, h3, h4, h5]
  have hcancel : ∀ {G : Type} [AddCommGroup G] (a b c d e : G),
      a + b + c + d + (e - d) = a + (b + c) + e := by intros; abel
  rw [hcancel]
  have hLeftZ_comb :
      ∑ s : Fin m, pauliZAt ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩) +
      pauliZAt ((0 : Fin (2 * m + 2)), Fin.last (2 * m + 1)) =
      ∑ s : Fin (m + 1), pauliZAt ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩) := by
    rw [Fin.sum_univ_castSucc]; congr 1
  rw [hLeftZ_comb]
  let z1 : Finset (RscQubit (2 * m + 1)) :=
    Finset.univ.image fun r : Fin (m + 1) ↦ (⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2)))
  let z2 : Finset (RscQubit (2 * m + 1)) :=
    Finset.univ.image fun s : Fin (m + 1) ↦ ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩)
  let z3 : Finset (RscQubit (2 * m + 1)) :=
    ((rscEvenXSites m)ᶜ.erase (rscEvenCenter m)).image (rscOddShift m)
  have hZ1 : ∑ r : Fin (m + 1), pauliZAt (⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2))) =
      ∑ q ∈ z1, pauliZAt q :=
    (Finset.sum_image fun r₁ _ r₂ _ h ↦ Fin.ext (by
      have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h; dsimp at this; omega)).symm
  have hZ2 : ∑ s : Fin (m + 1), pauliZAt ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩) =
      ∑ q ∈ z2, pauliZAt q :=
    (Finset.sum_image fun s₁ _ s₂ _ h ↦ Fin.ext (by
      have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h; dsimp at this; omega)).symm
  have hZ3 : ∑ q ∈ (rscEvenXSites m)ᶜ.erase (rscEvenCenter m), pauliZAt (rscOddShift m q) =
      ∑ q ∈ z3, pauliZAt q :=
    (Finset.sum_image fun _ _ _ _ h ↦ (rscOddShift m).injective h).symm
  have hd12 : Disjoint z1 z2 := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨r, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨s, _, h⟩
    have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h; dsimp at this; omega
  have hd13 : Disjoint z1 z3 := Finset.disjoint_left.mpr fun q h1 h3 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨r, _, rfl⟩
    rcases Finset.mem_image.mp h3 with ⟨q', _, h⟩
    have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
    simp only [rscOddShift_apply, Fin.val_zero] at this; omega
  have hd23 : Disjoint z2 z3 := Finset.disjoint_left.mpr fun q h2 h3 ↦ by
    rcases Finset.mem_image.mp h2 with ⟨s, _, rfl⟩
    rcases Finset.mem_image.mp h3 with ⟨q', _, h⟩
    have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
    simp only [rscOddShift_apply, Fin.val_zero] at this; omega
  rw [hZ1, hZ2, hZ3, ← Finset.sum_union hd12,
    ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩)]
  congr 1; ext q
  simp only [Finset.mem_union, z1, z2, z3, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_erase, Finset.mem_compl, mem_rscOddXSites, mem_rscEvenXSites, rscOddCenter_eq,
    rscEvenCenter_eq]
  constructor
  · rintro ((⟨r, rfl⟩ | ⟨s, rfl⟩) | ⟨q', ⟨hneC, hnotX⟩, rfl⟩)
    · refine ⟨fun h ↦ by
        have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h; dsimp at this; omega,
        by dsimp; omega⟩
    · refine ⟨fun h ↦ by
        have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h; dsimp at this; omega,
        by dsimp; omega⟩
    · refine ⟨fun h ↦ hneC (Prod.ext
          (Fin.ext (by have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
                       simp only [rscOddShift_apply] at this; dsimp only at this ⊢; omega))
          (Fin.ext (by have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
                       simp only [rscOddShift_apply] at this; dsimp only at this ⊢; omega))), ?_⟩
      simp only [rscOddShift_apply]
      rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h1, h2⟩)
      · omega
      · omega
      · exact hnotX ⟨by omega, by omega⟩
  · rintro ⟨hneC, hnotX⟩
    push Not at hnotX
    rcases hnotX with ⟨hn1, hn2, hn3⟩
    by_cases hy0 : q.2.1 = 0
    · exact Or.inl (Or.inl ⟨⟨q.1.1 / 2, by omega⟩,
        Prod.ext (Fin.ext (by have := hn1 hy0; dsimp; omega)) (Fin.ext hy0.symm)⟩)
    · by_cases hx0 : q.1.1 = 0
      · exact Or.inl (Or.inr ⟨⟨q.2.1 / 2, by omega⟩,
          Prod.ext (Fin.ext hx0.symm) (Fin.ext (by
            have : q.2.1 % 2 = 1 := by
              by_contra h; have := hn2 hx0 (by omega); omega
            dsimp; omega))⟩)
      · refine Or.inr ⟨(⟨q.1.1 - 1, by omega⟩, ⟨q.2.1 - 1, by omega⟩), ⟨?_, ?_⟩,
          Prod.ext (Fin.ext (by simp only [rscOddShift_apply]; omega))
            (Fin.ext (by simp only [rscOddShift_apply]; omega))⟩
        · intro heq; apply hneC; ext
          · have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) heq; dsimp at this ⊢; omega
          · have := congr_arg (fun z : RscQubit (2 * m) ↦ z.2.1) heq; dsimp at this ⊢; omega
        · rintro ⟨h1, h2⟩; exact h2 (hn3 (by omega) (by omega) h1)

/-- Theorem 1 (Odd `L = 2 * m + 1`, `m ≥ 1`, `main.tex:66-68, 211-236`): `rscOddFullCircuit m` is
a strict disjoint-qubit circuit of depth `≤ 5 * m + 12` and Manhattan locality `rscDist ≤ 2` that
conjugates `rscHamiltonian (2 * m + 1)` to
`uniformMagneticField (Finset.univ.erase (rscOddCenter m))`.
-/
theorem rscOddFullCircuit_conj_hamiltonian (m : ℕ) (hm : 1 ≤ m) :
    IsValidLayeredCircuit (rscOddFullCircuit m) ∧
    (rscOddFullCircuit m).depth ≤ 5 * m + 12 ∧
    IsLocalLayeredCircuit rscDist 2 (rscOddFullCircuit m) ∧
    (rscOddFullCircuit m).matrix * rscHamiltonian (2 * m + 1) * (rscOddFullCircuit m).matrixᴴ =
      uniformMagneticField (Finset.univ.erase (rscOddCenter m)) := by
  obtain ⟨hv1, hd1, hl1, hm1⟩ := rscOddBotCircuit_props m
  obtain ⟨hv2, hd2, hl2, hm2⟩ := rscOddLeftCircuit_props m
  obtain ⟨hv3, hd3, hl3, _⟩ := rscEvenPureCXCircuit_props m
  obtain ⟨hv4, hl4, hm4⟩ := rscOddCleanupLayer_props m
  have hv3e :
      IsValidLayeredCircuit (LayeredCircuit.embed (rscOddShift m) (rscEvenPureCXCircuit m)) :=
    hv3.embed (rscOddShift m)
  have hl3e : IsLocalLayeredCircuit rscDist 2
      (LayeredCircuit.embed (rscOddShift m) (rscEvenPureCXCircuit m)) :=
    hl3.embed (rscOddShift m) fun a b hab ↦ by rw [rscOddShift_dist]; exact hab
  have hv45 :
      IsValidLayeredCircuit
        [rscOddCleanupLayer m, hadamardLayerOfList (rscOddXSites m).toList] := by
    rw [isValidLayeredCircuit_iff]; intro L hL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact hv4
    · exact isDisjointLayer_hadamardLayerOfList (Finset.nodup_toList _)
  have hl45 : IsLocalLayeredCircuit rscDist 2
      [rscOddCleanupLayer m, hadamardLayerOfList (rscOddXSites m).toList] := by
    have hH := isLocalLayeredCircuit_hadamardLayerOfList (dist := rscDist) (r := 2)
      (rscOddXSites m).toList
    exact hl4.append hH
  have hmono : ∀ {C : LayeredCircuit (RscQubit (2 * m + 1))},
      IsLocalLayeredCircuit rscDist 1 C → IsLocalLayeredCircuit rscDist 2 C := fun h ↦ by
    rw [isLocalLayeredCircuit_iff] at h ⊢; intro L hL g hg q₁ q₂ hne U hEq
    exact le_trans (h L hL g hg q₁ q₂ hne U hEq) (by decide)
  refine ⟨((hv1.append hv2).append hv3e).append hv45, ?_,
    (((hmono hl1).append (hmono hl2)).append hl3e).append hl45, ?_⟩
  · simp only [rscOddFullCircuit_eq, LayeredCircuit.depth_append, LayeredCircuit.depth_embed,
      LayeredCircuit.depth_cons, LayeredCircuit.depth_nil]; omega
  let U12 := cxLayerMatrix (rscOddBotCX m ++ rscOddLeftCX m)
  let U3 := (LayeredCircuit.embed (rscOddShift m) (rscEvenPureCXCircuit m)).matrix
  let U4 := cxLayerMatrix (rscOddCleanupCX m)
  let H5 := (hadamardLayerOfList (rscOddXSites m).toList).matrix
  have hMat : (rscOddFullCircuit m).matrix = H5 * (U4 * (U3 * U12)) := by
    simp only [rscOddFullCircuit_eq, LayeredCircuit.matrix_append, LayeredCircuit.matrix_cons,
      LayeredCircuit.matrix_nil, Matrix.one_mul, hm1, hm2, hm4, U12, U3, U4, H5,
      cxLayerMatrix_append, Matrix.mul_assoc]
  rw [hMat, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, rscHamiltonian_eq]
  have hassoc : ∀ M : Matrix (RscQubit (2 * m + 1) → Bool) (RscQubit (2 * m + 1) → Bool) ℂ,
      H5 * (U4 * (U3 * U12)) * M * (U12ᴴ * U3ᴴ * U4ᴴ * H5ᴴ) =
        H5 * (U4 * (U3 * (U12 * M * U12ᴴ) * U3ᴴ) * U4ᴴ) * H5ᴴ := fun _ ↦ by
    simp [Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_add, Matrix.add_mul, rscOddStage4_X m, rscOddStage4_Z m hm,
    Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  have hHX : ∑ q ∈ rscOddXSites m, H5 * pauliXAt q * H5ᴴ = ∑ q ∈ rscOddXSites m, pauliZAt q :=
    Finset.sum_congr rfl fun q hq ↦ by
      rw [pauliXAt_eq_pauliXPow, pauliZAt_eq_pauliZPow]
      refine hadamardLayerOfList_conj_pauliXPow (Finset.nodup_toList _) fun r hr ↦ ?_
      by_cases hrq : r = q
      · exact hrq ▸ Finset.mem_toList.mpr hq
      · rw [bool_single_eq_false hrq] at hr; cases hr
  have hHZ : ∑ q ∈ (rscOddXSites m)ᶜ.erase (rscOddCenter m), H5 * pauliZAt q * H5ᴴ =
      ∑ q ∈ (rscOddXSites m)ᶜ.erase (rscOddCenter m), pauliZAt q :=
    Finset.sum_congr rfl fun q hq ↦ by
      rw [pauliZAt_eq_pauliZPow]
      refine hadamardLayerOfList_conj_pauliZPow_of_disjoint fun r hr ↦ ?_
      have hqX : q ∉ rscOddXSites m := Finset.mem_compl.mp (Finset.mem_of_mem_erase hq)
      have hrX : r ∈ rscOddXSites m := Finset.mem_toList.mp hr
      exact bool_single_eq_false fun h ↦ hqX (h ▸ hrX)
  rw [hHX, hHZ, ← neg_add]
  have hdisj : Disjoint (rscOddXSites m) ((rscOddXSites m)ᶜ.erase (rscOddCenter m)) :=
    Finset.disjoint_left.mpr fun q h1 h2 ↦ Finset.mem_compl.mp (Finset.mem_of_mem_erase h2) h1
  rw [← Finset.sum_union hdisj, uniformMagneticField_eq]
  congr 1; congr 1; ext q
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_compl, Finset.mem_univ, and_true]
  have hCnot : rscOddCenter m ∉ rscOddXSites m := by
    rw [mem_rscOddXSites, rscOddCenter_eq]; dsimp; omega
  by_cases hqC : q = rscOddCenter m
  · subst hqC; simp [hCnot]
  · simp [hqC, em]

end OddRotatedSurfaceCode

section UnifiedRotatedSurfaceCodeTheorem1

/-- Logical center qubit `((L + 1) / 2, (L + 1) / 2)` of the `L × L` rotated surface code for
every `L ≥ 1`. -/
def rscLogicalQubit (L : ℕ) : RscQubit L :=
  (⟨(L + 1) / 2, by omega⟩, ⟨(L + 1) / 2, by omega⟩)

/-- Unified `O(L)`-depth Manhattan-distance-`≤ 2` decoupling-to-magnetic-field circuit for the
`L × L` rotated surface code for every `L : ℕ` (`main.tex:66-68, 196-236`). -/
noncomputable def rscFullCircuit : (L : ℕ) → LayeredCircuit (RscQubit L)
  | 0 => []
  | 1 => rscOneCircuit
  | L + 2 =>
    if h : (L + 2) % 2 = 0 then
      (show 2 * ((L + 2) / 2) = L + 2 by omega) ▸ rscEvenFullCircuit ((L + 2) / 2)
    else
      (show 2 * ((L + 2) / 2) + 1 = L + 2 by omega) ▸ rscOddFullCircuit ((L + 2) / 2)

/-- **Theorem 1 (Rotated Surface Code, all `L ≥ 1`, `main.tex:66-68, 196-236`)**: for every
`L ≥ 1`, `rscFullCircuit L` is a strict disjoint-qubit circuit of depth `≤ 3 * L + 9` and
Manhattan locality `rscDist ≤ 2` that conjugates `rscHamiltonian L` to the uncoupled uniform
magnetic field `uniformMagneticField (Finset.univ.erase (rscLogicalQubit L))` on `(L + 1)² - 1`
qubits (leaving the single logical qubit `rscLogicalQubit L` completely decoupled). -/
theorem rsc_local_decoupling_to_magnetic_field (L : ℕ) (hL : 1 ≤ L) :
    IsValidLayeredCircuit (rscFullCircuit L) ∧
    (rscFullCircuit L).depth ≤ 3 * L + 9 ∧
    IsLocalLayeredCircuit rscDist 2 (rscFullCircuit L) ∧
    (rscFullCircuit L).matrix * rscHamiltonian L * (rscFullCircuit L).matrixᴴ =
      uniformMagneticField (Finset.univ.erase (rscLogicalQubit L)) := by
  match L, hL with
  | 1, _ =>
    obtain ⟨hv, hd, hl, hm⟩ := rscOneCircuit_conj_hamiltonian
    have hl2 : IsLocalLayeredCircuit rscDist 2 rscOneCircuit := by
      rw [isLocalLayeredCircuit_iff] at hl ⊢; intro L hL g hg q₁ q₂ hne U hEq
      exact le_trans (hl L hL g hg q₁ q₂ hne U hEq) (by decide)
    exact ⟨hv, by rw [rscFullCircuit, hd]; omega, hl2, hm⟩
  | L + 2, _ =>
    by_cases heven : (L + 2) % 2 = 0
    · have hEq : 2 * ((L + 2) / 2) = L + 2 := by omega
      have hm1 : 1 ≤ (L + 2) / 2 := by omega
      have hcirc : rscFullCircuit (L + 2) = hEq ▸ rscEvenFullCircuit ((L + 2) / 2) := by
        rw [rscFullCircuit, dite_eq_left heven]
      rw [hcirc]
      clear hcirc heven
      generalize (L + 2) / 2 = m at hm1 hEq ⊢
      generalize L + 2 = N at hEq ⊢
      subst hEq; dsimp only
      obtain ⟨hv, hd, hl, hm⟩ := rscEvenFullCircuit_conj_hamiltonian m hm1
      have hQ : rscLogicalQubit (2 * m) = rscEvenCenter m := by
        ext <;> simp [rscLogicalQubit, rscEvenCenter_eq] <;> omega
      exact ⟨hv, by omega, hl, by simpa [hQ] using hm⟩
    · have hEq : 2 * ((L + 2) / 2) + 1 = L + 2 := by omega
      have hm1 : 1 ≤ (L + 2) / 2 := by omega
      have hcirc : rscFullCircuit (L + 2) = hEq ▸ rscOddFullCircuit ((L + 2) / 2) := by
        rw [rscFullCircuit, dite_eq_right heven]
      rw [hcirc]
      clear hcirc heven
      generalize (L + 2) / 2 = m at hm1 hEq ⊢
      generalize L + 2 = N at hEq ⊢
      subst hEq; dsimp only
      obtain ⟨hv, hd, hl, hm⟩ := rscOddFullCircuit_conj_hamiltonian m hm1
      have hQ : rscLogicalQubit (2 * m + 1) = rscOddCenter m := by
        ext <;> simp [rscLogicalQubit, rscOddCenter_eq] <;> omega
      exact ⟨hv, by omega, hl, by simpa [hQ] using hm⟩

/-- **Exact Local Hybrid Gibbs Sampling of the Rotated Surface Code (Theorem 1 + Appendix A,
`main.tex:66-68, 210, 236`)**: for every `L ≥ 1` and every inverse temperature `β : ℝ`, depth-1
single-qubit `R_Y` pre-processing, simultaneous computational-basis measurement, and strict
disjoint-qubit Manhattan-distance-`≤ 2` post-processing `(rscFullCircuit L).adjoint` (depth
`≤ 3 * L + 9`) prepares the exact thermal Gibbs state `gibbsDensity (rscHamiltonian L) β`. -/
theorem rsc_local_gibbs_sampling (L : ℕ) (hL : 1 ≤ L) (β : ℝ) :
    gibbsSampleState [ryMagneticFieldLayer (Finset.univ.erase (rscLogicalQubit L)) β]
        (rscFullCircuit L).adjoint =
      gibbsDensity (rscHamiltonian L) β := by
  obtain ⟨_, _, _, hconj⟩ := rsc_local_decoupling_to_magnetic_field L hL
  have hU := (rscFullCircuit L).matrix_mem_unitaryGroup
  have hUHU : (rscFullCircuit L).matrixᴴ * (rscFullCircuit L).matrix = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hHerm : (rscHamiltonian L).IsHermitian := by
    have hUMF := uniformMagneticField_isHermitian (Finset.univ.erase (rscLogicalQubit L))
    have hH : rscHamiltonian L =
        (rscFullCircuit L).matrixᴴ *
          uniformMagneticField (Finset.univ.erase (rscLogicalQubit L)) *
          (rscFullCircuit L).matrix := by
      rw [← hconj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUHU, Matrix.one_mul,
        Matrix.mul_assoc, hUHU, Matrix.mul_one]
    rw [hH, Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hUMF.eq, Matrix.mul_assoc]
  have hAdj : gibbsSampleState [ryMagneticFieldLayer (Finset.univ.erase (rscLogicalQubit L)) β]
        (rscFullCircuit L).adjoint =
      (rscFullCircuit L).matrixᴴ *
        gibbsSampleState [ryMagneticFieldLayer (Finset.univ.erase (rscLogicalQubit L)) β] [] *
        (rscFullCircuit L).matrix := by
    rw [gibbsSampleState_eq, gibbsSampleState_eq, LayeredCircuit.matrix_adjoint,
      LayeredCircuit.matrix_nil, conjTranspose_one, conjTranspose_conjTranspose, Matrix.one_mul,
      Matrix.mul_one]
  rw [hAdj, gibbsSampleState_uniformMagneticField, ← hconj,
    ← gibbsDensity_conj_unitary hHerm β hU, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUHU,
    Matrix.one_mul, Matrix.mul_assoc, hUHU, Matrix.mul_one]

end UnifiedRotatedSurfaceCodeTheorem1

end Papers.arxiv_2511_10839
