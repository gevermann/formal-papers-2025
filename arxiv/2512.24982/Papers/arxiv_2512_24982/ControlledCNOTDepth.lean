module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac H. Kim, Tuomas Laakkonen, "Any
   Clifford+T circuit can be controlled with constant T-depth overhead", arXiv:2512.24982,
   https://arxiv.org/abs/2512.24982. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24982.ToggleDetection

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Constant Toffoli-Depth Controlled CNOT Circuits (Lemma 4 and Theorem 3)

This module formalizes Lemma 4 (`thm:shiftdepth`) and Theorem 3 (`thm:ctrlcnotlowdepth`) of
Section 3.2 of Isaac H. Kim and Tuomas Laakkonen, *"Any Clifford+T circuit can be controlled with
constant T-depth overhead"* (`arXiv:2512.24982`).

## Main results

- `controlled_cyclic_shift_depth`: Lemma 4 (`thm:shiftdepth`), Toffoli-depth `≤ 8` and
  Toffoli-count `≤ 2(n - 1)`.
- `controlled_cnot_constant_depth_of_rcf`, `controlled_cnot_constant_depth`: Theorem 3
  (`thm:ctrlcnotlowdepth`), Toffoli-depth `≤ 12` and Toffoli-count `≤ 2(n - c') ≤ 2n`.
-/

public section

namespace Papers.arxiv_2512_24982

open Cslib.Quantum Matrix Finset
open scoped Polynomial

/-! ### Lemma 4 (`thm:shiftdepth`): Constant Toffoli-depth controlled cyclic shift -/

private theorem swapGate_mul_self : swapGate * swapGate = 1 := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply]
  let z0 : Fin 2 → Bool := fun i ↦ if i = 0 then x 1 else x 0
  rw [Finset.sum_eq_single z0]
  · simp only [swapGate_apply, z0]
    have hiff : (y 0 = x 0 ∧ y 1 = x 1) ↔ y = x := by simp [funext_iff, Fin.forall_fin_two]
    simp [hiff]
  · intro z _ hz
    simp only [swapGate_apply]
    have hne : ¬(z 0 = x 1 ∧ z 1 = x 0) := fun ⟨h0, h1⟩ ↦ hz (by
      funext i; fin_cases i <;> simp [z0, h0, h1])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ z0) h

private theorem cnot_mul_self : Gate.cnot * Gate.cnot = 1 := by
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply]
  let z0 : Fin 2 → Bool := Function.update x 1 (x 1 ^^ x 0)
  rw [Finset.sum_eq_single z0]
  · simp only [Gate.cnot_apply, z0, ↓reduceIte, mul_one]
    have hinv : Function.update (Function.update x 1 (x 1 ^^ x 0)) 1
        ((Function.update x 1 (x 1 ^^ x 0)) 1 ^^ (Function.update x 1 (x 1 ^^ x 0)) 0) = x := by
      funext i; fin_cases i <;> simp [Function.update_self, Function.update_of_ne]
    rw [hinv]
  · intro z _ hz
    simp only [Gate.cnot_apply, z0] at hz ⊢
    rw [ite_eq_right hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ z0) h

private theorem toffoli_eq_controlled_cnot :
    Gate.toffoli = controlledUnitary Gate.cnot := by
  have h1 := placedToffoli_eq_controlled_cnot (n := 2) 0 1 (by decide)
  have hL : (placedToffoli (0 : Fin 3) (0 : Fin 2).succ (1 : Fin 2).succ
      (by decide) (by decide) (by decide)).matrix = Gate.toffoli := by
    apply Subtype.ext; ext y x
    rw [placedToffoli_matrix_apply]
    have htof : (Gate.toffoli : Matrix _ _ ℂ) y x =
        if y = Function.update x 2 (x 2 ^^ (x 0 && x 1)) then 1 else 0 := Gate.ofPerm_apply _ y x
    exact htof.symm
  have hR : (placedCNOT (0 : Fin 2) 1 (by decide)).matrix = Gate.cnot := by
    apply Subtype.ext; ext y x
    rw [placedCNOT_matrix_apply, Gate.cnot_apply]
  rwa [hL, hR] at h1

private lemma prod_swap_pairs_target {d : ℕ} (ps : List (Fin d × Fin d))
    (hne : ∀ p ∈ ps, p.1 ≠ p.2)
    (hts : ∀ t ∈ (ps.attach.map fun x ↦
      (wire2 x.1.1 x.1.2 (hne x.1 x.2)).trans (targetEmb d)), ∀ i, t i ≠ (0 : Fin (d + 1))) :
    ((ps.attach.map fun x ↦
        (wire2 x.1.1 x.1.2 (hne x.1 x.2)).trans (targetEmb d)).attach.map fun x ↦
      place (consEmb (0 : Fin (d + 1)) x.1 (hts x.1 x.2)) (controlledUnitary swapGate)).prod =
    controlledUnitary (cnotUnitary (permGL ((ps.map fun p ↦ Equiv.swap p.1 p.2).prod))) := by
  induction ps with
  | nil =>
    rw [List.map_nil, List.prod_nil, permGL_one, cnotUnitary_one, controlledUnitary_one]; rfl
  | cons p ps ih =>
    have hcons : ((p :: ps).attach.map fun x ↦
        (wire2 x.1.1 x.1.2 (hne x.1 x.2)).trans (targetEmb d)) =
        (wire2 p.1 p.2 (hne p List.mem_cons_self)).trans (targetEmb d) ::
        (ps.attach.map fun x ↦
          (wire2 x.1.1 x.1.2 (hne x.1 (List.mem_cons_of_mem _ x.2))).trans (targetEmb d)) := by
      simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    have hsplit : ∀ (a : Fin 2 ↪ Fin (d + 1)) (l : List (Fin 2 ↪ Fin (d + 1)))
        (h : ∀ t ∈ a :: l, ∀ i, t i ≠ (0 : Fin (d + 1))),
        ((a :: l).attach.map fun x ↦
          place (consEmb (0 : Fin (d + 1)) x.1 (h x.1 x.2)) (controlledUnitary swapGate)).prod =
        place (consEmb (0 : Fin (d + 1)) a (h a List.mem_cons_self))
          (controlledUnitary swapGate) *
        (l.attach.map fun x ↦
          place (consEmb (0 : Fin (d + 1)) x.1 (h x.1 (List.mem_cons_of_mem _ x.2)))
            (controlledUnitary swapGate)).prod := fun _ _ _ ↦ by
      simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, List.prod_cons]
    have hEq : (((p :: ps).attach.map fun x ↦
          (wire2 x.1.1 x.1.2 (hne x.1 x.2)).trans (targetEmb d)).attach.map fun x ↦
        place (consEmb (0 : Fin (d + 1)) x.1 (hts x.1 x.2)) (controlledUnitary swapGate)).prod =
        place (consEmb (0 : Fin (d + 1))
            ((wire2 p.1 p.2 (hne p List.mem_cons_self)).trans (targetEmb d))
            (hts _ (by rw [hcons]; exact List.mem_cons_self)))
          (controlledUnitary swapGate) *
        ((ps.attach.map fun x ↦
            (wire2 x.1.1 x.1.2 (hne x.1 (List.mem_cons_of_mem _ x.2))).trans
              (targetEmb d)).attach.map fun x ↦
          place (consEmb (0 : Fin (d + 1)) x.1
              (hts x.1 (by rw [hcons]; exact List.mem_cons_of_mem _ x.2)))
            (controlledUnitary swapGate)).prod := by
      generalize hgen : ((p :: ps).attach.map fun x ↦
        (wire2 x.1.1 x.1.2 (hne x.1 x.2)).trans (targetEmb d)) = L at hts hcons ⊢
      subst hcons
      exact hsplit _ _ hts
    rw [hEq, place_consEmb_controlledUnitary,
      ← cnotUnitary_permGL_swap p.1 p.2 (hne p List.mem_cons_self),
      ih (fun q hq ↦ hne q (List.mem_cons_of_mem _ hq))
        (fun t ht ↦ hts t (by rw [hcons]; exact List.mem_cons_of_mem _ ht)),
      ← controlledUnitary_mul, ← cnotUnitary_mul, ← permGL_mul, List.map_cons, List.prod_cons]

/-- Controlled reversal layer `c(revPerm d m hm)` implemented in Toffoli-depth `≤ 4` and
Toffoli-count `≤ 2 * (m / 2)` without ancillas via Lemma 3. -/
private theorem controlled_revPerm_depth (d m : ℕ) (hm : m ≤ d) :
    ∃ W : Circuit (d + 1),
      Circuit.IsOver cliffordToffoliGateSet W ∧
      Circuit.matrix W = controlledUnitary (cnotUnitary (permGL (revPerm d m hm))) ∧
      toffoliDepth W ≤ 4 ∧
      toffoliCount W ≤ 2 * (m / 2) := by
  let cV : Circuit 3 := circuitCSwap (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
  have hcV_over : Circuit.IsOver cliffordToffoliGateSet cV := circuitCSwap_isOver _ _ _ _ _ _
  have hcV_mat : Circuit.matrix cV = controlledUnitary swapGate := by
    rw [circuitCSwap_matrix]
    apply Subtype.ext; ext y x
    rw [place_apply]
    have hw : wire3 (0 : Fin 3) 1 2 (by decide) (by decide) (by decide) =
        Function.Embedding.refl (Fin 3) := by
      ext i; fin_cases i <;> rfl
    have htriv : ∀ j : Fin 3,
        (¬∃ i : Fin 3, wire3 (0 : Fin 3) 1 2 (by decide) (by decide) (by decide) i = j) →
          y j = x j := fun j hj ↦ absurd ⟨j, by fin_cases j <;> rfl⟩ hj
    rw [ite_eq_left htriv, hw]; rfl
  have hcV_dep : toffoliDepth cV = 1 := circuitCSwap_toffoliDepth _ _ _ _ _ _
  have hcV_cnt : toffoliCount cV = 1 := circuitCSwap_toffoliCount _ _ _ _ _ _
  let ts : List (Fin 2 ↪ Fin (d + 1)) :=
    (revSwapPairs d m hm).attach.map fun x ↦
      (wire2 x.1.1 x.1.2 (revSwapPairs_ne hm x.2)).trans (targetEmb d)
  have hc : ∀ t ∈ ts, ∀ i, t i ≠ (0 : Fin (d + 1)) := by
    intro t ht i
    obtain ⟨⟨p, hp⟩, _, rfl⟩ := List.mem_map.mp ht
    exact Fin.succ_ne_zero _
  have hpw : ts.Pairwise fun t₁ t₂ ↦ ∀ i j, t₁ i ≠ t₂ j := by
    unfold ts
    rw [List.pairwise_map]
    have hpw_att : (revSwapPairs d m hm).attach.Pairwise fun a b ↦
        a.1.1 ≠ b.1.1 ∧ a.1.1 ≠ b.1.2 ∧ a.1.2 ≠ b.1.1 ∧ a.1.2 ≠ b.1.2 := by
      have hval : (revSwapPairs d m hm).attach.map (fun x ↦ x.1) = revSwapPairs d m hm := by
        simpa only [id_eq, List.map_id] using
          List.attach_map_val (l := revSwapPairs d m hm) (f := id)
      exact List.pairwise_map.mp (by rw [hval]; exact revSwapPairs_pairwise_disjoint hm)
    refine hpw_att.imp ?_
    rintro ⟨p, hp⟩ ⟨q, hq⟩ ⟨h11, h12, h21, h22⟩ i j h
    have h' := Fin.succ_injective _ h
    fin_cases i <;> fin_cases j <;> simp_all [wire2_zero, wire2_one]
  obtain ⟨W, hW_over, hW_mat, hW_dep, hW_cnt, _⟩ :=
    toggle_hermitian_list_no_ancilla (by omega : 1 ≤ 2) swapGate swapGate_mul_self
      (cnotGateSet_subset_clifford.trans cliffordGateSet_subset_cliffordToffoli)
      disjoint_cnot_toffoliOnly
      cV hcV_over hcV_mat (0 : Fin (d + 1)) ts hc hpw
  refine ⟨W, hW_over, ?_, ?_, ?_⟩
  · rw [hW_mat, ← prod_swap_revSwapPairs hm]
    exact prod_swap_pairs_target (revSwapPairs d m hm) (fun p hp ↦ revSwapPairs_ne hm hp) hc
  · change gateDepth toffoliOnlySet W ≤ 4
    have hd1 : gateDepth toffoliOnlySet cV = 1 := hcV_dep
    omega
  · change gateCount toffoliOnlySet W ≤ 2 * (m / 2)
    have hc1 : gateCount toffoliOnlySet cV = 1 := hcV_cnt
    have hlen : ts.length = m / 2 := by simp [ts, revSwapPairs_length]
    rw [hc1, hlen, mul_one] at hW_cnt
    exact hW_cnt

/-- **Lemma 4 (`thm:shiftdepth`)**: A controlled cyclic shift of `n` qubits (`n ≥ 1`) can be
implemented without ancillas over `cliffordToffoliGateSet` with Toffoli-depth at most `8` and
Toffoli-count at most `2 * (n - 1)`. -/
theorem controlled_cyclic_shift_depth {n : ℕ} (hn : 1 ≤ n) :
    ∃ W : Circuit (n + 1),
      Circuit.IsOver cliffordToffoliGateSet W ∧
      Circuit.matrix W = controlledUnitary (cnotUnitary (permGL (cyclicShiftPerm n))) ∧
      toffoliDepth W ≤ 8 ∧
      toffoliCount W ≤ 2 * (n - 1) := by
  obtain ⟨W1, h1_over, h1_mat, h1_dep, h1_cnt⟩ :=
    controlled_revPerm_depth n (n - 1) (Nat.sub_le n 1)
  obtain ⟨W2, h2_over, h2_mat, h2_dep, h2_cnt⟩ := controlled_revPerm_depth n n le_rfl
  refine ⟨W1 ++ W2, isOver_append h1_over h2_over, ?_, ?_, ?_⟩
  · rw [Circuit.matrix_append, h2_mat, h1_mat, ← controlledUnitary_mul, ← cnotUnitary_mul,
      ← permGL_mul, revPerm_mul_revPerm_eq_cyclicShift hn]
  · exact le_trans (gateDepth_append_le toffoliOnlySet W1 W2) (by
      have d1 : gateDepth toffoliOnlySet W1 ≤ 4 := h1_dep
      have d2 : gateDepth toffoliOnlySet W2 ≤ 4 := h2_dep
      omega)
  · rw [toffoliCount_append]
    omega

/-! ### Theorem 3 (`thm:ctrlcnotlowdepth`): Constant Toffoli-depth controlled CNOT circuits -/

/-- For a `1 × 1` companion block of an invertible binary matrix (`f.coeff 0 = 1`), `C_f = I_1`. -/
private theorem companionGL_one_eq_one (f : (ZMod 2)[X]) (hf0 : f.coeff 0 = 1) :
    companionGL 1 f le_rfl hf0 = 1 := by
  apply Units.ext
  ext i j
  have hi : i = 0 := Fin.eq_zero i
  have hj : j = 0 := Fin.eq_zero j
  subst hi; subst hj
  have hneg : -(1 : ZMod 2) = 1 := rfl
  simp [companionGL_val, companionMatrix_apply, hf0, hneg]

private lemma prod_swap_pairs_block {n m : ℕ} (r : Fin m → ℕ) (hsum : ∑ k, r k = n)
    (k : Fin m) (ps : List (Fin (r k) × Fin (r k))) (hne : ∀ p ∈ ps, p.1 ≠ p.2)
    (h0 : ∀ t ∈ (ps.attach.map fun x ↦
      ((wire2 x.1.1 x.1.2 (hne x.1 x.2)).trans (blockEmb r hsum k)).trans (targetEmb n)),
      ∀ i, t i ≠ (0 : Fin (n + 1))) :
    ((ps.attach.map fun x ↦
      ((wire2 x.1.1 x.1.2 (hne x.1 x.2)).trans (blockEmb r hsum k)).trans (targetEmb n)).attach.map
      fun x ↦ place (consEmb (0 : Fin (n + 1)) x.1 (h0 x.1 x.2))
        (controlledUnitary swapGate)).prod =
    controlledUnitary (cnotUnitary (blockEmbedGL r hsum k
      (permGL ((ps.map fun p ↦ Equiv.swap p.1 p.2).prod)))) := by
  induction ps with
  | nil =>
    have h1 : blockEmbedGL r hsum k (1 : GL (Fin (r k)) (ZMod 2)) = 1 := by
      rw [← cnotUnitary_injective.eq_iff, ← place_blockEmb_cnotUnitary]
      simp [cnotUnitary_one]
    simp only [List.map_nil, List.prod_nil, permGL_one, h1, cnotUnitary_one,
      controlledUnitary_one]; rfl
  | cons p ps ih =>
    have hcons : ((p :: ps).attach.map fun x ↦
        ((wire2 x.1.1 x.1.2 (hne x.1 x.2)).trans (blockEmb r hsum k)).trans (targetEmb n)) =
        ((wire2 p.1 p.2 (hne p List.mem_cons_self)).trans (blockEmb r hsum k)).trans (targetEmb n)
        :: (ps.attach.map fun x ↦
          ((wire2 x.1.1 x.1.2 (hne x.1 (List.mem_cons_of_mem _ x.2))).trans
            (blockEmb r hsum k)).trans (targetEmb n)) := by
      simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    have hsplit : ∀ (a : Fin 2 ↪ Fin (n + 1)) (l : List (Fin 2 ↪ Fin (n + 1)))
        (h : ∀ t ∈ a :: l, ∀ i, t i ≠ (0 : Fin (n + 1))),
        ((a :: l).attach.map fun x ↦
          place (consEmb (0 : Fin (n + 1)) x.1 (h x.1 x.2)) (controlledUnitary swapGate)).prod =
        place (consEmb (0 : Fin (n + 1)) a (h a List.mem_cons_self))
          (controlledUnitary swapGate) *
        (l.attach.map fun x ↦
          place (consEmb (0 : Fin (n + 1)) x.1 (h x.1 (List.mem_cons_of_mem _ x.2)))
            (controlledUnitary swapGate)).prod := fun _ _ _ ↦ by
      simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, List.prod_cons]
    have hEq : (((p :: ps).attach.map fun x ↦
          ((wire2 x.1.1 x.1.2 (hne x.1 x.2)).trans (blockEmb r hsum k)).trans
            (targetEmb n)).attach.map fun x ↦
        place (consEmb (0 : Fin (n + 1)) x.1 (h0 x.1 x.2)) (controlledUnitary swapGate)).prod =
        place (consEmb (0 : Fin (n + 1))
            (((wire2 p.1 p.2 (hne p List.mem_cons_self)).trans (blockEmb r hsum k)).trans
              (targetEmb n))
            (h0 _ (by rw [hcons]; exact List.mem_cons_self)))
          (controlledUnitary swapGate) *
        ((ps.attach.map fun x ↦
            ((wire2 x.1.1 x.1.2 (hne x.1 (List.mem_cons_of_mem _ x.2))).trans
              (blockEmb r hsum k)).trans (targetEmb n)).attach.map fun x ↦
          place (consEmb (0 : Fin (n + 1)) x.1
              (h0 x.1 (by rw [hcons]; exact List.mem_cons_of_mem _ x.2)))
            (controlledUnitary swapGate)).prod := by
      generalize hgen : ((p :: ps).attach.map fun x ↦
        ((wire2 x.1.1 x.1.2 (hne x.1 x.2)).trans (blockEmb r hsum k)).trans (targetEmb n)) = L
        at h0 hcons ⊢
      subst hcons
      exact hsplit _ _ h0
    have hstep : place (consEmb (0 : Fin (n + 1))
          (((wire2 p.1 p.2 (hne p List.mem_cons_self)).trans (blockEmb r hsum k)).trans
            (targetEmb n))
          (h0 _ (by rw [hcons]; exact List.mem_cons_self))) (controlledUnitary swapGate) =
        controlledUnitary (cnotUnitary (blockEmbedGL r hsum k
          (permGL (Equiv.swap p.1 p.2)))) := by
      rw [← place_blockEmb_cnotUnitary,
        cnotUnitary_permGL_swap p.1 p.2 (hne p List.mem_cons_self),
        ← place_trans, ← place_consEmb_controlledUnitary]
    rw [hEq, hstep,
      ih (fun q hq ↦ hne q (List.mem_cons_of_mem _ hq))
        (fun t ht ↦ h0 t (by rw [hcons]; exact List.mem_cons_of_mem _ ht)),
      ← controlledUnitary_mul, ← cnotUnitary_mul, List.map_cons, List.prod_cons]
    congr 2
    rw [← cnotUnitary_injective.eq_iff, cnotUnitary_mul, ← place_blockEmb_cnotUnitary,
      ← place_blockEmb_cnotUnitary, ← map_mul, ← cnotUnitary_mul, ← permGL_mul,
      place_blockEmb_cnotUnitary]

/-- Generic gate-set version of Theorem 3: given any gate set `B` containing `cnotGateSet`, any
costly gate set `G` disjoint from `cnotGateSet`, and 3-qubit implementations `cSwapG`, `cTofG` of
Fredkin (`c(SWAP)`) and Toffoli (`c(CNOT)`), implements `c(U_A)` without ancillas over `B` with
`gateDepth G W ≤ 8 * gateDepth G cSwapG + 4 * gateDepth G cTofG` and
`gateCount G W ≤ 2 * (n - c') * max (gateCount G cSwapG) (gateCount G cTofG)`. -/
theorem controlled_cnot_constant_depth_generic {n : ℕ}
    {B G : Set (Σ k, Gate k)} (hCNOT_B : cnotGateSet ⊆ B) (hdisjG : Disjoint cnotGateSet G)
    (cSwapG cTofG : Circuit 3)
    (hcSwap_over : Circuit.IsOver B cSwapG)
    (hcSwap_mat : Circuit.matrix cSwapG = controlledUnitary swapGate)
    (hcTof_over : Circuit.IsOver B cTofG)
    (hcTof_mat : Circuit.matrix cTofG = controlledUnitary Gate.cnot)
    (A : GL (Fin n) (ZMod 2)) (rcf : PrimaryRCF A.val) :
    let c' := (Finset.univ.filter fun i : Fin rcf.numBlocks ↦
      (rcf.irred i ^ rcf.exp i).natDegree = 1).card
    ∃ W : Circuit (n + 1),
      Circuit.IsOver B W ∧
      Circuit.matrix W = controlledUnitary (cnotUnitary A) ∧
      gateDepth G W ≤ 8 * gateDepth G cSwapG + 4 * gateDepth G cTofG ∧
      gateCount G W ≤ 2 * (n - c') * max (gateCount G cSwapG) (gateCount G cTofG) := by
  classical
  intro c'
  let r : Fin rcf.numBlocks → ℕ := fun k ↦ (rcf.irred k ^ rcf.exp k).natDegree
  have hr_pos (k : Fin rcf.numBlocks) : 1 ≤ r k := by
    dsimp only [r]
    rw [(rcf.irred_monic k).natDegree_pow]
    have hq1 : 1 ≤ (rcf.irred k).natDegree := by
      by_contra h0
      exact (rcf.irred_irreducible k).not_isUnit
        (Polynomial.eq_one_of_monic_natDegree_zero (rcf.irred_monic k)
          (Nat.eq_zero_of_not_pos h0) ▸ isUnit_one)
    exact Nat.mul_pos (rcf.exp_pos k) hq1
  let blockGL (k : Fin rcf.numBlocks) : GL (Fin (r k)) (ZMod 2) :=
    companionGL (r k) (rcf.irred k ^ rcf.exp k) (hr_pos k) (rcf.coeff_zero_eq_one_of_gl A k)
  -- For each block `k`, extract `Q_k`, optional target `j_k > 0`, and factorization:
  -- `blockGL k = (if r k = 1 then 1 else R_k * S_{r k})`.
  have hfac_blk (k : Fin rcf.numBlocks) :
      ∃ (Q : GL (Fin (r k)) (ZMod 2)) (opt : Option {j : Fin (r k) // 0 < j.1}),
        blockGL k =
          Q * (match opt with
                | none => 1
                | some ⟨j, hj⟩ =>
                  cnotTransvection ⟨0, hr_pos k⟩ j
                    (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)) * Q⁻¹ *
          (if r k = 1 then 1 else permGL (cyclicShiftPerm (r k))) ∧
        (r k = 1 → opt = none) := by
    by_cases hr1 : r k = 1
    · refine ⟨1, none, ?_, fun _ ↦ rfl⟩
      simp only [hr1, ↓reduceIte, mul_one, inv_one]
      have h1 : ∀ (m : ℕ) (hm : m = 1) (f : (ZMod 2)[X]) (hpos : 1 ≤ m) (hf0 : f.coeff 0 = 1),
          companionGL m f hpos hf0 = 1 := by
        intro m hm f hpos hf0; subst hm; exact companionGL_one_eq_one f hf0
      exact h1 (r k) hr1 _ (hr_pos k) (rcf.coeff_zero_eq_one_of_gl A k)
    · rcases companionGL_factor (rcf.irred k ^ rcf.exp k) (hr_pos k)
        (rcf.coeff_zero_eq_one_of_gl A k) with ⟨j, hj_pos, _, Q, hfac⟩ | ⟨_, hfac⟩
      · exact ⟨Q, some ⟨j, hj_pos⟩, by simpa [hr1, blockGL] using hfac, fun h ↦ absurd h hr1⟩
      · exact ⟨1, none, by simpa [hr1, blockGL] using hfac, fun h ↦ absurd h hr1⟩
  choose Qblk optBlk hfac_eq hopt_one using hfac_blk
  -- Helper: lift a `Fin 2 ↪ Fin (r k)` embedding from block `k` into `Fin (n + 1)` target wires.
  let liftBlk (k : Fin rcf.numBlocks) (e : Fin 2 ↪ Fin (r k)) : Fin 2 ↪ Fin (n + 1) :=
    (e.trans (blockEmb r rcf.sum_deg k)).trans (targetEmb n)
  have hlift_ne0 (k : Fin rcf.numBlocks) (e : Fin 2 ↪ Fin (r k)) (i : Fin 2) :
      liftBlk k e i ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero _
  -- Collect all swap embeddings for `revPerm (r k) (r k - 1)` across all `r k ≥ 2` blocks.
  let rev1Embs (k : Fin rcf.numBlocks) : List (Fin 2 ↪ Fin (n + 1)) :=
    if r k = 1 then []
    else (revSwapPairs (r k) (r k - 1) (Nat.sub_le _ 1)).attach.map fun ⟨p, hp⟩ ↦
      liftBlk k (wire2 p.1 p.2 (revSwapPairs_ne (Nat.sub_le _ 1) hp))
  let rev2Embs (k : Fin rcf.numBlocks) : List (Fin 2 ↪ Fin (n + 1)) :=
    if r k = 1 then []
    else (revSwapPairs (r k) (r k) le_rfl).attach.map fun ⟨p, hp⟩ ↦
      liftBlk k (wire2 p.1 p.2 (revSwapPairs_ne le_rfl hp))
  let cnotEmbs (k : Fin rcf.numBlocks) : List (Fin 2 ↪ Fin (n + 1)) :=
    match optBlk k with
    | none => []
    | some ⟨j, hj⟩ =>
      [liftBlk k (wire2 ⟨0, hr_pos k⟩ j
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega))]
  let allRev1 : List (Fin 2 ↪ Fin (n + 1)) := ((List.finRange rcf.numBlocks).map rev1Embs).flatten
  let allRev2 : List (Fin 2 ↪ Fin (n + 1)) := ((List.finRange rcf.numBlocks).map rev2Embs).flatten
  let allCNOT : List (Fin 2 ↪ Fin (n + 1)) := ((List.finRange rcf.numBlocks).map cnotEmbs).flatten
  -- General helper: flattening per-block lists of `liftBlk k _` embeddings yields a pairwise
  -- disjoint list!
  have hpw_blocks : ∀ (f : ∀ k : Fin rcf.numBlocks, List (Fin 2 ↪ Fin (r k)))
      (hf_pw : ∀ k, (f k).Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j),
      (((List.finRange rcf.numBlocks).map fun k ↦ (f k).map (liftBlk k)).flatten).Pairwise
        fun t₁ t₂ ↦ ∀ i j, t₁ i ≠ t₂ j := by
    intro f hf_pw
    have haux : ∀ (l : List (Fin rcf.numBlocks)), l.Nodup →
        ((l.map fun k ↦ (f k).map (liftBlk k)).flatten).Pairwise fun t₁ t₂ ↦ ∀ i j, t₁ i ≠
          t₂ j := by
      intro l; induction l with
      | nil => intro _; simp
      | cons k l ihl =>
        intro hnd
        obtain ⟨hknl, hlnd⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, List.flatten_cons, List.pairwise_append]
        refine ⟨?_, ihl hlnd, ?_⟩
        · rw [List.pairwise_map]
          exact (hf_pw k).imp fun {e₁ e₂} h i j hEq ↦
            h i j ((blockEmb r rcf.sum_deg k).injective (Fin.succ_injective _ hEq))
        · intro t₁ ht₁ t₂ ht₂ i j hEq
          obtain ⟨e₁, _, rfl⟩ := List.mem_map.mp ht₁
          obtain ⟨L, hL, ht₂L⟩ := List.mem_flatten.mp ht₂
          obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hL
          obtain ⟨e₂, _, rfl⟩ := List.mem_map.mp ht₂L
          have hkk' : k ≠ k' := fun h ↦ hknl (h ▸ hk')
          exact blockEmb_disjoint r rcf.sum_deg hkk' (e₁ i) (e₂ j) (Fin.succ_injective _ hEq)
    exact haux (List.finRange rcf.numBlocks) (List.nodup_finRange _)
  -- Verify pairwise disjointness and `≠ 0` for `allRev1`, `allRev2`, `allCNOT`.
  have hpw_rev1 : allRev1.Pairwise fun t₁ t₂ ↦ ∀ i j, t₁ i ≠ t₂ j := by
    let f1 : ∀ k : Fin rcf.numBlocks, List (Fin 2 ↪ Fin (r k)) := fun k ↦
      if r k = 1 then []
      else (revSwapPairs (r k) (r k - 1) (Nat.sub_le _ 1)).attach.map fun ⟨p, hp⟩ ↦
        wire2 p.1 p.2 (revSwapPairs_ne (Nat.sub_le _ 1) hp)
    have hEq : allRev1 =
      ((List.finRange rcf.numBlocks).map fun k ↦ (f1 k).map (liftBlk k)).flatten := by
      dsimp only [allRev1]; congr 1; refine List.map_congr_left fun k _ ↦ ?_
      dsimp only [rev1Embs, f1]; split_ifs <;> simp [List.map_map]
    rw [hEq]
    refine hpw_blocks f1 fun k ↦ ?_
    dsimp only [f1]; split_ifs
    · simp
    · rw [List.pairwise_map]
      have hpw_a : (revSwapPairs (r k) (r k - 1) (Nat.sub_le _ 1)).attach.Pairwise fun a b ↦
          a.1.1 ≠ b.1.1 ∧ a.1.1 ≠ b.1.2 ∧ a.1.2 ≠ b.1.1 ∧ a.1.2 ≠ b.1.2 := by
        have hval : (revSwapPairs (r k) (r k - 1) (Nat.sub_le _ 1)).attach.map (fun x ↦ x.1) =
            revSwapPairs (r k) (r k - 1) (Nat.sub_le _ 1) := by
          simpa only [id_eq, List.map_id] using
            List.attach_map_val (l := revSwapPairs (r k) (r k - 1) (Nat.sub_le _ 1)) (f := id)
        exact List.pairwise_map.mp (by rw [hval]; exact revSwapPairs_pairwise_disjoint _)
      refine hpw_a.imp ?_
      rintro ⟨p, _⟩ ⟨q, _⟩ ⟨h11, h12, h21, h22⟩ i j h
      fin_cases i <;> fin_cases j <;> simp_all [wire2_zero, wire2_one]
  have hpw_rev2 : allRev2.Pairwise fun t₁ t₂ ↦ ∀ i j, t₁ i ≠ t₂ j := by
    let f2 : ∀ k : Fin rcf.numBlocks, List (Fin 2 ↪ Fin (r k)) := fun k ↦
      if r k = 1 then []
      else (revSwapPairs (r k) (r k) le_rfl).attach.map fun ⟨p, hp⟩ ↦
        wire2 p.1 p.2 (revSwapPairs_ne le_rfl hp)
    have hEq : allRev2 =
      ((List.finRange rcf.numBlocks).map fun k ↦ (f2 k).map (liftBlk k)).flatten := by
      dsimp only [allRev2]; congr 1; refine List.map_congr_left fun k _ ↦ ?_
      dsimp only [rev2Embs, f2]; split_ifs <;> simp [List.map_map]
    rw [hEq]
    refine hpw_blocks f2 fun k ↦ ?_
    dsimp only [f2]; split_ifs
    · simp
    · rw [List.pairwise_map]
      have hpw_a : (revSwapPairs (r k) (r k) le_rfl).attach.Pairwise fun a b ↦
          a.1.1 ≠ b.1.1 ∧ a.1.1 ≠ b.1.2 ∧ a.1.2 ≠ b.1.1 ∧ a.1.2 ≠ b.1.2 := by
        have hval : (revSwapPairs (r k) (r k) le_rfl).attach.map (fun x ↦ x.1) =
            revSwapPairs (r k) (r k) le_rfl := by
          simpa only [id_eq, List.map_id] using
            List.attach_map_val (l := revSwapPairs (r k) (r k) le_rfl) (f := id)
        exact List.pairwise_map.mp (by rw [hval]; exact revSwapPairs_pairwise_disjoint _)
      refine hpw_a.imp ?_
      rintro ⟨p, _⟩ ⟨q, _⟩ ⟨h11, h12, h21, h22⟩ i j h
      fin_cases i <;> fin_cases j <;> simp_all [wire2_zero, wire2_one]
  have hpw_cnot : allCNOT.Pairwise fun t₁ t₂ ↦ ∀ i j, t₁ i ≠ t₂ j := by
    let f3 : ∀ k : Fin rcf.numBlocks, List (Fin 2 ↪ Fin (r k)) := fun k ↦
      match optBlk k with
      | none => []
      | some ⟨j, hj⟩ =>
        [wire2 ⟨0, hr_pos k⟩ j (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
    have hEq : allCNOT =
      ((List.finRange rcf.numBlocks).map fun k ↦ (f3 k).map (liftBlk k)).flatten := by
      dsimp only [allCNOT]; congr 1; refine List.map_congr_left fun k _ ↦ ?_
      dsimp only [cnotEmbs, f3]; cases optBlk k <;> simp
    rw [hEq]
    refine hpw_blocks f3 fun k ↦ ?_
    dsimp only [f3]; cases optBlk k <;> simp
  have hc_rev1 : ∀ t ∈ allRev1, ∀ i, t i ≠ (0 : Fin (n + 1)) := by
    intro t ht i
    obtain ⟨L, hL, htL⟩ := List.mem_flatten.mp ht
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hL
    dsimp only [rev1Embs] at htL; split_ifs at htL
    · simp at htL
    · obtain ⟨⟨p, _⟩, _, rfl⟩ := List.mem_map.mp htL; exact hlift_ne0 _ _ i
  have hc_rev2 : ∀ t ∈ allRev2, ∀ i, t i ≠ (0 : Fin (n + 1)) := by
    intro t ht i
    obtain ⟨L, hL, htL⟩ := List.mem_flatten.mp ht
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hL
    dsimp only [rev2Embs] at htL; split_ifs at htL
    · simp at htL
    · obtain ⟨⟨p, _⟩, _, rfl⟩ := List.mem_map.mp htL; exact hlift_ne0 _ _ i
  have hc_cnot : ∀ t ∈ allCNOT, ∀ i, t i ≠ (0 : Fin (n + 1)) := by
    intro t ht i
    obtain ⟨L, hL, htL⟩ := List.mem_flatten.mp ht
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hL
    dsimp only [cnotEmbs] at htL
    cases hopt : optBlk k with
    | none => simp [hopt] at htL
    | some j =>
      simp only [hopt, List.mem_singleton] at htL
      subst htL; exact hlift_ne0 _ _ i
  obtain ⟨Wrev1, hW1_over, hW1_mat, hW1_dep, hW1_cnt, _⟩ :=
    toggle_hermitian_list_no_ancilla (by omega : 1 ≤ 2) swapGate swapGate_mul_self
      hCNOT_B hdisjG cSwapG hcSwap_over hcSwap_mat (0 : Fin (n + 1)) allRev1 hc_rev1 hpw_rev1
  obtain ⟨Wrev2, hW2_over, hW2_mat, hW2_dep, hW2_cnt, _⟩ :=
    toggle_hermitian_list_no_ancilla (by omega : 1 ≤ 2) swapGate swapGate_mul_self
      hCNOT_B hdisjG cSwapG hcSwap_over hcSwap_mat (0 : Fin (n + 1)) allRev2 hc_rev2 hpw_rev2
  obtain ⟨Wcnot, hW3_over, hW3_mat, hW3_dep, hW3_cnt, _⟩ :=
    toggle_hermitian_list_no_ancilla (by omega : 1 ≤ 2) Gate.cnot cnot_mul_self
      hCNOT_B hdisjG cTofG hcTof_over hcTof_mat (0 : Fin (n + 1)) allCNOT hc_cnot hpw_cnot
  -- Global block-diagonal `Q_all`, `R1_all`, `R2_all`, `E_all`.
  let Q_all : GL (Fin n) (ZMod 2) :=
    ((List.finRange rcf.numBlocks).map fun k ↦ blockEmbedGL r rcf.sum_deg k (Qblk k)).prod
  let R1_blk (k : Fin rcf.numBlocks) : GL (Fin (r k)) (ZMod 2) :=
    if r k = 1 then 1 else permGL (revPerm (r k) (r k - 1) (Nat.sub_le _ 1))
  let R2_blk (k : Fin rcf.numBlocks) : GL (Fin (r k)) (ZMod 2) :=
    if r k = 1 then 1 else permGL (revPerm (r k) (r k) le_rfl)
  let E_blk (k : Fin rcf.numBlocks) : GL (Fin (r k)) (ZMod 2) :=
    match optBlk k with
    | none => 1
    | some ⟨j, hj⟩ =>
      cnotTransvection ⟨0, hr_pos k⟩ j
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
  let R1_all : GL (Fin n) (ZMod 2) :=
    ((List.finRange rcf.numBlocks).map fun k ↦ blockEmbedGL r rcf.sum_deg k (R1_blk k)).prod
  let R2_all : GL (Fin n) (ZMod 2) :=
    ((List.finRange rcf.numBlocks).map fun k ↦ blockEmbedGL r rcf.sum_deg k (R2_blk k)).prod
  let E_all : GL (Fin n) (ZMod 2) :=
    ((List.finRange rcf.numBlocks).map fun k ↦ blockEmbedGL r rcf.sum_deg k (E_blk k)).prod
  -- Synthesize CNOT circuits for `S`, `S⁻¹`, `Q_all`, `Q_all⁻¹`.
  obtain ⟨CS, hCS_over, hCS_mat⟩ := exists_cnotCircuit_of_invertible rcf.basisChange
  obtain ⟨CSinv, hCSinv_over, hCSinv_mat⟩ := exists_cnotCircuit_of_invertible rcf.basisChange⁻¹
  obtain ⟨CQ, hCQ_over, hCQ_mat⟩ := exists_cnotCircuit_of_invertible Q_all
  obtain ⟨CQinv, hCQinv_over, hCQinv_mat⟩ := exists_cnotCircuit_of_invertible Q_all⁻¹
  let W : Circuit (n + 1) :=
    CS.mapWires (targetEmb n) ++ Wrev1 ++ Wrev2 ++ CQinv.mapWires (targetEmb n) ++ Wcnot ++
      CQ.mapWires (targetEmb n) ++ CSinv.mapWires (targetEmb n)
  -- Show `Wrev1`, `Wrev2`, `Wcnot` implement `c(U_{R1_all})`, `c(U_{R2_all})`, `c(U_{E_all})`.
  have hprod_flat : ∀ {V : Gate 2} (embs : Fin rcf.numBlocks → List (Fin 2 ↪ Fin (n + 1)))
      (glBlk : ∀ k : Fin rcf.numBlocks, GL (Fin (r k)) (ZMod 2))
      (he : ∀ k, ∀ t ∈ embs k, ∀ i, t i ≠ (0 : Fin (n + 1)))
      (hblk : ∀ k, ((embs k).attach.map fun ⟨t, ht⟩ ↦
        place (consEmb (0 : Fin (n + 1)) t (he k t ht)) (controlledUnitary V)).prod =
        controlledUnitary (cnotUnitary (blockEmbedGL r rcf.sum_deg k (glBlk k)))),
      ∀ (hflat : ∀ t ∈ ((List.finRange rcf.numBlocks).map embs).flatten, ∀ i, t i ≠ 0),
      ((((List.finRange rcf.numBlocks).map embs).flatten).attach.map fun ⟨t, ht⟩ ↦
        place (consEmb (0 : Fin (n + 1)) t (hflat t ht)) (controlledUnitary V)).prod =
      controlledUnitary (cnotUnitary
        (((List.finRange rcf.numBlocks).map fun k ↦ blockEmbedGL r rcf.sum_deg k (glBlk k)).prod))
          := by
    intro V embs glBlk he hblk hflat
    have haux : ∀ (l : List (Fin rcf.numBlocks))
        (hl : ∀ t ∈ (l.map embs).flatten, ∀ i, t i ≠ 0),
        (((l.map embs).flatten).attach.map fun x ↦
          place (consEmb (0 : Fin (n + 1)) x.1 (hl x.1 x.2)) (controlledUnitary V)).prod =
        controlledUnitary (cnotUnitary
          ((l.map fun k ↦ blockEmbedGL r rcf.sum_deg k (glBlk k)).prod)) := by
      intro l; induction l with
      | nil =>
        intro _
        change (1 : unitaryGroup (Fin (n + 1) → Bool) ℂ) = controlledUnitary (cnotUnitary 1)
        rw [cnotUnitary_one, controlledUnitary_one]
      | cons k l ihl =>
        intro hl
        have happ : ∀ (l₁ l₂ : List (Fin 2 ↪ Fin (n + 1))) (h : ∀ t ∈ l₁ ++ l₂, ∀ i, t i ≠ 0),
            ((l₁ ++ l₂).attach.map fun x ↦
              place (consEmb (0 : Fin (n + 1)) x.1 (h x.1 x.2)) (controlledUnitary V)).prod =
            (l₁.attach.map fun x ↦
              place (consEmb (0 : Fin (n + 1)) x.1 (h x.1 (List.mem_append_left _ x.2)))
                (controlledUnitary V)).prod *
            (l₂.attach.map fun x ↦
              place (consEmb (0 : Fin (n + 1)) x.1 (h x.1 (List.mem_append_right _ x.2)))
                (controlledUnitary V)).prod := by
          intro l₁ l₂; induction l₁ with
          | nil => intro _; simp
          | cons a l₁ ihl₁ =>
            intro h
            simp only [List.cons_append, List.attach_cons, List.map_cons, List.map_map,
              Function.comp_def, List.prod_cons, mul_assoc]
            congr 1; exact ihl₁ (fun t ht ↦ h t (List.mem_cons_of_mem _ ht))
        change ((embs k ++ (l.map embs).flatten).attach.map fun x ↦
            place (consEmb (0 : Fin (n + 1)) x.1 (hl x.1 x.2)) (controlledUnitary V)).prod = _
        simp only [List.map_cons, List.prod_cons]
        rw [happ (embs k) (l.map embs).flatten hl, hblk k,
          ihl (fun t ht ↦ hl t (List.mem_append_right _ ht)),
          ← controlledUnitary_mul, ← cnotUnitary_mul]
    exact haux (List.finRange rcf.numBlocks) hflat
  have hrev_blk_mat : ∀ (mFn : Fin rcf.numBlocks →
    ℕ) (hm : ∀ k, mFn k ≤ r k) (k : Fin rcf.numBlocks),
      let embs := if r k = 1 then ([] : List (Fin 2 ↪ Fin (n + 1)))
        else (revSwapPairs (r k) (mFn k) (hm k)).attach.map fun ⟨p, hp⟩ ↦
          liftBlk k (wire2 p.1 p.2 (revSwapPairs_ne (hm k) hp))
      ∀ (he : ∀ t ∈ embs, ∀ i, t i ≠ (0 : Fin (n + 1))),
      (embs.attach.map fun ⟨t, ht⟩ ↦
        place (consEmb (0 : Fin (n + 1)) t (he t ht)) (controlledUnitary swapGate)).prod =
      controlledUnitary (cnotUnitary (blockEmbedGL r rcf.sum_deg k
        (if r k = 1 then 1 else permGL (revPerm (r k) (mFn k) (hm k))))) := by
    intro mFn hm k embs he
    by_cases hr1 : r k = 1
    · have hembs : embs = [] := by simp [embs, hr1]
      have hgl : blockEmbedGL r rcf.sum_deg k (1 : GL (Fin (r k)) (ZMod 2)) = 1 := by
        rw [← cnotUnitary_injective.eq_iff, ← place_blockEmb_cnotUnitary]
        simp [cnotUnitary_one]
      have he_nil : (embs.attach.map fun x ↦
          place (consEmb (0 : Fin (n + 1)) x.1 (he x.1 x.2)) (controlledUnitary swapGate)).prod =
          1 := by
        generalize hgen : embs = l at he hembs ⊢; subst hembs; rfl
      simpa [hr1, hgl, cnotUnitary_one, controlledUnitary_one] using he_nil
    · simp only [hr1, ↓reduceIte]
      have hEq : embs = (revSwapPairs (r k) (mFn k) (hm k)).attach.map fun x ↦
          ((wire2 x.1.1 x.1.2 (revSwapPairs_ne (hm k) x.2)).trans
            (blockEmb r rcf.sum_deg k)).trans (targetEmb n) := by simp [embs, hr1, liftBlk]
      rw [← prod_swap_revSwapPairs (hm k)]
      generalize hgen : embs = l at he hEq ⊢
      subst hEq
      exact prod_swap_pairs_block r rcf.sum_deg k (revSwapPairs (r k) (mFn k) (hm k))
        (fun p hp ↦ revSwapPairs_ne (hm k) hp) he
  have hW1_eq : Circuit.matrix Wrev1 = controlledUnitary (cnotUnitary R1_all) := by
    rw [hW1_mat]
    have hne1 : ∀ k, ∀ t ∈ rev1Embs k, ∀ i, t i ≠ (0 : Fin (n + 1)) := fun k t ht i ↦ by
      dsimp only [rev1Embs] at ht; split_ifs at ht
      · simp at ht
      · obtain ⟨⟨p, _⟩, _, rfl⟩ := List.mem_map.mp ht; exact hlift_ne0 _ _ i
    exact hprod_flat rev1Embs R1_blk hne1
      (fun k ↦ hrev_blk_mat (fun k ↦ r k - 1) (fun k ↦ Nat.sub_le _ 1) k (hne1 k)) hc_rev1
  have hW2_eq : Circuit.matrix Wrev2 = controlledUnitary (cnotUnitary R2_all) := by
    rw [hW2_mat]
    have hne2 : ∀ k, ∀ t ∈ rev2Embs k, ∀ i, t i ≠ (0 : Fin (n + 1)) := fun k t ht i ↦ by
      dsimp only [rev2Embs] at ht; split_ifs at ht
      · simp at ht
      · obtain ⟨⟨p, _⟩, _, rfl⟩ := List.mem_map.mp ht; exact hlift_ne0 _ _ i
    exact hprod_flat rev2Embs R2_blk hne2
      (fun k ↦ hrev_blk_mat r (fun _ ↦ le_rfl) k (hne2 k)) hc_rev2
  have hW3_eq : Circuit.matrix Wcnot = controlledUnitary (cnotUnitary E_all) := by
    rw [hW3_mat]
    refine hprod_flat cnotEmbs E_blk (fun k t ht i ↦ by
        dsimp only [cnotEmbs] at ht; cases hopt : optBlk k with
        | none => simp [hopt] at ht
        | some j => simp only [hopt, List.mem_singleton] at ht; subst ht; exact hlift_ne0 _ _ i)
      (fun k ↦ ?_) hc_cnot
    dsimp only [cnotEmbs, E_blk]
    cases hopt : optBlk k with
    | none =>
      have h1 : blockEmbedGL r rcf.sum_deg k (1 : GL (Fin (r k)) (ZMod 2)) = 1 := by
        rw [← cnotUnitary_injective.eq_iff, ← place_blockEmb_cnotUnitary]
        simp [cnotUnitary_one]
      simp [h1, cnotUnitary_one, controlledUnitary_one]
    | some j =>
      rcases j with ⟨j, hj⟩
      simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one]
      rw [← place_blockEmb_cnotUnitary, ← placedCNOT_matrix_eq_cnotUnitary,
        placedCNOT_matrix, ← place_trans, ← place_consEmb_controlledUnitary]
  -- Verify `A = S⁻¹ * Q_all * E_all * Q_all⁻¹ * R2_all * R1_all * S`.
  have hD_prod :
      Q_all * E_all * Q_all⁻¹ * R2_all * R1_all =
      ((List.finRange rcf.numBlocks).map fun k ↦
        blockEmbedGL r rcf.sum_deg k (blockGL k)).prod := by
    apply Units.ext
    have hmul_blk (M₁ M₂ : ∀ k : Fin rcf.numBlocks, GL (Fin (r k)) (ZMod 2)) :
        (((List.finRange rcf.numBlocks).map fun k ↦ blockEmbedGL r rcf.sum_deg k (M₁ k)).prod *
         ((List.finRange rcf.numBlocks).map fun k ↦ blockEmbedGL r rcf.sum_deg k (M₂ k)).prod) =
        ((List.finRange rcf.numBlocks).map fun k ↦
          blockEmbedGL r rcf.sum_deg k (M₁ k * M₂ k)).prod := by
      apply Units.ext
      rw [Units.val_mul, prod_blockEmbedGL, prod_blockEmbedGL, prod_blockEmbedGL]
      let e : (Σ i : Fin rcf.numBlocks, Fin (r i)) ≃ Fin n :=
        finSigmaFinEquiv.trans (finCongr rcf.sum_deg)
      ext a b
      obtain ⟨⟨i₁, j₁⟩, rfl⟩ := e.surjective a
      obtain ⟨⟨i₂, j₂⟩, rfl⟩ := e.surjective b
      rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sigma]
      by_cases h12 : i₁ = i₂
      · subst h12
        rw [Finset.sum_eq_single i₁]
        · change ∑ j : Fin (r i₁),
            sigmaBlockDiag r rcf.sum_deg (fun k ↦ (M₁ k).val)
              (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₁, j₁⟩))
              (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₁, j⟩)) *
            sigmaBlockDiag r rcf.sum_deg (fun k ↦ (M₂ k).val)
              (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₁, j⟩))
              (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₁, j₂⟩)) =
            sigmaBlockDiag r rcf.sum_deg (fun k ↦ (M₁ k * M₂ k).val)
              (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₁, j₁⟩))
              (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₁, j₂⟩))
          simp_rw [sigmaBlockDiag_apply_same]; rfl
        · intro i' _ hi'
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          change sigmaBlockDiag _ _ _ (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₁, j₁⟩))
              (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i', j⟩)) * _ = 0
          rw [sigmaBlockDiag_apply_ne _ _ _ hi'.symm, zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i₁) hi
      · change _ = sigmaBlockDiag r rcf.sum_deg (fun k ↦ (M₁ k * M₂ k).val)
            (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₁, j₁⟩))
            (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₂, j₂⟩))
        rw [sigmaBlockDiag_apply_ne _ _ _ h12 j₁ j₂]
        refine Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hi1 : i₁ = i'
        · subst hi1
          change _ * sigmaBlockDiag _ _ _ (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₁, j⟩))
              (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₂, j₂⟩)) = 0
          rw [sigmaBlockDiag_apply_ne _ _ _ h12, mul_zero]
        · change sigmaBlockDiag _ _ _ (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₁, j₁⟩))
              (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i', j⟩)) * _ = 0
          rw [sigmaBlockDiag_apply_ne _ _ _ hi1, zero_mul]
    have hQinv : Q_all⁻¹ =
        ((List.finRange rcf.numBlocks).map fun k ↦
          blockEmbedGL r rcf.sum_deg k (Qblk k)⁻¹).prod := by
      symm
      apply eq_inv_of_mul_eq_one_left
      rw [hmul_blk]
      apply Units.ext
      rw [prod_blockEmbedGL]
      have hone : (fun k : Fin rcf.numBlocks ↦ ((Qblk k)⁻¹ * Qblk k).val) = fun _ ↦ 1 := by
        funext k; simp
      rw [hone]
      let e : (Σ i : Fin rcf.numBlocks, Fin (r i)) ≃ Fin n :=
        finSigmaFinEquiv.trans (finCongr rcf.sum_deg)
      ext a b
      obtain ⟨⟨i₁, j₁⟩, rfl⟩ := e.surjective a
      obtain ⟨⟨i₂, j₂⟩, rfl⟩ := e.surjective b
      rw [Units.val_one, Matrix.one_apply]
      by_cases h12 : i₁ = i₂
      · subst h12
        change sigmaBlockDiag r rcf.sum_deg (fun _ ↦ (1 : Matrix _ _ (ZMod 2)))
            (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₁, j₁⟩))
            (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₁, j₂⟩)) = _
        rw [sigmaBlockDiag_apply_same, Matrix.one_apply]
        have hiff : j₁ = j₂ ↔ e ⟨i₁, j₁⟩ = e ⟨i₁, j₂⟩ := by
          rw [e.apply_eq_iff_eq, Sigma.mk.inj_iff]; simp
        exact if_congr hiff rfl rfl
      · have hne : e ⟨i₁, j₁⟩ ≠ e ⟨i₂, j₂⟩ := fun h ↦ h12 (Sigma.mk.inj_iff.mp (e.injective h)).1
        rw [ite_eq_right hne]
        exact sigmaBlockDiag_apply_ne _ _ _ h12 j₁ j₂
    rw [hQinv, hmul_blk, hmul_blk, hmul_blk, hmul_blk]
    congr 1; congr 1; apply List.map_congr_left
    intro k _
    congr 1
    have hRR : R2_blk k * R1_blk k = if r k = 1 then 1 else permGL (cyclicShiftPerm (r k)) := by
      dsimp only [R2_blk, R1_blk]
      by_cases hr1 : r k = 1
      · simp [hr1]
      · simp only [hr1, ↓reduceIte]
        rw [← permGL_mul, revPerm_mul_revPerm_eq_cyclicShift (hr_pos k)]
    rw [mul_assoc (Qblk k * E_blk k * (Qblk k)⁻¹), hRR, ← hfac_eq k]
  -- Assemble the 4 guarantees!
  have hCNOT_to_B : ∀ {C : Circuit n}, Circuit.IsOver cnotGateSet C →
      Circuit.IsOver B (C.mapWires (targetEmb n)) := fun hC ↦
    isOver_mapWires _ (isOver_mono hCNOT_B hC)
  have hCNOT_dep0 : ∀ {C : Circuit n}, Circuit.IsOver cnotGateSet C →
      gateDepth G (C.mapWires (targetEmb n)) = 0 := fun hC ↦ by
    rw [gateDepth_mapWires]
    exact gateDepth_eq_zero_of_disjoint hC hdisjG
  have hCNOT_cnt0 : ∀ {C : Circuit n}, Circuit.IsOver cnotGateSet C →
      gateCount G (C.mapWires (targetEmb n)) = 0 := fun hC ↦ by
    rw [gateCount_mapWires]
    exact gateCount_eq_zero_of_disjoint hC hdisjG
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · exact isOver_append (isOver_append (isOver_append (isOver_append (isOver_append
      (isOver_append (hCNOT_to_B hCS_over) hW1_over) hW2_over) (hCNOT_to_B hCQinv_over))
      hW3_over) (hCNOT_to_B hCQ_over)) (hCNOT_to_B hCSinv_over)
  · simp only [W, Circuit.matrix_append, circuit_matrix_mapWires_eq_place, hCS_mat, hCSinv_mat,
      hCQ_mat, hCQinv_mat, hW1_eq, hW2_eq, hW3_eq]
    have hQconj : place (targetEmb n) (cnotUnitary Q_all) *
        controlledUnitary (cnotUnitary E_all) *
        place (targetEmb n) (cnotUnitary Q_all⁻¹) =
        controlledUnitary (cnotUnitary (Q_all * E_all * Q_all⁻¹)) := by
      rw [cnotUnitary_mul, cnotUnitary_mul, cnotUnitary_inv, controlledUnitary_conj]; rfl
    have hD_all : ((List.finRange rcf.numBlocks).map fun k ↦
          blockEmbedGL r rcf.sum_deg k (blockGL k)).prod =
        rcf.basisChange * A * rcf.basisChange⁻¹ := by
      apply Units.ext
      rw [prod_blockEmbedGL]
      have hval : (fun k ↦ (blockGL k).val) =
          fun k ↦ companionMatrix (r k) (rcf.irred k ^ rcf.exp k) :=
        funext fun k ↦ companionGL_val _ _ _ _
      rw [hval]
      simpa [Units.val_mul] using rcf.conj_eq.symm
    have hA_eq : A = rcf.basisChange⁻¹ * (Q_all * E_all * Q_all⁻¹ * R2_all * R1_all) *
        rcf.basisChange := by
      rw [hD_prod, hD_all]
      group
    calc place (targetEmb n) (cnotUnitary rcf.basisChange⁻¹) *
          (place (targetEmb n) (cnotUnitary Q_all) *
            (controlledUnitary (cnotUnitary E_all) *
              (place (targetEmb n) (cnotUnitary Q_all⁻¹) *
                (controlledUnitary (cnotUnitary R2_all) *
                  (controlledUnitary (cnotUnitary R1_all) *
                    place (targetEmb n) (cnotUnitary rcf.basisChange))))))
        = place (targetEmb n) (cnotUnitary rcf.basisChange⁻¹) *
            ((place (targetEmb n) (cnotUnitary Q_all) * controlledUnitary (cnotUnitary E_all) *
              place (targetEmb n) (cnotUnitary Q_all⁻¹)) *
              controlledUnitary (cnotUnitary R2_all) * controlledUnitary (cnotUnitary R1_all)) *
            place (targetEmb n) (cnotUnitary rcf.basisChange) := by simp only [mul_assoc]
      _ = place (targetEmb n) (cnotUnitary rcf.basisChange⁻¹) *
            controlledUnitary (cnotUnitary (Q_all * E_all * Q_all⁻¹ * R2_all * R1_all)) *
            place (targetEmb n) (cnotUnitary rcf.basisChange) := by
          rw [hQconj, ← controlledUnitary_mul, ← controlledUnitary_mul,
            ← cnotUnitary_mul, ← cnotUnitary_mul]
      _ = controlledUnitary (cnotUnitary A) := by
          have hSconj : place (targetEmb n) (cnotUnitary rcf.basisChange⁻¹) *
              controlledUnitary (cnotUnitary (Q_all * E_all * Q_all⁻¹ * R2_all * R1_all)) *
              place (targetEmb n) (cnotUnitary rcf.basisChange) =
              controlledUnitary (cnotUnitary (rcf.basisChange⁻¹ *
                (Q_all * E_all * Q_all⁻¹ * R2_all * R1_all) * rcf.basisChange)) := by
            have h := controlledUnitary_conj (cnotUnitary rcf.basisChange⁻¹)
              (cnotUnitary (Q_all * E_all * Q_all⁻¹ * R2_all * R1_all))
            simpa [placeTarget_eq_place, cnotUnitary_mul, cnotUnitary_inv] using h.symm
          rw [hSconj, ← hA_eq]
  · -- Depth bound `≤ 8 * gateDepth G cSwapG + 4 * gateDepth G cTofG`.
    have h1 := gateDepth_append_le G
      (CS.mapWires (targetEmb n) ++ Wrev1 ++ Wrev2 ++ CQinv.mapWires (targetEmb n) ++ Wcnot ++
        CQ.mapWires (targetEmb n)) (CSinv.mapWires (targetEmb n))
    have h2 := gateDepth_append_le G
      (CS.mapWires (targetEmb n) ++ Wrev1 ++ Wrev2 ++ CQinv.mapWires (targetEmb n) ++ Wcnot)
      (CQ.mapWires (targetEmb n))
    have h3 := gateDepth_append_le G
      (CS.mapWires (targetEmb n) ++ Wrev1 ++ Wrev2 ++ CQinv.mapWires (targetEmb n)) Wcnot
    have h4 := gateDepth_append_le G
      (CS.mapWires (targetEmb n) ++ Wrev1 ++ Wrev2) (CQinv.mapWires (targetEmb n))
    have h5 := gateDepth_append_le G (CS.mapWires (targetEmb n) ++ Wrev1) Wrev2
    have h6 := gateDepth_append_le G (CS.mapWires (targetEmb n)) Wrev1
    have hdS1 : gateDepth G (CS.mapWires (targetEmb n)) = 0 := hCNOT_dep0 hCS_over
    have hdS2 : gateDepth G (CSinv.mapWires (targetEmb n)) = 0 := hCNOT_dep0 hCSinv_over
    have hdQ1 : gateDepth G (CQ.mapWires (targetEmb n)) = 0 := hCNOT_dep0 hCQ_over
    have hdQ2 : gateDepth G (CQinv.mapWires (targetEmb n)) = 0 := hCNOT_dep0 hCQinv_over
    dsimp only [W]
    omega
  · -- Count bound `≤ 2 * (n - c') * max (gateCount G cSwapG) (gateCount G cTofG)`.
    have hW_cnt_eq : gateCount G W =
        gateCount G Wrev1 + gateCount G Wrev2 + gateCount G Wcnot := by
      simp only [W, gateCount_append]
      rw [hCNOT_cnt0 hCS_over, hCNOT_cnt0 hCSinv_over, hCNOT_cnt0 hCQ_over, hCNOT_cnt0 hCQinv_over]
      omega
    have hlen_flat (f : Fin rcf.numBlocks → List (Fin 2 ↪ Fin (n + 1))) :
        (((List.finRange rcf.numBlocks).map f).flatten).length =
          ∑ k : Fin rcf.numBlocks, (f k).length := by
      rw [List.length_flatten, List.map_map, ← Fin.sum_univ_def]; rfl
    have hsum_len : allRev1.length + allRev2.length + allCNOT.length ≤ n - c' := by
      rw [hlen_flat, hlen_flat, hlen_flat, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have htot : (∑ k : Fin rcf.numBlocks, if r k = 1 then 0 else r k) = n - c' := by
        have hadd : (∑ k : Fin rcf.numBlocks, if r k = 1 then 0 else r k) + c' = n := by
          calc (∑ k : Fin rcf.numBlocks, if r k = 1 then 0 else r k) + c'
              = ∑ k : Fin rcf.numBlocks,
                  ((if r k = 1 then 0 else r k) + if r k = 1 then 1 else 0) := by
                simp only [c', Finset.card_filter, ← Finset.sum_add_distrib, r]
            _ = ∑ k : Fin rcf.numBlocks, r k :=
                Finset.sum_congr rfl fun k _ ↦ by by_cases h1 : r k = 1 <;> simp [h1]
            _ = n := rcf.sum_deg
        omega
      rw [← htot]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      by_cases h1 : r k = 1
      · simp only [rev1Embs, rev2Embs, cnotEmbs, h1, ↓reduceIte, hopt_one k h1, List.length_nil]
        omega
      · simp only [rev1Embs, rev2Embs, h1, ↓reduceIte, List.length_map,
          List.length_attach, revSwapPairs_length]
        have h3 : (cnotEmbs k).length ≤ 1 := by
          dsimp only [cnotEmbs]; cases optBlk k <;> simp
        have hpos := hr_pos k
        omega
    rw [hW_cnt_eq]
    let M : ℕ := max (gateCount G cSwapG) (gateCount G cTofG)
    have h1 : gateCount G Wrev1 ≤ 2 * allRev1.length * M :=
      le_trans hW1_cnt (Nat.mul_le_mul_left _ (le_max_left _ _))
    have h2 : gateCount G Wrev2 ≤ 2 * allRev2.length * M :=
      le_trans hW2_cnt (Nat.mul_le_mul_left _ (le_max_left _ _))
    have h3 : gateCount G Wcnot ≤ 2 * allCNOT.length * M :=
      le_trans hW3_cnt (Nat.mul_le_mul_left _ (le_max_right _ _))
    calc gateCount G Wrev1 + gateCount G Wrev2 + gateCount G Wcnot
        ≤ 2 * allRev1.length * M + 2 * allRev2.length * M + 2 * allCNOT.length * M := by omega
      _ = 2 * (allRev1.length + allRev2.length + allCNOT.length) * M := by ring
      _ ≤ 2 * (n - c') * M :=
          Nat.mul_le_mul_right M (Nat.mul_le_mul_left 2 hsum_len)

/-- **Theorem 3 (RCF-refined form, `thm:ctrlcnotlowdepth` + `thm:depthoptimalapprox`)**:
Given `A : GL (Fin n) (ZMod 2)` and any primary RCF `rcf` of `A`, let `c'` be the number of
`1 × 1` blocks (`C_{X+1} = I_1`). Then `c(U_A)` can be implemented without ancillas over
`cliffordToffoliGateSet` with Toffoli-depth at most `12` and Toffoli-count at most
`2 * (n - c')`. -/
theorem controlled_cnot_constant_depth_of_rcf {n : ℕ} (A : GL (Fin n) (ZMod 2))
    (rcf : PrimaryRCF A.val) :
    let c' := (Finset.univ.filter fun i : Fin rcf.numBlocks ↦
      (rcf.irred i ^ rcf.exp i).natDegree = 1).card
    ∃ W : Circuit (n + 1),
      Circuit.IsOver cliffordToffoliGateSet W ∧
      Circuit.matrix W = controlledUnitary (cnotUnitary A) ∧
      toffoliDepth W ≤ 12 ∧
      toffoliCount W ≤ 2 * (n - c') := by
  let cSwapG : Circuit 3 := circuitCSwap (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
  have hcSwap_over : Circuit.IsOver cliffordToffoliGateSet cSwapG := circuitCSwap_isOver _ _ _ _ _ _
  have hcSwap_mat : Circuit.matrix cSwapG = controlledUnitary swapGate := by
    rw [circuitCSwap_matrix]
    apply Subtype.ext; ext y x
    rw [place_apply]
    have hw : wire3 (0 : Fin 3) 1 2 (by decide) (by decide) (by decide) =
        Function.Embedding.refl (Fin 3) := by
      ext i; fin_cases i <;> rfl
    have htriv : ∀ j : Fin 3,
        (¬∃ i : Fin 3, wire3 (0 : Fin 3) 1 2 (by decide) (by decide) (by decide) i = j) →
          y j = x j := fun j hj ↦ absurd ⟨j, by fin_cases j <;> rfl⟩ hj
    rw [ite_eq_left htriv, hw]; rfl
  let cTofG : Circuit 3 := [placedToffoli (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)]
  have hcTof_over : Circuit.IsOver cliffordToffoliGateSet cTofG :=
    isOver_cons (placedToffoli_mem_cliffordToffoli _ _ _ _ _ _) (isOver_nil _)
  have hcTof_mat : Circuit.matrix cTofG = controlledUnitary Gate.cnot := by
    rw [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, ← toffoli_eq_controlled_cnot]
    apply Subtype.ext; ext y x
    rw [placedToffoli_matrix_apply]
    have htof : (Gate.toffoli : Matrix _ _ ℂ) y x =
        if y = Function.update x 2 (x 2 ^^ (x 0 && x 1)) then 1 else 0 := Gate.ofPerm_apply _ y x
    exact htof.symm
  obtain ⟨W, h1, h2, h3, h4⟩ := controlled_cnot_constant_depth_generic
    (cnotGateSet_subset_clifford.trans cliffordGateSet_subset_cliffordToffoli)
    disjoint_cnot_toffoliOnly
    cSwapG cTofG hcSwap_over hcSwap_mat hcTof_over hcTof_mat A rcf
  have hd_swap : gateDepth toffoliOnlySet cSwapG = 1 := circuitCSwap_toffoliDepth _ _ _ _ _ _
  have hd_tof : gateDepth toffoliOnlySet cTofG = 1 :=
    toffoliDepth_singleton_of_mem (placedToffoli_mem_toffoliOnly _ _ _ _ _ _)
      (by rw [placedToffoli_arity]; omega)
  have hc_swap : gateCount toffoliOnlySet cSwapG = 1 := circuitCSwap_toffoliCount _ _ _ _ _ _
  have hc_tof : gateCount toffoliOnlySet cTofG = 1 :=
    toffoliCount_singleton_of_mem (placedToffoli_mem_toffoliOnly _ _ _ _ _ _)
  refine ⟨W, h1, h2, ?_, ?_⟩
  · change gateDepth toffoliOnlySet W ≤ 12; rw [hd_swap, hd_tof] at h3; omega
  · change gateCount toffoliOnlySet W ≤ _; rw [hc_swap, hc_tof] at h4; simpa using h4

/-- **Theorem 3 (`thm:ctrlcnotlowdepth`)**: The controlled version of any `n`-qubit CNOT circuit
can be implemented without ancillas over `cliffordToffoliGateSet` with Toffoli-depth at most `12`
and Toffoli-count at most `2 * n`. -/
theorem controlled_cnot_constant_depth {n : ℕ} (A : GL (Fin n) (ZMod 2)) :
    ∃ W : Circuit (n + 1),
      Circuit.IsOver cliffordToffoliGateSet W ∧
      Circuit.matrix W = controlledUnitary (cnotUnitary A) ∧
      toffoliDepth W ≤ 12 ∧
      toffoliCount W ≤ 2 * n := by
  obtain ⟨rcf⟩ := generalized_jordan_normal_form A.val
  obtain ⟨W, h1, h2, h3, h4⟩ := controlled_cnot_constant_depth_of_rcf A rcf
  exact ⟨W, h1, h2, h3, le_trans h4 (Nat.mul_le_mul_left 2 (Nat.sub_le n _))⟩

end Papers.arxiv_2512_24982
