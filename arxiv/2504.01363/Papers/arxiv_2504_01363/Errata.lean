module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Gorazd, "Embedding Higman-Thompson
   groups of unfolding trees into the Leavitt path algebras", arXiv:2504.01363,
   https://arxiv.org/abs/2504.01363. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01363.Examples

/-!
# Source counterexamples, basis-equality disproof, and hypothesis sharpness witnesses

This module provides compiling counterexamples and sharpness theorems documented in
`Papers/arxiv-2504.01363/README.md` (`## Formalization Notes` and `## Refuted Key Results`):

1. `erratum_lem2_5_off_diagonal_nonzero` (Lemma 5 `ch4-lem2.5`, `main.tex` lines 308–329):
   on `R_2` over `ℤ`, `r e₁* - e₁ (e₁²)* - e₂ (e₁ e₂)* = 0` with `p = e₁ e₂` prefix-maximal in
   `M ∪ N` has unrestricted double prefix sum `1 ≠ 0` (whereas the sharp diagonal sum is `0`).
2. `erratum_lem8_unitary_counterexample`, `erratum_lem8_basis_eq_false`, and
   `erratum_lem8_nonzero_unitary_basis_eq_false` (Lemma 10 `ch4-lem8`, `main.tex` lines
   532–545): disproof under standard Lean axioms showing `B = C` in `ch4-lem8` is false
   even on `R_2` for a symmetric unitary `x ∈ U(L_ℤ) ∩ S(L_ℤ)` given by an orthogonal permutation
   matrix with disjoint bases `B ≠ C`, all rows/columns nonzero, and out-degree `2 ≥ 2`.
3. `erratum_lem8_zero_matrix_counterexample`: simpler `k = 0` counterexample with `B ≠ C`.
4. `cor1_same_vertex_non_isomorphic`: sharpness of `v ≠ w` in Corollary 1 (`R_2(() ↪ ())`
   collapses to the 1-loop rose with abelian `HT`, whereas `HT(R_2)` is non-abelian).
5. `erratum_vanish_sink_non_isomorphic`, `erratum_vanish_sink_not_starAlgEquiv`: sharpness of
   non-sinkness `o⁻¹(v) ≠ ∅` in `ch4-lem11` and Theorem 2 on `root ⇉ sink`.
-/

public section

namespace Papers.arxiv_2504_01363

open Quiver.RowFiniteLeavittPathAlgebra

section ErrataAndSharpness

private def errEdgeList : ∀ {w : Rose2Vertex}, Quiver.Path Rose2Vertex.base w → List Bool
  | _, .nil => []
  | _, .cons p e => errEdgeList p ++ [e]

/-- **Erratum 1 (Lemma 2.5 `ch4-lem2.5`, `main.tex` lines 308–329)**: On `R_2` over `ℤ`,
`r e₁* - e₁ (e₁²)* - e₂ (e₁ e₂)* = 0` has prefix-maximal path `p = e₁ e₂` in `M ∪ N`, yet the
full unrestricted double sum of coefficients over `(m, n) ∈ M × N` with `m, n ≼ₚ p` equals
`1 ≠ 0` (because the off-diagonal pair `(r, e₁)` contributes `k_{r, e₁} = 1`). -/
theorem erratum_lem2_5_off_diagonal_nonzero :
    let p0 : RootedPath Rose2Vertex .base := RootedPath.nil Rose2Vertex.base
    let p1 : RootedPath Rose2Vertex .base := ⟨.base, Quiver.Path.nil.cons (rose2Edge true)⟩
    let p2 : RootedPath Rose2Vertex .base := ⟨.base, Quiver.Path.nil.cons (rose2Edge false)⟩
    let p11 : RootedPath Rose2Vertex .base :=
      ⟨.base, (Quiver.Path.nil.cons (rose2Edge true)).cons (rose2Edge true)⟩
    let p12 : RootedPath Rose2Vertex .base :=
      ⟨.base, (Quiver.Path.nil.cons (rose2Edge true)).cons (rose2Edge false)⟩
    let M : Finset (RootedPath Rose2Vertex .base) := {p0, p1, p2}
    let N : Finset (RootedPath Rose2Vertex .base) := {p1, p11, p12}
    let k : RootedPath Rose2Vertex .base → RootedPath Rose2Vertex .base → ℤ := fun m n =>
      if m = p0 ∧ n = p1 then 1
      else if m = p1 ∧ n = p11 then -1
      else if m = p2 ∧ n = p12 then -1
      else 0
    (∑ m ∈ M, ∑ n ∈ N, k m n • rootedMonomial (R := ℤ) m n = 0) ∧
    (∀ m ∈ M ∪ N, ¬ (p12 ≼ₚ m ∧ p12 ≠ m)) ∧
    (∑ m ∈ M.filter (· ≼ₚ p12), ∑ n ∈ N.filter (· ≼ₚ p12), k m n ≠ 0) := by
  classical
  let p0 : RootedPath Rose2Vertex .base := RootedPath.nil Rose2Vertex.base
  let p1 : RootedPath Rose2Vertex .base := ⟨.base, Quiver.Path.nil.cons (rose2Edge true)⟩
  let p2 : RootedPath Rose2Vertex .base := ⟨.base, Quiver.Path.nil.cons (rose2Edge false)⟩
  let p11 : RootedPath Rose2Vertex .base :=
    ⟨.base, (Quiver.Path.nil.cons (rose2Edge true)).cons (rose2Edge true)⟩
  let p12 : RootedPath Rose2Vertex .base :=
    ⟨.base, (Quiver.Path.nil.cons (rose2Edge true)).cons (rose2Edge false)⟩
  let M : Finset (RootedPath Rose2Vertex .base) := {p0, p1, p2}
  let N : Finset (RootedPath Rose2Vertex .base) := {p1, p11, p12}
  let k : RootedPath Rose2Vertex .base → RootedPath Rose2Vertex .base → ℤ := fun m n =>
    if m = p0 ∧ n = p1 then 1
    else if m = p1 ∧ n = p11 then -1
    else if m = p2 ∧ n = p12 then -1
    else 0
  have hp01 : p0 ≠ p1 := by
    intro h; have h' := congrArg RootedPath.length h; simp [p0, p1] at h'
  have hp02 : p0 ≠ p2 := by
    intro h; have h' := congrArg RootedPath.length h; simp [p0, p2] at h'
  have hp12 : p1 ≠ p2 := by
    intro h
    have h' := congrArg (fun p : RootedPath Rose2Vertex .base => errEdgeList p.2) h
    simp [p1, p2, errEdgeList] at h'
  have hp1_11 : p1 ≠ p11 := by
    intro h; have h' := congrArg RootedPath.length h; simp [p1, p11] at h'
  have hp1_12 : p1 ≠ p12 := by
    intro h; have h' := congrArg RootedPath.length h; simp [p1, p12] at h'
  have hp2_12 : p2 ≠ p12 := by
    intro h; have h' := congrArg RootedPath.length h; simp [p2, p12] at h'
  have hp11_12 : p11 ≠ p12 := by
    intro h
    have h' := congrArg (fun p : RootedPath Rose2Vertex .base => errEdgeList p.2) h
    simp [p11, p12, errEdgeList] at h'
  refine ⟨?_, ?_, ?_⟩
  · apply Subtype.ext
    rw [RootedLeavittPathAlgebra.val_sum, RootedLeavittPathAlgebra.val_zero]
    have hk01 : k p0 p1 = 1 := ite_eq_left ⟨rfl, rfl⟩
    have hk0_11 : k p0 p11 = 0 := by
      dsimp only [k]
      rw [ite_eq_right (fun h => hp1_11 h.2.symm), ite_eq_right (fun h => hp01 h.1),
        ite_eq_right (fun h => hp02 h.1)]
    have hk0_12 : k p0 p12 = 0 := by
      dsimp only [k]
      rw [ite_eq_right (fun h => hp1_12 h.2.symm), ite_eq_right (fun h => hp01 h.1),
        ite_eq_right (fun h => hp02 h.1)]
    have hk1_1 : k p1 p1 = 0 := by
      dsimp only [k]
      rw [ite_eq_right (fun h => hp01 h.1.symm), ite_eq_right (fun h => hp1_11 h.2),
        ite_eq_right (fun h => hp12 h.1)]
    have hk1_11 : k p1 p11 = -1 := by
      dsimp only [k]
      rw [ite_eq_right (fun h => hp01 h.1.symm), ite_eq_left ⟨rfl, rfl⟩]
    have hk1_12 : k p1 p12 = 0 := by
      dsimp only [k]
      rw [ite_eq_right (fun h => hp01 h.1.symm), ite_eq_right (fun h => hp11_12 h.2.symm),
        ite_eq_right (fun h => hp12 h.1)]
    have hk2_1 : k p2 p1 = 0 := by
      dsimp only [k]
      rw [ite_eq_right (fun h => hp02 h.1.symm),
        ite_eq_right (fun h => hp12 h.1.symm),
        ite_eq_right (fun h => hp1_12 h.2)]
    have hk2_11 : k p2 p11 = 0 := by
      dsimp only [k]
      rw [ite_eq_right (fun h => hp02 h.1.symm),
        ite_eq_right (fun h => hp12 h.1.symm),
        ite_eq_right (fun h => hp11_12 h.2)]
    have hk2_12 : k p2 p12 = -1 := by
      dsimp only [k]
      rw [ite_eq_right (fun h => hp02 h.1.symm),
        ite_eq_right (fun h => hp12 h.1.symm),
        ite_eq_left ⟨rfl, rfl⟩]
    have hN : N = insert p1 {p11, p12} := rfl
    have hsumN : ∀ m : RootedPath Rose2Vertex .base,
        (∑ n ∈ N, k m n • rootedMonomial (R := ℤ) m n) =
          k m p1 • rootedMonomial (R := ℤ) m p1 +
          (k m p11 • rootedMonomial (R := ℤ) m p11 +
            k m p12 • rootedMonomial (R := ℤ) m p12) := by
      intro m
      rw [hN, Finset.sum_insert (by simp [hp1_11, hp1_12]), Finset.sum_pair hp11_12]
    rw [Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hp01, hp02⟩),
      Finset.sum_pair hp12,
      hsumN, hsumN, hsumN, hk01, hk0_11, hk0_12, hk1_1, hk1_11, hk1_12, hk2_1, hk2_11, hk2_12]
    simp only [one_smul, zero_smul, zero_add, add_zero, neg_one_smul,
      RootedLeavittPathAlgebra.val_neg]
    have h01 : ((rootedMonomial (R := ℤ) p0 p1 : RootedLeavittPathAlgebra ℤ Rose2Vertex .base) :
        Quiver.RowFiniteLeavittPathAlgebra ℤ Rose2Vertex) =
        ghost (rose2Edge true) := by
      change ((rootedMonomial (R := ℤ) ⟨.base, Quiver.Path.nil⟩
          ⟨.base, Quiver.Path.nil.cons (rose2Edge true)⟩ :
          RootedLeavittPathAlgebra ℤ Rose2Vertex .base) :
          Quiver.RowFiniteLeavittPathAlgebra ℤ Rose2Vertex) =
        ghost (rose2Edge true)
      rw [val_rootedMonomial_of_eq (Subsingleton.elim _ _), rootedPathOfTerminus_mk]
      simp [realPath_nil, ghostPath_cons, ghostPath_nil, ghost_mul_vertex, vertex_mul_ghost]
    have h111 : ((rootedMonomial (R := ℤ) p1 p11 : RootedLeavittPathAlgebra ℤ Rose2Vertex .base) :
        Quiver.RowFiniteLeavittPathAlgebra ℤ Rose2Vertex) =
        arrow (rose2Edge true) * ghost (rose2Edge true) * ghost (rose2Edge true) := by
      rw [val_rootedMonomial_of_eq (Subsingleton.elim _ _)]
      dsimp only [p1, p11]
      simp [rootedPathOfTerminus_mk, realPath_cons, realPath_nil, vertex_mul_arrow,
        ghostPath_cons, ghostPath_nil, ghost_mul_vertex, mul_assoc]
    have h212 : ((rootedMonomial (R := ℤ) p2 p12 : RootedLeavittPathAlgebra ℤ Rose2Vertex .base) :
        Quiver.RowFiniteLeavittPathAlgebra ℤ Rose2Vertex) =
        arrow (rose2Edge false) * ghost (rose2Edge false) * ghost (rose2Edge true) := by
      rw [val_rootedMonomial_of_eq (Subsingleton.elim _ _)]
      dsimp only [p2, p12]
      simp [rootedPathOfTerminus_mk, realPath_cons, realPath_nil, vertex_mul_arrow,
        ghostPath_cons, ghostPath_nil, ghost_mul_vertex, mul_assoc]
    rw [h01, h111, h212]
    have hck2 : arrow (k := ℤ) (rose2Edge true) * ghost (rose2Edge true) +
        arrow (rose2Edge false) * ghost (rose2Edge false) = vertex .base := by
      have h := Quiver.RowFiniteLeavittPathAlgebra.sum_arrow_mul_ghost (k := ℤ)
        (u := Rose2Vertex.base) ⟨⟨⟨.base, rose2Edge true⟩⟩, inferInstance⟩
      have huniv : (@Set.finite_univ (Quiver.Star Rose2Vertex.base) inferInstance).toFinset =
          {⟨.base, rose2Edge true⟩, ⟨.base, rose2Edge false⟩} := by
        ext ⟨⟨⟩, b⟩; cases b <;> simp
      rw [huniv, Finset.sum_pair (fun h => Bool.noConfusion (eq_of_heq (Sigma.mk.inj h).2))] at h
      exact h
    have hmul := congrArg (fun a => a * ghost (k := ℤ) (rose2Edge true)) hck2
    rw [vertex_mul_ghost, add_mul] at hmul
    calc
      ghost (k := ℤ) (rose2Edge true) +
          (-(arrow (rose2Edge true) * ghost (rose2Edge true) * ghost (rose2Edge true)) +
            -(arrow (rose2Edge false) * ghost (rose2Edge false) * ghost (rose2Edge true)))
        = ghost (rose2Edge true) -
            (arrow (rose2Edge true) * ghost (rose2Edge true) * ghost (rose2Edge true) +
              arrow (rose2Edge false) * ghost (rose2Edge false) * ghost (rose2Edge true)) := by abel
      _ = ghost (rose2Edge true) - ghost (rose2Edge true) := by rw [hmul]
      _ = 0 := sub_self _
  · intro m hm ⟨hpre, hne⟩
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
    have hlen : p12.length ≤ m.length := hpre.length_le
    rcases hm with (rfl | rfl | rfl) | (rfl | rfl | rfl)
    · simp [p12] at hlen
    · simp [p12] at hlen
    · simp [p12] at hlen
    · simp [p12] at hlen
    · obtain ⟨t, ht⟩ := hpre.exists_append
      have htlen := congrArg RootedPath.length ht
      rw [RootedPath.length_append] at htlen
      cases t with
      | nil =>
        rw [RootedPath.append_nil] at ht
        exact hne ht.symm
      | cons _ _ =>
        dsimp [p12, p11] at htlen
        omega
    · exact hne rfl
  · have hp0_pre : p0 ≼ₚ p12 :=
      (isPrefix_iff p0 p12).2 ⟨p12.2, by
        dsimp only [p0]
        rw [RootedPath.nil_def, RootedPath.append_mk, Quiver.Path.nil_comp]⟩
    have hp1_pre : p1 ≼ₚ p12 :=
      (isPrefix_iff p1 p12).2 ⟨Quiver.Path.nil.cons (rose2Edge false), rfl⟩
    have hp2_not : ¬ p2 ≼ₚ p12 := by
      intro hpre
      obtain ⟨t, ht⟩ := hpre.exists_append
      have htlen := congrArg RootedPath.length ht
      rw [RootedPath.length_append] at htlen
      cases t with
      | nil =>
        rw [RootedPath.append_nil] at ht
        exact hp2_12 ht.symm
      | @cons _ _ t' e =>
        cases t' with
        | nil =>
          have hlist := congrArg (fun p : RootedPath Rose2Vertex .base => errEdgeList p.2) ht
          cases e <;> simp [p2, p12, RootedPath.append_def, Quiver.Path.comp_cons,
            errEdgeList] at hlist
        | cons _ _ =>
          dsimp [p2, p12] at htlen
          omega
    have hp11_not : ¬ p11 ≼ₚ p12 := by
      intro hpre
      obtain ⟨t, ht⟩ := hpre.exists_append
      have htlen := congrArg RootedPath.length ht
      rw [RootedPath.length_append] at htlen
      cases t with
      | nil =>
        rw [RootedPath.append_nil] at ht
        exact hp11_12 ht.symm
      | cons _ _ =>
        dsimp [p11, p12] at htlen
        omega
    have hp12_pre : p12 ≼ₚ p12 := IsPrefix.refl p12
    have hM_filt : M.filter (· ≼ₚ p12) = {p0, p1} := by
      ext x
      simp only [M, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hx⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (hp2_not hx)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hp0_pre⟩
        · exact ⟨Or.inr (Or.inl rfl), hp1_pre⟩
    have hN_filt : N.filter (· ≼ₚ p12) = {p1, p12} := by
      ext x
      simp only [N, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hx⟩
        · exact Or.inl rfl
        · exact False.elim (hp11_not hx)
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hp1_pre⟩
        · exact ⟨Or.inr (Or.inr rfl), hp12_pre⟩
    rw [hM_filt, hN_filt, Finset.sum_pair hp01, Finset.sum_pair hp1_12, Finset.sum_pair hp1_12]
    have hk01 : k p0 p1 = 1 := ite_eq_left ⟨rfl, rfl⟩
    have hk0_12 : k p0 p12 = 0 := by
      dsimp only [k]
      rw [ite_eq_right (fun h => hp1_12 h.2.symm), ite_eq_right (fun h => hp01 h.1),
        ite_eq_right (fun h => hp02 h.1)]
    have hk1_1 : k p1 p1 = 0 := by
      dsimp only [k]
      rw [ite_eq_right (fun h => hp01 h.1.symm), ite_eq_right (fun h => hp1_11 h.2),
        ite_eq_right (fun h => hp12 h.1)]
    have hk1_12 : k p1 p12 = 0 := by
      dsimp only [k]
      rw [ite_eq_right (fun h => hp01 h.1.symm), ite_eq_right (fun h => hp11_12 h.2.symm),
        ite_eq_right (fun h => hp12 h.1)]
    change k p0 p1 + k p0 p12 + (k p1 p1 + k p1 p12) ≠ 0
    rw [hk01, hk0_12, hk1_1, hk1_12]
    decide

/-- Simpler zero-matrix counterexample to `ch4-lem8`: `k = 0` represents `0 ∈ S(L_ℤ(R_2, base))`
with `B = {ε} ≠ {e₁, e₂} = C` despite out-degree `2 ≥ 2`. -/
theorem erratum_lem8_zero_matrix_counterexample :
    let B₀ : MaximalBasis Rose2Vertex .base := MaximalBasis.root Rose2Vertex.base
    let B₁ : MaximalBasis Rose2Vertex .base := rose2Basis
    let k : B₀.paths → B₁.paths → ℤ := fun _ _ => 0
    (∑ b : B₀.paths, ∑ c : B₁.paths, k b c • rootedMonomial (R := ℤ) b.1 c.1) ∈
      symmetricElements ℤ Rose2Vertex .base ∧ B₀.paths ≠ B₁.paths := by
  refine ⟨?_, ?_⟩
  · have h0 : (∑ b : (MaximalBasis.root Rose2Vertex.base).paths,
        ∑ c : rose2Basis.paths, (0 : ℤ) • rootedMonomial (R := ℤ) b.1 c.1) = 0 := by simp
    rw [h0, mem_symmetricElements_iff, star_zero]
  · intro h
    have hcard := congrArg Finset.card h
    rw [MaximalBasis.paths_root, Finset.card_singleton, rose2Basis_card] at hcard
    omega

/-- **Erratum 2 (Lemma 8 `ch4-lem8`, `main.tex` lines 532–545, unitary counterexample)**:
On the 2-loop rose `R_2`, taking the 3-leaf bases `B = {e₁, e₂ e₁, e₂²}` (`rose2Basis3`) and
`C = {e₂, e₁², e₁ e₂}` (`rose2Basis3'`), the permutation matrix `k` pairing
`(e₁, e₂), (e₂ e₁, e₁²), (e₂², e₁ e₂)` represents `x = e₁ e₂* + e₂ e₁* ∈ U(L_ℤ) ∩ S(L_ℤ)`:
`x` is both unitary (`IsOrthogonalBasisMatrix`) and symmetric, every row and column of `k` is
nonzero, every vertex has out-degree `2 ≥ 2`, yet `B ≠ C` (in fact `Disjoint B.paths C.paths`). -/
theorem erratum_lem8_unitary_counterexample :
    ∃ (k : rose2Basis3.paths → rose2Basis3'.paths → ℤ),
      (∀ b c, b.1.terminus ≠ c.1.terminus → k b c = 0) ∧
      IsOrthogonalBasisMatrix rose2Basis3 rose2Basis3' k ∧
      (∀ b, ∃ c, k b c ≠ 0) ∧
      (∀ c, ∃ b, k b c ≠ 0) ∧
      basisMatrixElement ℤ rose2Basis3 rose2Basis3' k ∈
        symmetricElements ℤ Rose2Vertex .base ∧
      basisMatrixElement ℤ rose2Basis3 rose2Basis3' k ∈
        unitary (RootedLeavittPathAlgebra ℤ Rose2Vertex .base) ∧
      rose2Basis3.paths ≠ rose2Basis3'.paths := by
  classical
  let σ : rose2Basis3.paths ≃ rose2Basis3'.paths :=
    { toFun := fun b =>
        if b.1 = rose2P1 then ⟨rose2P2, mem_rose2Basis3'_p2⟩
        else if b.1 = rose2P21 then ⟨rose2P11, mem_rose2Basis3'_p11⟩
        else ⟨rose2P12, mem_rose2Basis3'_p12⟩
      invFun := fun c =>
        if c.1 = rose2P2 then ⟨rose2P1, mem_rose2Basis3_p1⟩
        else if c.1 = rose2P11 then ⟨rose2P21, mem_rose2Basis3_p21⟩
        else ⟨rose2P22, mem_rose2Basis3_p22⟩
      left_inv := fun ⟨b, hb⟩ => by
        have hb' := hb
        rw [rose2Basis3_paths, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hb'
        rcases hb' with rfl | rfl | rfl
        · simp
        · simp [rose2P1_ne_rose2P21.symm, rose2P2_ne_rose2P11.symm]
        · simp [rose2P1_ne_rose2P22.symm, rose2P21_ne_rose2P22.symm,
            rose2P2_ne_rose2P12.symm, rose2P11_ne_rose2P12.symm]
      right_inv := fun ⟨c, hc⟩ => by
        have hc' := hc
        rw [rose2Basis3'_paths, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hc'
        rcases hc' with rfl | rfl | rfl
        · simp
        · simp [rose2P2_ne_rose2P11.symm, rose2P1_ne_rose2P21.symm]
        · simp [rose2P2_ne_rose2P12.symm, rose2P11_ne_rose2P12.symm,
            rose2P1_ne_rose2P22.symm, rose2P21_ne_rose2P22.symm] }
  let k : rose2Basis3.paths → rose2Basis3'.paths → ℤ := fun b c => if σ b = c then 1 else 0
  have hK : IsOrthogonalBasisMatrix rose2Basis3 rose2Basis3' k :=
    { terminus_eq := fun b c h => False.elim (h (Subsingleton.elim _ _))
      row_orthonormal := fun b₁ b₂ => by
        rw [Finset.sum_eq_single (σ b₁)]
        · dsimp only [k]
          by_cases h : b₁ = b₂
          · subst h; simp
          · have hs : σ b₂ ≠ σ b₁ := fun heq => h (σ.injective heq.symm)
            rw [ite_eq_left rfl, ite_eq_right hs, ite_eq_right h, mul_zero]
        · intro c _ hc
          dsimp only [k]
          rw [ite_eq_right hc.symm, zero_mul]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      col_orthonormal := fun c₁ c₂ => by
        rw [Finset.sum_eq_single (σ.symm c₁)]
        · dsimp only [k]
          have h1 : σ (σ.symm c₁) = c₁ := σ.apply_symm_apply c₁
          by_cases h : c₁ = c₂
          · subst h; simp [h1]
          · have hs : σ (σ.symm c₁) ≠ c₂ := by rw [h1]; exact h
            rw [ite_eq_left h1, ite_eq_right hs, ite_eq_right h, mul_zero]
        · intro b _ hb
          dsimp only [k]
          have hne : σ b ≠ c₁ := fun heq => hb (by rw [← heq, σ.symm_apply_apply])
          rw [ite_eq_right hne, zero_mul]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _)) }
  have hx_eq : basisMatrixElement ℤ rose2Basis3 rose2Basis3' k =
      rootedMonomial rose2P1 rose2P2 + rootedMonomial rose2P2 rose2P1 := by
    rw [basisMatrixElement_def]
    have h1 : ∀ b : rose2Basis3.paths,
        (∑ c : rose2Basis3'.paths, k b c • rootedMonomial (R := ℤ) b.1 c.1) =
          rootedMonomial (R := ℤ) b.1 (σ b).1 := by
      intro b
      rw [Finset.sum_eq_single (σ b)]
      · dsimp only [k]; rw [ite_eq_left rfl, one_smul]
      · intro c _ hc; dsimp only [k]; rw [ite_eq_right hc.symm, zero_smul]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    have hsum1 : (∑ b : rose2Basis3.paths,
        ∑ c : rose2Basis3'.paths, k b c • rootedMonomial (R := ℤ) b.1 c.1) =
        ∑ b : rose2Basis3.paths, rootedMonomial (R := ℤ) b.1 (σ b).1 :=
      Finset.sum_congr rfl (fun b _ => h1 b)
    change (∑ b : rose2Basis3.paths,
      ∑ c : rose2Basis3'.paths, k b c • rootedMonomial (R := ℤ) b.1 c.1) = _
    rw [hsum1]
    have huniv : (Finset.univ : Finset rose2Basis3.paths) =
        {⟨rose2P1, mem_rose2Basis3_p1⟩, ⟨rose2P21, mem_rose2Basis3_p21⟩,
          ⟨rose2P22, mem_rose2Basis3_p22⟩} := by
      ext ⟨b, hb⟩
      have hb' := hb
      rw [rose2Basis3_paths, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hb'
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      exact hb'
    rw [huniv, Finset.sum_insert (by simp [rose2P1_ne_rose2P21, rose2P1_ne_rose2P22]),
      Finset.sum_insert (by simp [rose2P21_ne_rose2P22]), Finset.sum_singleton]
    have hs1 : (σ ⟨rose2P1, mem_rose2Basis3_p1⟩).1 = rose2P2 := by simp [σ]
    have hs21 : (σ ⟨rose2P21, mem_rose2Basis3_p21⟩).1 = rose2P11 := by
      simp [σ, rose2P1_ne_rose2P21.symm]
    have hs22 : (σ ⟨rose2P22, mem_rose2Basis3_p22⟩).1 = rose2P12 := by
      simp [σ, rose2P1_ne_rose2P22.symm, rose2P21_ne_rose2P22.symm]
    rw [hs1, hs21, hs22]
    dsimp only
    congr 1
    apply Subtype.ext
    rw [RootedLeavittPathAlgebra.val_add,
      val_rootedMonomial_of_eq (Subsingleton.elim _ _),
      val_rootedMonomial_of_eq (Subsingleton.elim _ _),
      val_rootedMonomial_of_eq (Subsingleton.elim _ _),
      rose2P21_def, rose2P11_def, rose2P22_def, rose2P12_def, rose2P2_def, rose2P1_def,
      rootedPathOfTerminus_mk, rootedPathOfTerminus_mk, rootedPathOfTerminus_mk]
    have hck2 : arrow (k := ℤ) (rose2Edge true) * ghost (rose2Edge true) +
        arrow (rose2Edge false) * ghost (rose2Edge false) = vertex .base := by
      have h := Quiver.RowFiniteLeavittPathAlgebra.sum_arrow_mul_ghost (k := ℤ)
        (u := Rose2Vertex.base) ⟨⟨⟨.base, rose2Edge true⟩⟩, inferInstance⟩
      have huniv' : (@Set.finite_univ (Quiver.Star Rose2Vertex.base) inferInstance).toFinset =
          {⟨.base, rose2Edge true⟩, ⟨.base, rose2Edge false⟩} := by
        ext ⟨⟨⟩, b⟩; cases b <;> simp
      rw [huniv', Finset.sum_pair (fun h => Bool.noConfusion (eq_of_heq (Sigma.mk.inj h).2))] at h
      exact h
    have hmul := congrArg (fun a =>
      arrow (k := ℤ) (rose2Edge false) * a * ghost (rose2Edge true)) hck2
    rw [arrow_mul_vertex, mul_add, add_mul] at hmul
    simpa [realPath_cons, realPath_nil, ghostPath_cons, ghostPath_nil,
      vertex_mul_arrow, ghost_mul_vertex, mul_assoc] using hmul
  refine ⟨k, hK.terminus_eq, hK,
    fun b => ⟨σ b, by dsimp only [k]; rw [ite_eq_left rfl]; decide⟩,
    fun c => ⟨σ.symm c, by dsimp only [k]; rw [ite_eq_left (σ.apply_symm_apply c)]; decide⟩,
    ?_, basisMatrixElement_mem_unitary ℤ rose2Basis3 rose2Basis3' k hK, ?_⟩
  · rw [mem_symmetricElements_iff, hx_eq, star_add, star_rootedMonomial, star_rootedMonomial,
      add_comm]
  · intro heq
    have hmem : rose2P1 ∈ rose2Basis3'.paths := heq ▸ mem_rose2Basis3_p1
    rw [rose2Basis3'_paths, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h1 | h1
    · exact rose2P1_ne_rose2P2 h1
    · exact rose2P1_ne_rose2P11 h1
    · exact rose2P1_ne_rose2P12 h1

/-- **Standard-Lean-axioms disproof of Lemma 10 `ch4-lem8` (`main.tex` lines 532–545)**:
the universal claim that any matrix-like symmetric element `∑ b, ∑ c, k b c • b c* ∈ S(L_ℤ(G, r))`
satisfies `B = C` is false under all standing hypotheses (locally finite, sinkless,
`T(b) ≠ T(c) → k b c = 0`). -/
theorem erratum_lem8_basis_eq_false :
    ¬ ∀ (V : Type) [Quiver.{0} V]
        [∀ v : V, Finite (Σ w : V, v ⟶ w)]
        [∀ v : V, Nonempty (Σ w : V, v ⟶ w)]
        (r : V) (B C : MaximalBasis V r) (k : B.paths → C.paths → ℤ),
        (∀ b c, b.1.terminus ≠ c.1.terminus → k b c = 0) →
        (∑ b : B.paths, ∑ c : C.paths,
          k b c • rootedMonomial (R := ℤ) b.1 c.1) ∈ symmetricElements ℤ V r →
        B.paths = C.paths := by
  intro h
  obtain ⟨k, hterm, _, _, _, hsym, _, hne⟩ := erratum_lem8_unitary_counterexample
  rw [basisMatrixElement_def] at hsym
  exact hne (h Rose2Vertex Rose2Vertex.base rose2Basis3 rose2Basis3' k hterm hsym)

/-- Stronger disproof of Lemma 10 `ch4-lem8`: `B = C` remains false even when the matrix
is orthogonal (unitary element with every row and column nonzero), every vertex has out-degree
`≥ 2`, and the graph is strongly connected. -/
theorem erratum_lem8_nonzero_unitary_basis_eq_false :
    ¬ ∀ (V : Type) [Quiver.{0} V]
        [∀ v : V, Finite (Σ w : V, v ⟶ w)]
        [∀ v : V, Nonempty (Σ w : V, v ⟶ w)]
        (_hdeg : ∀ v : V, 2 ≤ Nat.card (Σ w : V, v ⟶ w))
        (_hconn : ∀ u v : V, Nonempty (Quiver.Path u v))
        (r : V) (B C : MaximalBasis V r) (k : B.paths → C.paths → ℤ),
        IsOrthogonalBasisMatrix B C k →
        (∀ b, ∃ c, k b c ≠ 0) →
        (∀ c, ∃ b, k b c ≠ 0) →
        basisMatrixElement ℤ B C k ∈ symmetricElements ℤ V r →
        B.paths = C.paths := by
  intro h
  obtain ⟨k, _, hK, hrow, hcol, hsym, _, hne⟩ := erratum_lem8_unitary_counterexample
  have hdeg : ∀ v : Rose2Vertex, 2 ≤ Nat.card (Σ w : Rose2Vertex, v ⟶ w) := fun v => by
    cases v
    rw [Nat.card_eq_fintype_card]
    have hc : Fintype.card (Σ w : Rose2Vertex, Rose2Vertex.base ⟶ w) = 2 := by decide
    exact hc ▸ le_rfl
  have hconn : ∀ u v : Rose2Vertex, Nonempty (Quiver.Path u v) := fun u v => by
    cases u; cases v; exact ⟨Quiver.Path.nil⟩
  exact hne (h Rose2Vertex hdeg hconn Rose2Vertex.base rose2Basis3 rose2Basis3' k
    hK hrow hcol hsym)

private theorem unique_arrow_eq {W : Type} (instQ : Quiver.{0} W)
    (huniq : ∀ u : W, Subsingleton (Σ w : W, @Quiver.Hom W instQ u w))
    {a b : W} (e₁ e₂ : @Quiver.Hom W instQ a b) : e₁ = e₂ := by
  have he : (⟨b, e₁⟩ : Σ w : W, @Quiver.Hom W instQ a w) = ⟨b, e₂⟩ := (huniq a).elim _ _
  exact eq_of_heq (Sigma.mk.inj he).2

private theorem unique_arrow_commutative {W : Type} (instQ : Quiver.{0} W) [Subsingleton W]
    (hfin : ∀ u : W, Finite (Σ w : W, @Quiver.Hom W instQ u w))
    (hne : ∀ u : W, Nonempty (Σ w : W, @Quiver.Hom W instQ u w))
    (huniq : ∀ u : W, Subsingleton (Σ w : W, @Quiver.Hom W instQ u w)) (r : W)
    (g₁ g₂ : @HigmanThompsonGroup W instQ r hfin) :
    g₁ * g₂ = g₂ * g₁ := by
  let _ : Quiver.{0} W := instQ
  let _ : ∀ u : W, Finite (Σ w : W, u ⟶ w) := hfin
  let _ : ∀ u : W, Fintype (Σ w : W, u ⟶ w) := fun u => Fintype.ofFinite _
  obtain ⟨⟨w₀, e₀'⟩⟩ := hne r
  have hw₀ : w₀ = r := Subsingleton.elim _ _
  cases hw₀
  let e₀ : r ⟶ r := e₀'
  have hck2_e₀ : arrow (k := ℤ) e₀ * ghost e₀ = vertex r := by
    have hck2 := Quiver.RowFiniteLeavittPathAlgebra.sum_arrow_mul_ghost (k := ℤ)
      (u := r) ⟨⟨⟨r, e₀⟩⟩, inferInstance⟩
    have huniv : (@Set.finite_univ (Quiver.Star r) inferInstance).toFinset = {⟨r, e₀⟩} := by
      ext y; simp [(huniq r).elim y ⟨r, e₀⟩]
    rw [huniv, Finset.sum_singleton] at hck2
    exact hck2
  have hck1_e₀ : ghost (k := ℤ) e₀ * arrow e₀ = vertex r :=
    ghost_mul_arrow_self e₀
  let u : RootedLeavittPathAlgebra ℤ W r :=
    ⟨arrow e₀, vertex_mul_arrow e₀, arrow_mul_vertex e₀⟩
  let v : RootedLeavittPathAlgebra ℤ W r :=
    ⟨ghost e₀, vertex_mul_ghost e₀, ghost_mul_vertex e₀⟩
  have huv : u * v = 1 := Subtype.ext hck2_e₀
  have hvu : v * u = 1 := Subtype.ext hck1_e₀
  have hcomm_uv : Commute u v := huv.trans hvu.symm
  have hreal_pow : ∀ {w : W} (p : Quiver.Path r w),
      realPath (k := ℤ) p = (u ^ p.length : RootedLeavittPathAlgebra ℤ W r).1 := by
    intro w p
    induction p with
    | nil => simp [realPath_nil]
    | @cons x y p' f ih =>
      obtain rfl : r = x := Subsingleton.elim _ _
      obtain rfl : y = r := Subsingleton.elim _ _
      have hf : f = e₀ := unique_arrow_eq instQ huniq f e₀
      subst hf
      rw [realPath_cons, ih, Quiver.Path.length_cons, pow_succ,
        RootedLeavittPathAlgebra.val_mul]
  have hghost_pow : ∀ {w : W} (q : Quiver.Path r w),
      ghostPath (k := ℤ) q = (v ^ q.length : RootedLeavittPathAlgebra ℤ W r).1 := by
    intro w q
    induction q with
    | nil => simp [ghostPath_nil]
    | @cons x y q' f ih =>
      obtain rfl : r = x := Subsingleton.elim _ _
      obtain rfl : y = r := Subsingleton.elim _ _
      have hf : f = e₀ := unique_arrow_eq instQ huniq f e₀
      subst hf
      rw [ghostPath_cons, ih, Quiver.Path.length_cons, pow_succ',
        RootedLeavittPathAlgebra.val_mul]
  have halg_comm : ∀ x y : RootedLeavittPathAlgebra ℤ W r, x * y = y * x := by
    have hgen_comm : ∀ (p : RootedPath W r) (qp : Quiver.Path r p.terminus)
        (q : RootedPath W r) (qq : Quiver.Path r q.terminus),
        rootedPathPair (R := ℤ) p qp * rootedPathPair (R := ℤ) q qq =
          rootedPathPair (R := ℤ) q qq * rootedPathPair (R := ℤ) p qp := by
      intro p qp q qq
      have hp : rootedPathPair (R := ℤ) p qp = u ^ p.2.length * v ^ qp.length := by
        apply Subtype.ext
        rw [val_rootedPathPair, hreal_pow p.2, hghost_pow qp, RootedLeavittPathAlgebra.val_mul]
      have hq : rootedPathPair (R := ℤ) q qq = u ^ q.2.length * v ^ qq.length := by
        apply Subtype.ext
        rw [val_rootedPathPair, hreal_pow q.2, hghost_pow qq, RootedLeavittPathAlgebra.val_mul]
      rw [hp, hq]
      have h1 : Commute (u ^ p.2.length) (u ^ q.2.length * v ^ qq.length) :=
        ((Commute.refl u).pow_pow p.2.length q.2.length).mul_right
          (hcomm_uv.pow_pow p.2.length qq.length)
      have h2 : Commute (v ^ qp.length) (u ^ q.2.length * v ^ qq.length) :=
        (hcomm_uv.symm.pow_pow qp.length q.2.length).mul_right
          ((Commute.refl v).pow_pow qp.length qq.length)
      exact h1.mul_left h2
    intro x y
    obtain ⟨n₁, k₁, m₁, q₁, rfl⟩ := exists_finset_rootedPathPair_eq x
    obtain ⟨n₂, k₂, m₂, q₂, rfl⟩ := exists_finset_rootedPathPair_eq y
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_mul_assoc, mul_smul_comm]
    rw [hgen_comm (m₁ j) (q₁ j) (m₂ i) (q₂ i), smul_comm]
  apply embedHT_injective ℤ
  apply Subtype.ext
  rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul]
  exact halg_comm _ _

private theorem mulEquiv_isEmpty_of_unique_arrow {G₀ : Type} [Group G₀]
    (hnotcomm : ∃ a b : G₀, a * b ≠ b * a)
    {W : Type} [Quiver.{0} W] [Subsingleton W]
    [∀ u : W, Finite (Σ w : W, u ⟶ w)] [∀ u : W, Nonempty (Σ w : W, u ⟶ w)]
    (huniq : ∀ u : W, Subsingleton (Σ w : W, u ⟶ w)) (r : W) :
    IsEmpty (G₀ ≃* HigmanThompsonGroup W r) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨a, b, hab⟩ := hnotcomm
  have h1 : e (a * b) = e (b * a) := by
    rw [map_mul, map_mul]
    exact @unique_arrow_commutative W ‹_› ‹_› ‹_› ‹_› huniq r (e a) (e b)
  exact hab (e.injective h1)

/-- **Sharpness of `v ≠ w` in Corollary 1**: applying out-splitting `G(w ↪ v)` to `R_2` with
`v = w = base` and `θ = id` produces the 1-loop rose `R_1` whose Higman-Thompson group is abelian
(`≃ ℤ`), whereas `HT(T(R_2, base))` is non-abelian (`rose2_HT_not_comm`), so they cannot be
isomorphic. -/
theorem cor1_same_vertex_non_isomorphic :
    IsEmpty (HigmanThompsonGroup Rose2Vertex .base ≃*
      @HigmanThompsonGroup Rose2Vertex (outSplitQuiver Rose2Vertex.base Rose2Vertex.base id)
        .base (finite_outSplitStar Rose2Vertex.base Rose2Vertex.base id)) := by
  have hfin0 : ∀ u : Rose2Vertex, Finite (Σ w : Rose2Vertex, u ⟶ w) := by
    rintro ⟨⟩
    exact Finite.of_equiv Bool
      { toFun := fun b => ⟨.base, rose2Edge b⟩
        invFun := fun x => by cases x.1; exact x.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨⟩, _⟩ => rfl }
  have hfin : ∀ u : Rose2Vertex,
      Finite (Σ w : Rose2Vertex,
        @Quiver.Hom Rose2Vertex (outSplitQuiver Rose2Vertex.base Rose2Vertex.base id) u w) :=
    @finite_outSplitStar Rose2Vertex instQuiverRose2Vertex hfin0
      Rose2Vertex.base Rose2Vertex.base id
  have huniq : ∀ u : Rose2Vertex,
      Subsingleton (Σ w : Rose2Vertex,
        @Quiver.Hom Rose2Vertex (outSplitQuiver Rose2Vertex.base Rose2Vertex.base id) u w) := by
    intro u
    cases u
    refine ⟨fun x y => ?_⟩
    rcases x with ⟨wx, ax⟩
    cases wx
    rcases y with ⟨wy, ay⟩
    cases wy
    cases ax with
    | old e hnot => exact False.elim (hnot ⟨.base, e⟩ rfl)
    | bridge =>
      cases ay with
      | old e hnot => exact False.elim (hnot ⟨.base, e⟩ rfl)
      | bridge => rfl
  have hne : ∀ u : Rose2Vertex,
      Nonempty (Σ w : Rose2Vertex,
        @Quiver.Hom Rose2Vertex (outSplitQuiver Rose2Vertex.base Rose2Vertex.base id) u w) := by
    rintro ⟨⟩
    exact ⟨⟨.base,
      (@OutSplitArrow.bridge Rose2Vertex instQuiverRose2Vertex
        Rose2Vertex.base Rose2Vertex.base id :
        @Quiver.Hom Rose2Vertex (outSplitQuiver Rose2Vertex.base Rose2Vertex.base id)
          .base .base)⟩⟩
  exact @mulEquiv_isEmpty_of_unique_arrow
    (HigmanThompsonGroup Rose2Vertex .base) _
    ⟨rose2Swap12Rep.toGroup, rose2Swap23Rep.toGroup, rose2_HT_not_comm⟩
    Rose2Vertex (outSplitQuiver Rose2Vertex.base Rose2Vertex.base id) _ hfin hne huniq .base

/-- Vertex set of the 2-vertex sink graph `root ⇉ sink`. -/
inductive TwoArrowSinkVertex : Type
  | root
  | sink
  deriving DecidableEq

/-- Quiver `root ⇉ sink` with two parallel edges from `root` to `sink` and no outgoing edges
from `sink`. -/
instance instQuiverTwoArrowSinkVertex : Quiver.{0} TwoArrowSinkVertex where
  Hom a b := match a, b with
    | .root, .sink => Bool
    | _, _ => Empty

instance instFiniteTwoArrowSinkStar (u : TwoArrowSinkVertex) :
    Finite (Σ w : TwoArrowSinkVertex, u ⟶ w) := by
  cases u
  · refine @Finite.of_injective _ Bool _
      (fun x : Σ w : TwoArrowSinkVertex, TwoArrowSinkVertex.root ⟶ w =>
        match x with
        | ⟨.root, e⟩ => Empty.elim e
        | ⟨.sink, b⟩ => (b : Bool)) ?_
    rintro ⟨w₁, e₁⟩ ⟨w₂, e₂⟩ h
    cases w₁ <;> cases w₂
    · exact Empty.elim e₁
    · exact Empty.elim e₁
    · exact Empty.elim e₂
    · cases h; rfl
  · exact @Finite.of_injective _ Empty _
      (fun x : Σ w : TwoArrowSinkVertex, TwoArrowSinkVertex.sink ⟶ w =>
        match x with
        | ⟨.root, e⟩ => Empty.elim e
        | ⟨.sink, e⟩ => Empty.elim e)
      (fun x => match x with | ⟨.root, e⟩ => Empty.elim e | ⟨.sink, e⟩ => Empty.elim e)

private theorem eq_smul_one_of_isEmpty_hom {V : Type} [Quiver.{0} V] (r : V)
    (hempty : ∀ a b : V, IsEmpty (a ⟶ b))
    (y : RootedLeavittPathAlgebra ℤ V r) :
    ∃ c : ℤ, y = c • 1 := by
  obtain ⟨n, k, m, q, rfl⟩ := exists_finset_rootedPathPair_eq y
  refine ⟨∑ i : Fin n, k i, ?_⟩
  rw [Finset.sum_smul]
  suffices h1 : ∀ (p : RootedPath V r) (qp : Quiver.Path r p.terminus),
      rootedPathPair (R := ℤ) p qp = 1 by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1 (m i) (q i)]
    exact (Int.cast_smul_eq_zsmul ℤ (k i) (1 : RootedLeavittPathAlgebra ℤ V r)).symm
  intro p qp
  rcases p with ⟨b, p⟩
  cases p with
  | nil =>
    cases qp with
    | nil =>
      apply Subtype.ext
      change realPath (k := ℤ) (Quiver.Path.nil : Quiver.Path r r) *
        ghostPath (Quiver.Path.nil : Quiver.Path r r) = (1 : RootedLeavittPathAlgebra ℤ V r).1
      rw [realPath_nil, ghostPath_nil, vertex_mul_self, RootedLeavittPathAlgebra.val_one]
    | cons _ f => exact False.elim ((hempty _ _).elim f)
  | cons _ f => exact False.elim ((hempty _ _).elim f)

/-- **Sharpness of non-sinkness in Section 4, Lemma 11 (`ch4-lem11`), and Theorem 2**:
On `root ⇉ sink`, vanishing the loop-free sink `sink` produces `{root}` with zero edges where
`L_ℤ(G_{sink}, root)` has no nonzero nilpotents, whereas `L_ℤ(G, root)` has the nonzero nilpotent
`e₁ e₂*`, so `L_ℤ(G, root) ≇ L_ℤ(G_{sink}, root)`. -/
theorem erratum_vanish_sink_non_isomorphic :
    IsEmpty (TwoArrowSinkVertex.sink ⟶ TwoArrowSinkVertex.sink) ∧
    (∃ x : RootedLeavittPathAlgebra ℤ TwoArrowSinkVertex .root, x ≠ 0 ∧ x * x = 0) ∧
    (∀ y : @RootedLeavittPathAlgebra ℤ _ (VanishedVertex TwoArrowSinkVertex TwoArrowSinkVertex.sink)
      (vanishVertexQuiver TwoArrowSinkVertex.sink) ⟨.root, by decide⟩,
      y * y = 0 → y = 0) := by
  refine ⟨⟨fun e => nomatch e⟩, ?_, ?_⟩
  · let e₁ : TwoArrowSinkVertex.root ⟶ .sink := true
    let e₂ : TwoArrowSinkVertex.root ⟶ .sink := false
    let p₁ : Quiver.Path TwoArrowSinkVertex.root .sink := Quiver.Path.nil.cons e₁
    let p₂ : Quiver.Path TwoArrowSinkVertex.root .sink := Quiver.Path.nil.cons e₂
    let rp₁ : RootedPath TwoArrowSinkVertex .root := ⟨.sink, p₁⟩
    let x : RootedLeavittPathAlgebra ℤ TwoArrowSinkVertex .root :=
      rootedPathPair rp₁ p₂
    have hx_val : x.1 = arrow (k := ℤ) e₁ * ghost e₂ := by
      change realPath (k := ℤ) p₁ * ghostPath p₂ = arrow (k := ℤ) e₁ * ghost e₂
      dsimp only [p₁, p₂]
      rw [realPath_cons, realPath_nil, vertex_mul_arrow,
        ghostPath_cons, ghostPath_nil, ghost_mul_vertex]
    refine ⟨x, ?_, ?_⟩
    · intro hx0
      have hval := congrArg (fun a : RootedLeavittPathAlgebra ℤ TwoArrowSinkVertex .root =>
        ghost (k := ℤ) e₁ * a.1 * arrow e₂) hx0
      rw [hx_val, RootedLeavittPathAlgebra.val_zero, mul_zero, zero_mul] at hval
      have h1 : ghost (k := ℤ) e₁ * (arrow e₁ * ghost e₂) * arrow e₂ =
          vertex TwoArrowSinkVertex.sink := by
        calc
          ghost (k := ℤ) e₁ * (arrow e₁ * ghost e₂) * arrow e₂
            = (ghost e₁ * arrow e₁) * (ghost e₂ * arrow e₂) := by simp only [mul_assoc]
          _ = vertex TwoArrowSinkVertex.sink * vertex TwoArrowSinkVertex.sink := by
              rw [ghost_mul_arrow_self e₁, ghost_mul_arrow_self e₂]
          _ = vertex TwoArrowSinkVertex.sink := vertex_mul_self _
      rw [h1] at hval
      exact vertex_ne_zero (k := ℤ) TwoArrowSinkVertex.sink hval
    · apply Subtype.ext
      rw [RootedLeavittPathAlgebra.val_mul, hx_val, RootedLeavittPathAlgebra.val_zero]
      have hne : (⟨.sink, e₂⟩ : Σ w : TwoArrowSinkVertex, .root ⟶ w) ≠ ⟨.sink, e₁⟩ := by
        intro h
        exact Bool.noConfusion (eq_of_heq (Sigma.mk.inj h).2)
      calc
        (arrow (k := ℤ) e₁ * ghost e₂) * (arrow e₁ * ghost e₂)
          = arrow e₁ * (ghost e₂ * arrow e₁) * ghost e₂ := by simp only [mul_assoc]
        _ = 0 := by rw [ghost_mul_arrow_of_ne hne, mul_zero, zero_mul]
  · intro y hy2
    let _ : Quiver.{0} (VanishedVertex TwoArrowSinkVertex TwoArrowSinkVertex.sink) :=
      vanishVertexQuiver TwoArrowSinkVertex.sink
    let r₀ : VanishedVertex TwoArrowSinkVertex TwoArrowSinkVertex.sink := ⟨.root, by decide⟩
    have hempty_arrow : ∀ a b : VanishedVertex TwoArrowSinkVertex TwoArrowSinkVertex.sink,
        IsEmpty (a ⟶ b) := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      refine ⟨fun f => ?_⟩
      cases f with
      | direct e =>
        cases a
        · cases b
          · exact nomatch e
          · exact hb rfl
        · exact nomatch e
      | via _ e₂ => exact nomatch e₂
    obtain ⟨c, rfl⟩ := eq_smul_one_of_isEmpty_hom r₀ hempty_arrow y
    have hc2 : (c * c) • (1 : RootedLeavittPathAlgebra ℤ
        (VanishedVertex TwoArrowSinkVertex TwoArrowSinkVertex.sink) r₀) = 0 := by
      calc
        (c * c) • (1 : RootedLeavittPathAlgebra ℤ
            (VanishedVertex TwoArrowSinkVertex TwoArrowSinkVertex.sink) r₀)
          = c • (c • 1) := mul_smul c c 1
        _ = (c • 1) * (c • 1) := by rw [smul_mul_assoc, one_mul]
        _ = 0 := hy2
    have hc2_val : (c * c : ℤ) • vertex (k := ℤ) r₀ = 0 := by
      have h1 : (((c * c : ℤ) • (1 : RootedLeavittPathAlgebra ℤ _ r₀)) :
          Quiver.RowFiniteLeavittPathAlgebra ℤ _) = (c * c : ℤ) • vertex (k := ℤ) r₀ :=
        (RootedLeavittPathAlgebra.val_smul (c * c) (1 : RootedLeavittPathAlgebra ℤ _ r₀)).trans
          (congrArg ((c * c : ℤ) • ·) RootedLeavittPathAlgebra.val_one)
      have h2 : (c * c : ℤ) • (1 : RootedLeavittPathAlgebra ℤ _ r₀) = 0 :=
        (Int.cast_smul_eq_zsmul ℤ (c * c) (1 : RootedLeavittPathAlgebra ℤ _ r₀)).trans hc2
      exact h1.symm.trans ((congrArg Subtype.val h2).trans RootedLeavittPathAlgebra.val_zero)
    have hc0 : c = 0 := mul_self_eq_zero.1 ((smul_vertex_eq_zero_iff ℤ r₀ (c * c)).1 hc2_val)
    rw [hc0, zero_smul]

theorem erratum_vanish_sink_not_starAlgEquiv :
    IsEmpty (RootedLeavittPathAlgebra ℤ TwoArrowSinkVertex .root ≃⋆ₐ[ℤ]
      @RootedLeavittPathAlgebra ℤ _ (VanishedVertex TwoArrowSinkVertex TwoArrowSinkVertex.sink)
        (vanishVertexQuiver TwoArrowSinkVertex.sink) ⟨.root, by decide⟩) := by
  obtain ⟨_, ⟨x, hx0, hx2⟩, hred⟩ := erratum_vanish_sink_non_isomorphic
  refine ⟨fun e => ?_⟩
  have he2 : e x * e x = 0 := by rw [← map_mul, hx2, map_zero]
  exact hx0 (e.injective ((hred (e x) he2).trans (map_zero e).symm))

end ErrataAndSharpness

end Papers.arxiv_2504_01363
