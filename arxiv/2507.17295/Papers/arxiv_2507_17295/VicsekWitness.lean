module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengjie Yang, Ching Hua Lee, "Beyond
   symmetry protection: Robust feedback-enforced edge states in non-Hermitian stacked quantum
   spin Hall systems", arXiv:2507.17295 (v3), https://arxiv.org/abs/2507.17295v3, DOI:
   https://doi.org/10.1016/j.newton.2026.100726. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17295.RealSpaceWitnesses
public import Papers.arxiv_2507_17295.VicsekQuadrantCerts

import Mathlib.Tactic.Positivity

/-!
# Generation-1 Vicsek Fractal Bulk-to-Edge Non-Vacuity Witness

This module constructs `exists_nonvacuous_vicsekFractal_bulk_to_edge` instantiating
`vicsekFractal_bulk_to_edge_localization` on `vicsekFractal 1` with 8-neighbor Moore boundary
`mooreEdgeSites (vicsekFractal 1)` under standard Lean axioms.

## Main results

* `exists_nonvacuous_vicsekFractal_bulk_to_edge`: joint-hypothesis non-vacuity witness on
  `vicsekFractal 1` with $\gamma_1 = -\gamma_2 \ne 0$, nonzero masses and couplings, initial Moore
  ratio $\rho(0) = -44 / 36 < 0$, and asymptotic edge dominance $\rho(t) \to \rho[\psi_*] > 0$.

## Source correspondence

* `arxiv_v3.tex` (`arXiv:2507.17295v3`):
  * Fig. 5 & Supp. Mat. Section S11: `exists_nonvacuous_vicsekFractal_bulk_to_edge`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_17295

open scoped Matrix

section VicsekWitness

/-! ### Section 1: Quadrant Reflection Equivalence `vicsekEquiv` and Adjacency -/

private def inVicsek1 (p : ℤ × ℤ) : Bool :=
  (4 ≤ p.1 && p.1 < 8 && 0 ≤ p.2 && p.2 < 12) || (0 ≤ p.1 && p.1 < 12 && 4 ≤ p.2 && p.2 < 8)

private lemma mem_vicsekFractal_one_iff {p : ℤ × ℤ} :
    p ∈ vicsekFractal 1 ↔ inVicsek1 p = true := by
  rw [vicsekFractal_succ, vicsekOffsets_def, vicsekBoxLen_def, vicsekFractal_zero]
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    mem_rectLattice_iff, pow_zero, mul_one, Nat.cast_ofNat, inVicsek1, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨b, hb, ⟨_, _⟩, _, h⟩ ↦ by
      subst h; rcases hb with rfl | rfl | rfl | rfl | rfl <;> dsimp only at * <;> omega, ?_⟩
  have mk (bx by_ : ℤ) (hb : (bx, by_) = (1, 0) ∨ (bx, by_) = (0, 1) ∨ (bx, by_) = (1, 1) ∨
      (bx, by_) = (2, 1) ∨ (bx, by_) = (1, 2))
      (hx : 4 * bx ≤ p.1 ∧ p.1 < 4 * bx + 4) (hy : 4 * by_ ≤ p.2 ∧ p.2 < 4 * by_ + 4) :
      ∃ b, (b = (1, 0) ∨ b = (0, 1) ∨ b = (1, 1) ∨ b = (2, 1) ∨ b = (1, 2)) ∧
        ∃ r : ℤ × ℤ, (0 ≤ r.1 ∧ r.1 < 4 ∧ 0 ≤ r.2 ∧ r.2 < 4) ∧
          (r.1 + b.1 * 4, r.2 + b.2 * 4) = p :=
    ⟨(bx, by_), hb, (p.1 - 4 * bx, p.2 - 4 * by_), by dsimp only; omega,
      by ext <;> dsimp only <;> omega⟩
  rintro (⟨⟨⟨_, _⟩, _⟩, _⟩ | ⟨⟨⟨_, _⟩, _⟩, _⟩)
  · by_cases hy1 : p.2 < 4
    · exact mk 1 0 (Or.inl rfl) (by omega) (by omega)
    · by_cases hy2 : p.2 < 8
      · exact mk 1 1 (Or.inr (Or.inr (Or.inl rfl))) (by omega) (by omega)
      · exact mk 1 2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (by omega) (by omega)
  · by_cases hx1 : p.1 < 4
    · exact mk 0 1 (Or.inr (Or.inl rfl)) (by omega) (by omega)
    · by_cases hx2 : p.1 < 8
      · exact mk 1 1 (Or.inr (Or.inr (Or.inl rfl))) (by omega) (by omega)
      · exact mk 2 1 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by omega) (by omega)

private def inMooreEdge1 (p : ℤ × ℤ) : Bool :=
  inVicsek1 p && (!(inVicsek1 (p.1 + 1, p.2)) || !(inVicsek1 (p.1 - 1, p.2)) ||
    !(inVicsek1 (p.1, p.2 + 1)) || !(inVicsek1 (p.1, p.2 - 1)) ||
    !(inVicsek1 (p.1 + 1, p.2 + 1)) || !(inVicsek1 (p.1 + 1, p.2 - 1)) ||
    !(inVicsek1 (p.1 - 1, p.2 + 1)) || !(inVicsek1 (p.1 - 1, p.2 - 1)))

private lemma bnot_eq_true_iff (b : Bool) : ((!b) = true) ↔ ¬(b = true) := by cases b <;> decide

private lemma mem_mooreEdgeSites_one_iff (p : ℤ × ℤ) :
    p ∈ mooreEdgeSites (vicsekFractal 1) ↔ inMooreEdge1 p = true := by
  rw [mem_mooreEdgeSites_iff]
  simp only [inMooreEdge1, mem_vicsekFractal_one_iff, Bool.and_eq_true, Bool.or_eq_true,
    bnot_eq_true_iff, or_assoc]

private def quadRefl (q : Fin 4) (p : ℤ × ℤ) : ℤ × ℤ :=
  match q with
  | 0 => (p.1, p.2) | 1 => (11 - p.1, p.2) | 2 => (p.1, 11 - p.2) | 3 => (11 - p.1, 11 - p.2)

private def findCoordIdx : List (ℤ × ℤ) → ℤ × ℤ → Nat
  | [], _ => 0 | x :: xs, p => if x == p then 0 else 1 + findCoordIdx xs p

private def vicsekToQuad (p : ℤ × ℤ) : Fin 4 × Fin 20 :=
  let q : Fin 4 := if p.1 < 6 then (if p.2 < 6 then 0 else 2) else (if p.2 < 6 then 1 else 3)
  (q, ⟨findCoordIdx quadCoords (quadRefl q p) % 20, Nat.mod_lt _ (by decide)⟩)

private lemma quadRefl_inVicsek1 :
    ∀ (q : Fin 4) (i : Fin 20), inVicsek1 (quadRefl q (quadCoord i)) = true := by decide
private lemma vicsekToQuad_quadRefl :
    ∀ p : Fin 4 × Fin 20, vicsekToQuad (quadRefl p.1 (quadCoord p.2)) = p := by decide
private lemma quadCoord_bounds : ∀ i : Fin 20,
    0 ≤ (quadCoord i).1 ∧ (quadCoord i).1 ≤ 5 ∧ 0 ≤ (quadCoord i).2 ∧ (quadCoord i).2 ≤ 5 := by
  decide

private lemma quadCoord_inj {i j : Fin 20} (h : quadCoord i = quadCoord j) : i = j := by
  have hv := congrArg (fun p ↦ (vicsekToQuad (quadRefl 0 p)).2) h
  exact (congrArg Prod.snd (vicsekToQuad_quadRefl (0, i))).symm.trans
    (hv.trans (congrArg Prod.snd (vicsekToQuad_quadRefl (0, j))))

private noncomputable def vicsekEquiv : (Fin 4 × Fin 20) ≃ vicsekFractal 1 :=
  Equiv.ofBijective (fun p ↦ ⟨quadRefl p.1 (quadCoord p.2),
      mem_vicsekFractal_one_iff.mpr (quadRefl_inVicsek1 p.1 p.2)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ by
        have hv := congrArg (fun x : vicsekFractal 1 ↦ vicsekToQuad x.1) h
        dsimp only at hv; rwa [vicsekToQuad_quadRefl, vicsekToQuad_quadRefl] at hv,
       by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe,
            card_vicsekFractal 1]; norm_num⟩)

private def xorX : Fin 4 → Fin 4 | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
private def xorY : Fin 4 → Fin 4 | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1
private def flipX : Fin 4 → Bool | 0 => false | 1 => true | 2 => false | 3 => true
private def flipY : Fin 4 → Bool | 0 => false | 1 => false | 2 => true | 3 => true

private lemma flip_eq_iff (q₁ q₂ : Fin 4) :
    (q₁ = q₂ ↔ flipX q₁ = flipX q₂ ∧ flipY q₁ = flipY q₂) ∧
    (q₂ = xorX q₁ ↔ flipX q₁ ≠ flipX q₂ ∧ flipY q₁ = flipY q₂) ∧
    (q₂ = xorY q₁ ↔ flipX q₁ = flipX q₂ ∧ flipY q₁ ≠ flipY q₂) := by
  fin_cases q₁ <;> fin_cases q₂ <;> decide

private lemma quadRefl_xy (q : Fin 4) (p : ℤ × ℤ) :
    (quadRefl q p).1 = (if flipX q then 11 - p.1 else p.1) ∧
    (quadRefl q p).2 = (if flipY q then 11 - p.2 else p.2) := by
  fin_cases q <;> simp [quadRefl, flipX, flipY]

private lemma refl1D_adj_iff (s₁ s₂ : Bool) (a b : ℤ)
    (ha : 0 ≤ a ∧ a ≤ 5) (hb : 0 ≤ b ∧ b ≤ 5) :
    ((if s₂ then 11 - b else b) = (if s₁ then 11 - a else a) + 1 ∨
      (if s₂ then 11 - b else b) = (if s₁ then 11 - a else a) - 1) ↔
      (s₁ = s₂ ∧ (a + 1 = b ∨ b + 1 = a)) ∨ (s₁ ≠ s₂ ∧ a = 5 ∧ b = 5) := by
  cases s₁ <;> cases s₂ <;> simp <;> omega

private lemma refl1D_eq_iff (s₁ s₂ : Bool) (a b : ℤ)
    (ha : 0 ≤ a ∧ a ≤ 5) (hb : 0 ≤ b ∧ b ≤ 5) :
    (if s₂ then 11 - b else b) = (if s₁ then 11 - a else a) ↔ s₁ = s₂ ∧ a = b := by
  cases s₁ <;> cases s₂ <;> simp <;> omega

private lemma isQuadXAdj_eq (i j : Fin 20) :
    isQuadXAdj i j = ((quadCoord i).2 == (quadCoord j).2 &&
      ((quadCoord i).1 + 1 == (quadCoord j).1 || (quadCoord j).1 + 1 == (quadCoord i).1)) := rfl
private lemma isQuadYAdj_eq (i j : Fin 20) :
    isQuadYAdj i j = ((quadCoord i).1 == (quadCoord j).1 &&
      ((quadCoord i).2 + 1 == (quadCoord j).2 || (quadCoord j).2 + 1 == (quadCoord i).2)) := rfl
private lemma isQuadXCenter_eq (i : Fin 20) : isQuadXCenter i = ((quadCoord i).1 == 5) := rfl
private lemma isQuadYCenter_eq (i : Fin 20) : isQuadYCenter i = ((quadCoord i).2 == 5) := rfl

private lemma vicsek_xAdj_iff (q₁ q₂ : Fin 4) (i j : Fin 20) :
    (quadRefl q₂ (quadCoord j) =
        ((quadRefl q₁ (quadCoord i)).1 + 1, (quadRefl q₁ (quadCoord i)).2) ∨
     quadRefl q₂ (quadCoord j) =
        ((quadRefl q₁ (quadCoord i)).1 - 1, (quadRefl q₁ (quadCoord i)).2)) ↔
      (q₁ = q₂ ∧ isQuadXAdj i j = true) ∨ (q₂ = xorX q₁ ∧ i = j ∧ isQuadXCenter i = true) := by
  have hb₁ := quadCoord_bounds i; have hb₂ := quadCoord_bounds j
  have hor : ∀ {P Q R : Prop}, (P ∧ R ∨ Q ∧ R) ↔ (P ∨ Q) ∧ R :=
    fun {_ _ _} ↦ ⟨fun h ↦ h.elim (fun ⟨p, r⟩ ↦ ⟨.inl p, r⟩) (fun ⟨q, r⟩ ↦ ⟨.inr q, r⟩),
      fun ⟨pq, r⟩ ↦ pq.elim (fun p ↦ .inl ⟨p, r⟩) (fun q ↦ .inr ⟨q, r⟩)⟩
  rw [Prod.ext_iff, Prod.ext_iff]; dsimp only
  rw [hor, (quadRefl_xy q₁ _).1, (quadRefl_xy q₂ _).1, (quadRefl_xy q₁ _).2,
    (quadRefl_xy q₂ _).2, refl1D_adj_iff _ _ _ _ ⟨hb₁.1, hb₁.2.1⟩ ⟨hb₂.1, hb₂.2.1⟩,
    refl1D_eq_iff _ _ _ _ hb₁.2.2 hb₂.2.2, isQuadXAdj_eq, isQuadXCenter_eq,
    (flip_eq_iff q₁ q₂).1, (flip_eq_iff q₁ q₂).2.1]
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨(⟨hfx, hx⟩ | ⟨hfx, hi5, hj5⟩), hfy, hy⟩
    · exact Or.inl ⟨⟨hfx, hfy⟩, hy, hx⟩
    · exact Or.inr ⟨⟨hfx, hfy⟩, quadCoord_inj (Prod.ext (hi5.trans hj5.symm) hy), hi5⟩
  · rintro (⟨⟨hfx, hfy⟩, hy, hx⟩ | ⟨⟨hfx, hfy⟩, hij, hi5⟩)
    · exact ⟨Or.inl ⟨hfx, hx⟩, hfy, hy⟩
    · subst hij; exact ⟨Or.inr ⟨hfx, hi5, hi5⟩, hfy, rfl⟩

private lemma vicsek_yAdj_iff (q₁ q₂ : Fin 4) (i j : Fin 20) :
    (quadRefl q₂ (quadCoord j) =
        ((quadRefl q₁ (quadCoord i)).1, (quadRefl q₁ (quadCoord i)).2 + 1) ∨
     quadRefl q₂ (quadCoord j) =
        ((quadRefl q₁ (quadCoord i)).1, (quadRefl q₁ (quadCoord i)).2 - 1)) ↔
      (q₁ = q₂ ∧ isQuadYAdj i j = true) ∨ (q₂ = xorY q₁ ∧ i = j ∧ isQuadYCenter i = true) := by
  have hb₁ := quadCoord_bounds i; have hb₂ := quadCoord_bounds j
  have hand : ∀ {P Q R : Prop}, (P ∧ Q ∨ P ∧ R) ↔ P ∧ (Q ∨ R) :=
    fun {_ _ _} ↦ ⟨fun h ↦ h.elim (fun ⟨p, q⟩ ↦ ⟨p, .inl q⟩) (fun ⟨p, r⟩ ↦ ⟨p, .inr r⟩),
      fun ⟨p, qr⟩ ↦ qr.elim (fun q ↦ .inl ⟨p, q⟩) (fun r ↦ .inr ⟨p, r⟩)⟩
  rw [Prod.ext_iff, Prod.ext_iff]; dsimp only
  rw [hand, (quadRefl_xy q₁ _).1, (quadRefl_xy q₂ _).1, (quadRefl_xy q₁ _).2,
    (quadRefl_xy q₂ _).2, refl1D_eq_iff _ _ _ _ ⟨hb₁.1, hb₁.2.1⟩ ⟨hb₂.1, hb₂.2.1⟩,
    refl1D_adj_iff _ _ _ _ hb₁.2.2 hb₂.2.2, isQuadYAdj_eq, isQuadYCenter_eq,
    (flip_eq_iff q₁ q₂).1, (flip_eq_iff q₁ q₂).2.2]
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hfx, hx⟩, (⟨hfy, hy⟩ | ⟨hfy, hi5, hj5⟩)⟩
    · exact Or.inl ⟨⟨hfx, hfy⟩, hx, hy⟩
    · exact Or.inr ⟨⟨hfx, hfy⟩, quadCoord_inj (Prod.ext hx (hi5.trans hj5.symm)), hi5⟩
  · rintro (⟨⟨hfx, hfy⟩, hx, hy⟩ | ⟨⟨hfx, hfy⟩, hij, hi5⟩)
    · exact ⟨⟨hfx, hx⟩, Or.inl ⟨hfy, hy⟩⟩
    · subst hij; exact ⟨⟨hfx, rfl⟩, Or.inr ⟨hfy, hi5, hi5⟩⟩

/-! ### Section 2: Lifted Quadrant Orthogonal Eigenbasis -/

private def bipartiteSignBool (i : Fin 20) : Bool := ((quadCoord i).1 + (quadCoord i).2) % 2 == 0
private def bipartiteSign (i : Fin 20) : ℝ := if bipartiteSignBool i then 1 else -1

private lemma bipartiteSign_mul_self (i : Fin 20) : bipartiteSign i * bipartiteSign i = 1 := by
  dsimp [bipartiteSign]; split_ifs <;> norm_num

private lemma bipartiteSign_adj_neg {i j : Fin 20} (h : isQuadXAdj i j = true ∨
    isQuadYAdj i j = true) : bipartiteSign j = -bipartiteSign i := by
  have hx : ∀ a b : Fin 20, isQuadXAdj a b = true ∨ isQuadYAdj a b = true →
      bipartiteSignBool a != bipartiteSignBool b := by decide
  have hb := hx i j h; have h1 := bipartiteSign_mul_self i
  have h2 : bipartiteSign i * bipartiteSign j = -1 := by
    dsimp [bipartiteSign]; cases hi : bipartiteSignBool i <;> cases hj : bipartiteSignBool j <;>
      simp [hi, hj] at hb ⊢
  linear_combination -bipartiteSign j * h1 + bipartiteSign i * h2

private def sectorQuadSign (b0 q : Fin 4) : ℝ :=
  match b0, q with
  | 0, _ => 1 | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => -1 | 1, 3 => 1
  | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => -1 | 2, 3 => -1
  | 3, 0 => 1 | 3, 1 => -1 | 3, 2 => 1 | 3, 3 => -1

private def xorXSign : Fin 4 → ℝ | 0 => 1 | 1 => -1 | 2 => 1 | 3 => -1
private def xorYSign : Fin 4 → ℝ | 0 => 1 | 1 => -1 | 2 => -1 | 3 => 1

private lemma sectorQuadSign_orth (b1 b2 : Fin 4) :
    ∑ q : Fin 4, (1 / 2 * sectorQuadSign b1 q) * (1 / 2 * sectorQuadSign b2 q) =
      if b1 = b2 then 1 else 0 := by
  by_cases h : b1 = b2
  · subst h; simp only [↓reduceIte]; rw [Fin.sum_univ_four]
    fin_cases b1 <;> dsimp [sectorQuadSign] <;> norm_num
  · simp only [h, ↓reduceIte]; rw [Fin.sum_univ_four]
    fin_cases b1 <;> fin_cases b2 <;>
      first | exact absurd rfl h | (dsimp [sectorQuadSign]; norm_num)

private lemma sectorQuadSign_xorX (b0 q : Fin 4) :
    sectorQuadSign b0 (xorX q) = xorXSign b0 * sectorQuadSign b0 q := by
  fin_cases b0 <;> fin_cases q <;> dsimp [sectorQuadSign, xorX, xorXSign] <;> norm_num

private lemma sectorQuadSign_xorY (b0 q : Fin 4) :
    sectorQuadSign b0 (xorY q) = xorYSign b0 * sectorQuadSign b0 q := by
  fin_cases b0 <;> fin_cases q <;> dsimp [sectorQuadSign, xorY, xorYSign] <;> norm_num

private lemma eigenvectorBasis_dot {M : Matrix (Fin 20) (Fin 20) ℝ} (hM : M.IsHermitian)
    (k l : Fin 20) :
    ∑ i : Fin 20, hM.eigenvectorBasis k i * hM.eigenvectorBasis l i = if k = l then 1 else 0 := by
  have h : ∑ i : Fin 20, hM.eigenvectorBasis k i * hM.eigenvectorBasis l i =
      inner ℝ (hM.eigenvectorBasis k) (hM.eigenvectorBasis l) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  rw [h]; by_cases hkl : k = l
  · subst hkl; simp only [↓reduceIte]
    rw [real_inner_self_eq_norm_sq, hM.eigenvectorBasis.orthonormal.1 k, one_pow]
  · simp only [hkl, ↓reduceIte]; exact hM.eigenvectorBasis.orthonormal.2 hkl

private lemma dot_bipartite (u v : Fin 20 → ℝ) :
    ∑ i : Fin 20, (bipartiteSign i * u i) * (bipartiteSign i * v i) = ∑ i : Fin 20, u i * v i :=
  Finset.sum_congr rfl fun i _ ↦ by
    rw [show (bipartiteSign i * u i) * (bipartiteSign i * v i) =
      (bipartiteSign i * bipartiteSign i) * (u i * v i) by ring, bipartiteSign_mul_self, one_mul]

private noncomputable def sectorVec (a b' : ℝ) (epp epm : Fin 20 ≃ Fin 20)
    (b0 : Fin 4) (idx i : Fin 20) : ℝ :=
  match b0 with
  | 0 => (quadAdjMat_isHermitian a b' 1 1).eigenvectorBasis (epp idx) i
  | 1 => bipartiteSign i * (quadAdjMat_isHermitian a b' 1 1).eigenvectorBasis (epp idx) i
  | 2 => (quadAdjMat_isHermitian a b' 1 (-1)).eigenvectorBasis (epm idx) i
  | 3 => bipartiteSign i * (quadAdjMat_isHermitian a b' 1 (-1)).eigenvectorBasis (epm idx) i

private noncomputable def sectorEig (a b' : ℝ) (epp epm : Fin 20 ≃ Fin 20)
    (b0 : Fin 4) (idx : Fin 20) : ℝ :=
  match b0 with
  | 0 => (quadAdjMat_isHermitian a b' 1 1).eigenvalues (epp idx)
  | 1 => -(quadAdjMat_isHermitian a b' 1 1).eigenvalues (epp idx)
  | 2 => (quadAdjMat_isHermitian a b' 1 (-1)).eigenvalues (epm idx)
  | 3 => -(quadAdjMat_isHermitian a b' 1 (-1)).eigenvalues (epm idx)

private noncomputable def vicsekQ (a b' : ℝ) (epp epm : Fin 20 ≃ Fin 20) :
    Matrix (vicsekFractal 1) (vicsekFractal 1) ℝ :=
  Matrix.of fun r r' ↦ (1 / 2) * sectorQuadSign (vicsekEquiv.symm r').1 (vicsekEquiv.symm r).1 *
    sectorVec a b' epp epm (vicsekEquiv.symm r').1 (vicsekEquiv.symm r').2 (vicsekEquiv.symm r).2

private noncomputable def vicsekE (a b' : ℝ) (epp epm : Fin 20 ≃ Fin 20) (r' : vicsekFractal 1) :
    ℝ := sectorEig a b' epp epm (vicsekEquiv.symm r').1 (vicsekEquiv.symm r').2

private lemma vicsekQ_orth (a b' : ℝ) (epp epm : Fin 20 ≃ Fin 20) :
    (vicsekQ a b' epp epm)ᵀ * vicsekQ a b' epp epm = 1 := by
  ext r₁ r₂; rw [Matrix.mul_apply, ← vicsekEquiv.sum_comp, Fintype.sum_prod_type]
  rcases h1 : vicsekEquiv.symm r₁ with ⟨b1, idx1⟩
  rcases h2 : vicsekEquiv.symm r₂ with ⟨b2, idx2⟩
  simp only [Matrix.transpose_apply, vicsekQ, Matrix.of_apply, vicsekEquiv.symm_apply_apply,
    h1, h2]
  have hfac : (∑ q : Fin 4, ∑ i : Fin 20,
      ((1 / 2) * sectorQuadSign b1 q * sectorVec a b' epp epm b1 idx1 i) *
      ((1 / 2) * sectorQuadSign b2 q * sectorVec a b' epp epm b2 idx2 i)) =
      (∑ q : Fin 4, (1 / 2 * sectorQuadSign b1 q) * (1 / 2 * sectorQuadSign b2 q)) *
      (∑ i : Fin 20, sectorVec a b' epp epm b1 idx1 i * sectorVec a b' epp epm b2 idx2 i) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring
  rw [hfac, sectorQuadSign_orth, Matrix.one_apply]
  by_cases hbb : b1 = b2
  · subst hbb; simp only [↓reduceIte, one_mul]
    have hidx : ∑ i : Fin 20, sectorVec a b' epp epm b1 idx1 i * sectorVec a b' epp epm b1 idx2 i =
        if idx1 = idx2 then 1 else 0 := by
      fin_cases b1 <;> dsimp [sectorVec] <;> try rw [dot_bipartite]
      all_goals first
        | simpa [epp.apply_eq_iff_eq] using
            eigenvectorBasis_dot (quadAdjMat_isHermitian a b' 1 1) (epp idx1) (epp idx2)
        | simpa [epm.apply_eq_iff_eq] using
            eigenvectorBasis_dot (quadAdjMat_isHermitian a b' 1 (-1)) (epm idx1) (epm idx2)
    rw [hidx]; have hr : (r₁ = r₂) ↔ (idx1 = idx2) := by
      rw [← vicsekEquiv.symm.apply_eq_iff_eq, h1, h2, Prod.mk.injEq, eq_self, true_and]
    by_cases hij : idx1 = idx2 <;> simp [hij, hr]
  · simp only [hbb, ↓reduceIte, zero_mul]
    have hr' : r₁ ≠ r₂ := fun hh ↦ hbb (by
      have := congrArg (fun x ↦ (vicsekEquiv.symm x).1) hh; rw [h1, h2] at this; exact this)
    simp [hr']

private lemma quadAdjMat_mulVec_apply (a b' sy : ℝ) (u : Fin 20 → ℝ) (i : Fin 20) :
    (quadAdjMat a b' 1 sy *ᵥ u) i =
      (∑ j : Fin 20, (if isQuadXAdj i j then a else 0) * u j) +
      (if isQuadXCenter i then a else 0) * u i +
      (∑ j : Fin 20, (if isQuadYAdj i j then b' else 0) * u j) +
      (if isQuadYCenter i then b' * sy else 0) * u i := by
  rw [Matrix.mulVec, dotProduct]; simp only [quadAdjMat_apply, add_mul, Finset.sum_add_distrib]
  have hc (p : Bool) (c : ℝ) :
      (∑ j : Fin 20, (if i = j ∧ p then c else 0) * u j) = (if p then c else 0) * u i := by
    rw [Finset.sum_eq_single i]; · by_cases h : p = true <;> simp [h]
    · intro _ _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hc _ (a * 1), mul_one, hc]

private lemma sum_fin4_fin20_diag (q₀ : Fin 4) (p : Fin 20 → Bool) (c : ℝ)
    (f : Fin 4 → Fin 20 → ℝ) :
    (∑ q₂ : Fin 4, ∑ j : Fin 20, (if q₀ = q₂ ∧ p j = true then c else 0) * f q₂ j) =
      ∑ j : Fin 20, (if p j then c else 0) * f q₀ j := by
  rw [Finset.sum_eq_single q₀]; · simp only [eq_self, true_and]
  · intro _ _ h; exact Finset.sum_eq_zero fun _ _ ↦ by simp [h.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_fin4_fin20_pt (q₀ : Fin 4) (i : Fin 20) (p : Bool) (c : ℝ)
    (f : Fin 4 → Fin 20 → ℝ) :
    (∑ q₂ : Fin 4, ∑ j : Fin 20, (if q₂ = q₀ ∧ i = j ∧ p = true then c else 0) * f q₂ j) =
      (if p then c else 0) * f q₀ i := by
  rw [Finset.sum_eq_single q₀]
  · rw [Finset.sum_eq_single i]; · simp only [eq_self, true_and]
    · intro _ _ h; simp [h.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro _ _ h; exact Finset.sum_eq_zero fun _ _ ↦ by simp [h]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_ite_mul_const (p : Fin 20 → Bool) (a c : ℝ) (u : Fin 20 → ℝ) :
    (∑ j : Fin 20, (if p j then a else 0) * (c * u j)) =
      c * ∑ j : Fin 20, (if p j then a else 0) * u j := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_ite_mul_bip (p : Fin 20 → Bool) (i : Fin 20) (a c : ℝ) (u : Fin 20 → ℝ)
    (hp : ∀ j : Fin 20, p j = true → bipartiteSign j = -bipartiteSign i) :
    (∑ j : Fin 20, (if p j then a else 0) * (c * (bipartiteSign j * u j))) =
      -(c * bipartiteSign i) * ∑ j : Fin 20, (if p j then a else 0) * u j := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : p j = true; · rw [hp j hj]; ring
  · simp [hj]

private lemma siteAdjMat_vicsekEquiv (a b' : ℝ) (q q₂ : Fin 4) (i j : Fin 20) :
    siteAdjMat (vicsekFractal 1) a b' (vicsekEquiv (q, i)) (vicsekEquiv (q₂, j)) =
      (if q = q₂ ∧ isQuadXAdj i j = true then a else 0) +
      (if q₂ = xorX q ∧ i = j ∧ isQuadXCenter i = true then a else 0) +
      (if q = q₂ ∧ isQuadYAdj i j = true then b' else 0) +
      (if q₂ = xorY q ∧ i = j ∧ isQuadYCenter i = true then b' else 0) := by
  have iteOr {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬(P ∧ Q)) (c : ℝ) :
      (if P ∨ Q then c else 0) = (if P then c else 0) + (if Q then c else 0) := by
    by_cases hP : P <;> by_cases hQ : Q
    · exact absurd ⟨hP, hQ⟩ h
    · simp [hP, hQ]
    · simp [hP, hQ]
    · simp [hP, hQ]
  rw [siteAdjMat_apply]
  change (if quadRefl q₂ (quadCoord j) =
          ((quadRefl q (quadCoord i)).1 + 1, (quadRefl q (quadCoord i)).2) ∨
        quadRefl q₂ (quadCoord j) =
          ((quadRefl q (quadCoord i)).1 - 1, (quadRefl q (quadCoord i)).2) then a else 0) +
      (if quadRefl q₂ (quadCoord j) =
          ((quadRefl q (quadCoord i)).1, (quadRefl q (quadCoord i)).2 + 1) ∨
        quadRefl q₂ (quadCoord j) =
          ((quadRefl q (quadCoord i)).1, (quadRefl q (quadCoord i)).2 - 1) then b' else 0) = _
  simp only [vicsek_xAdj_iff, vicsek_yAdj_iff]
  rw [iteOr (P := q = q₂ ∧ isQuadXAdj i j = true)
      (Q := q₂ = xorX q ∧ i = j ∧ isQuadXCenter i = true)
      (fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ ↦ (by fin_cases q <;> decide : q ≠ xorX q) (h1.trans h2)),
    iteOr (P := q = q₂ ∧ isQuadYAdj i j = true)
      (Q := q₂ = xorY q ∧ i = j ∧ isQuadYCenter i = true)
      (fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ ↦ (by fin_cases q <;> decide : q ≠ xorY q) (h1.trans h2))]
  ring

private lemma vicsekQ_mulVec (a b' : ℝ) (epp epm : Fin 20 ≃ Fin 20) (r' : vicsekFractal 1) :
    siteAdjMat (vicsekFractal 1) a b' *ᵥ (fun r ↦ vicsekQ a b' epp epm r r') =
      vicsekE a b' epp epm r' • (fun r ↦ vicsekQ a b' epp epm r r') := by
  ext r; rcases hr : vicsekEquiv.symm r with ⟨q, i⟩
  rcases hr' : vicsekEquiv.symm r' with ⟨b0, idx⟩
  have hreq : r = vicsekEquiv (q, i) := by rw [← hr, Equiv.apply_symm_apply]
  rw [Matrix.mulVec, dotProduct, ← vicsekEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Pi.smul_apply, smul_eq_mul, vicsekQ, Matrix.of_apply, vicsekE, hr, hr',
    vicsekEquiv.symm_apply_apply]
  let f : Fin 4 → Fin 20 → ℝ := fun q₂ j ↦
    (1 / 2) * sectorQuadSign b0 q₂ * sectorVec a b' epp epm b0 idx j
  change ∑ q₂ : Fin 4, ∑ j : Fin 20,
      siteAdjMat (vicsekFractal 1) a b' r (vicsekEquiv (q₂, j)) * f q₂ j = _
  simp_rw [hreq, siteAdjMat_vicsekEquiv, add_mul, Finset.sum_add_distrib]
  rw [sum_fin4_fin20_diag, sum_fin4_fin20_pt, sum_fin4_fin20_diag, sum_fin4_fin20_pt]
  have hH₀ := quadAdjMat_isHermitian a b' 1 1; have hH₁ := quadAdjMat_isHermitian a b' 1 (-1)
  have hmy : (if isQuadYCenter i then b' * (-1 : ℝ) else 0) =
      -(if isQuadYCenter i then b' else 0) := by by_cases h : isQuadYCenter i = true <;> simp [h]
  fin_cases b0 <;> dsimp only [f, sectorVec, sectorEig] <;>
    rw [sectorQuadSign_xorX, sectorQuadSign_xorY] <;> dsimp only [xorXSign, xorYSign]
  · have heig := congrFun (hH₀.mulVec_eigenvectorBasis (epp idx)) i
    rw [quadAdjMat_mulVec_apply] at heig; simp only [Pi.smul_apply, smul_eq_mul, mul_one] at heig
    rw [sum_ite_mul_const,
      sum_ite_mul_const]; linear_combination (1 / 2 * sectorQuadSign ⟨0, by decide⟩ q) * heig
  · have heig := congrFun (hH₀.mulVec_eigenvectorBasis (epp idx)) i
    rw [quadAdjMat_mulVec_apply] at heig; simp only [Pi.smul_apply, smul_eq_mul, mul_one] at heig
    rw [sum_ite_mul_bip _ _ _ _ _ (fun _ h ↦ bipartiteSign_adj_neg (Or.inl h)),
      sum_ite_mul_bip _ _ _ _ _ (fun _ h ↦ bipartiteSign_adj_neg (Or.inr h))]
    linear_combination -(1 / 2 * sectorQuadSign ⟨1, by decide⟩ q * bipartiteSign i) * heig
  · have heig := congrFun (hH₁.mulVec_eigenvectorBasis (epm idx)) i
    rw [quadAdjMat_mulVec_apply, hmy] at heig; simp only [Pi.smul_apply, smul_eq_mul] at heig
    rw [sum_ite_mul_const,
      sum_ite_mul_const]; linear_combination (1 / 2 * sectorQuadSign ⟨2, by decide⟩ q) * heig
  · have heig := congrFun (hH₁.mulVec_eigenvectorBasis (epm idx)) i
    rw [quadAdjMat_mulVec_apply, hmy] at heig; simp only [Pi.smul_apply, smul_eq_mul] at heig
    rw [sum_ite_mul_bip _ _ _ _ _ (fun _ h ↦ bipartiteSign_adj_neg (Or.inl h)),
      sum_ite_mul_bip _ _ _ _ _ (fun _ h ↦ bipartiteSign_adj_neg (Or.inr h))]
    linear_combination -(1 / 2 * sectorQuadSign ⟨3, by decide⟩ q * bipartiteSign i) * heig

private lemma vicsekQ_diag (a b' : ℝ) (epp epm : Fin 20 ≃ Fin 20) :
    (vicsekQ a b' epp epm)ᵀ * siteAdjMat (vicsekFractal 1) a b' * vicsekQ a b' epp epm =
      Matrix.diagonal (vicsekE a b' epp epm) := by
  have hAQ : siteAdjMat (vicsekFractal 1) a b' * vicsekQ a b' epp epm =
      vicsekQ a b' epp epm * Matrix.diagonal (vicsekE a b' epp epm) := by
    ext r r'; rw [Matrix.mul_diagonal, mul_comm]
    change (siteAdjMat (vicsekFractal 1) a b' *ᵥ fun r ↦ vicsekQ a b' epp epm r r') r = _
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun (vicsekQ_mulVec a b' epp epm r') r
  rw [Matrix.mul_assoc, hAQ, ← Matrix.mul_assoc, vicsekQ_orth, Matrix.one_mul]

/-! ### Section 3: Spectral Minimality, Davis-Kahan Gap, and Moore Edge Dominance -/

private def vStarInt : List ℤ := (certs58pp.getD 19 (1, 0, 1, [])).2.2.2
private lemma cStar_vals : (certs58pp.getD 19 (1, 0, 1, [])).1 = 50000 ∧
    (certs58pp.getD 19 (1, 0, 1, [])).2.1 = 1211205 ∧
    (certs58pp.getD 19 (1, 0, 1, [])).2.2.1 = 8 := by decide
private lemma vStarInt_len : vStarInt.length = 20 := by decide
private lemma vStarInt_sumSq : listSumSq vStarInt = 2499963226 := by decide
private lemma vStarInt_last : vStarInt.getD 19 0 = 22517 := by decide
private def certAt58 (b0 : Fin 4) (i : Fin 20) : ℤ × ℤ × ℤ × List ℤ :=
  (if b0.val < 2 then certs58pp else certs58pm).getD i.val (1, 0, 1, [])
private def certSign (b0 : Fin 4) : ℤ := if b0 = 1 ∨ b0 = 3 then -1 else 1
private def checkStarMin58 : Bool :=
  (List.finRange 4).all fun b0 ↦ (List.finRange 20).all fun i ↦ (b0 == 1 && i.val == 19) ||
    (let c := certAt58 b0 i; 0 < c.1 && (-1211205 * 10000 + 20 * 50000) * c.1 ≤
      (certSign b0 * c.2.1 * 10000 - (c.2.2.1 + 12) * c.1) * 50000)
private lemma checkStarMin58_ok : checkStarMin58 = true := by decide
private def checkStarGap58 : Bool :=
  (List.finRange 20).all fun i ↦ (i.val == 19) || (let c := certs58pp.getD i.val (1, 0, 1, [])
    0 < c.1 && (25000 + (c.2.2.1 + 12)) * c.1 * 50000 ≤
      (Int.natAbs (c.2.1 * 50000 - 1211205 * c.1) : ℤ) * 10000)
private lemma checkStarGap58_ok : checkStarGap58 = true := by decide
private lemma quadRefl_x_bounds : ∀ (q : Fin 4) (i : Fin 20),
    0 ≤ (quadRefl q (quadCoord i)).1 ∧ (quadRefl q (quadCoord i)).1 ≤ 11 := by decide
private def siteWeightInt (q : Fin 4) (i : Fin 20) : ℤ :=
  let p := quadRefl q (quadCoord i)
  (if inMooreEdge1 p then (9 : ℤ) else -11) * (1169 : ℤ) ^ p.1.toNat * (144 : ℤ) ^ (11 - p.1.toNat)
private def quadWeightInt (i : Fin 20) : ℤ :=
  siteWeightInt 0 i + siteWeightInt 1 i + siteWeightInt 2 i + siteWeightInt 3 i
private def exactNumInt : ℤ :=
  ((List.finRange 20).map fun i ↦ quadWeightInt i * (vStarInt.getD i.val 0) ^ 2).sum
private def errInt : ℤ :=
  ((List.finRange 20).map fun i ↦ (Int.natAbs (quadWeightInt i) : ℤ) *
    (1600 * (Int.natAbs (vStarInt.getD i.val 0) : ℤ) + 49999)).sum
private lemma vicsek_weight_gap_ok :
    errInt * listSumSq vStarInt < exactNumInt * (49999 * 640000) := by decide
private lemma sum_fin20_int_cast (f : Fin 20 → ℤ) :
    ∑ i : Fin 20, (f i : ℝ) = (((List.finRange 20).map f).sum : ℝ) := by
  rw [Fin.sum_univ_def, Int.cast_list_sum, List.map_map]; rfl

private lemma vicsekE_star_min (epp0 epm0 : Fin 20 ≃ Fin 20)
    (hepp0 : ∀ i : Fin 20, |(quadAdjMat_isHermitian 5 b0Eff 1 1).eigenvalues (epp0 i) -
        ((certs58pp.getD i.val (1, 0, 1, [])).2.1 : ℝ) /
          (certs58pp.getD i.val (1, 0, 1, [])).1| <
      ((certs58pp.getD i.val (1, 0, 1, [])).2.2.1 + 12 : ℝ) / 10000)
    (hepm0 : ∀ i : Fin 20, |(quadAdjMat_isHermitian 5 b0Eff 1 (-1)).eigenvalues (epm0 i) -
        ((certs58pm.getD i.val (1, 0, 1, [])).2.1 : ℝ) /
          (certs58pm.getD i.val (1, 0, 1, [])).1| <
      ((certs58pm.getD i.val (1, 0, 1, [])).2.2.1 + 12 : ℝ) / 10000) :
    let q_star : vicsekFractal 1 := vicsekEquiv (1, ⟨19, by decide⟩)
    ∀ r : vicsekFractal 1, r ≠ q_star →
      vicsekE 5 b0Eff epp0 epm0 q_star < vicsekE 5 b0Eff epp0 epm0 r := by
  intro q_star r hr
  have hstar_ball : vicsekE 5 b0Eff epp0 epm0 q_star < -(1211205 : ℝ) / 50000 + 20 / 10000 := by
    have h := hepp0 ⟨19, by decide⟩; dsimp only at h
    rw [cStar_vals.1, cStar_vals.2.1, cStar_vals.2.2] at h; push_cast at h
    rw [show vicsekE 5 b0Eff epp0 epm0 q_star =
        -(quadAdjMat_isHermitian 5 b0Eff 1 1).eigenvalues (epp0 19) from by
      dsimp [vicsekE, q_star]; rw [vicsekEquiv.symm_apply_apply]; rfl]
    linarith [(abs_lt.mp h).1]
  rcases hsr : vicsekEquiv.symm r with ⟨b0, i⟩
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp checkStarMin58_ok b0 (List.mem_finRange b0))
    i (List.mem_finRange i)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
  rcases h2 with ⟨hb, hi⟩ | ⟨hc1, hcmp⟩
  · exact absurd (by rw [← vicsekEquiv.apply_symm_apply r, hsr, hb,
      (Fin.ext hi : i = ⟨19, by decide⟩)]) hr
  · have hc1r : (0 : ℝ) < (certAt58 b0 i).1 := Int.cast_pos.mpr hc1
    have hcmpr : (-1211205 * 10000 + 20 * 50000 : ℝ) * (certAt58 b0 i).1 ≤
        ((certSign b0 : ℝ) * (certAt58 b0 i).2.1 * 10000 -
          ((certAt58 b0 i).2.2.1 + 12) * (certAt58 b0 i).1) * 50000 := by exact_mod_cast hcmp
    have hball : |vicsekE 5 b0Eff epp0 epm0 r -
        ((certSign b0 : ℝ) * (certAt58 b0 i).2.1) / (certAt58 b0 i).1| <
        ((certAt58 b0 i).2.2.1 + 12 : ℝ) / 10000 := by
      dsimp only [vicsekE]; rw [hsr]
      fin_cases b0
      · simpa [sectorEig, certAt58, certSign] using hepp0 i
      · have h := hepp0 i; rw [← abs_neg, neg_sub, sub_eq_neg_add] at h
        simpa [sectorEig, certAt58, certSign, sub_neg_eq_add, neg_div] using h
      · simpa [sectorEig, certAt58, certSign] using hepm0 i
      · have h := hepm0 i; rw [← abs_neg, neg_sub, sub_eq_neg_add] at h
        simpa [sectorEig, certAt58, certSign, sub_neg_eq_add, neg_div] using h
    have hsep : -(1211205 : ℝ) / 50000 + 20 / 10000 ≤
        ((certSign b0 : ℝ) * (certAt58 b0 i).2.1) / (certAt58 b0 i).1 -
          ((certAt58 b0 i).2.2.1 + 12 : ℝ) / 10000 := by
      rw [div_sub_div _ _ (ne_of_gt hc1r) (by norm_num), le_div_iff₀ (mul_pos hc1r (by norm_num))]
      ring_nf at hcmpr ⊢; linarith
    linarith [(abs_lt.mp hball).1]

private lemma weight_sq_err_le (q w u a : ℝ) (hclose : |u - w| ≤ 1 / 800)
    (hwa : |w| ≤ a / 49999) :
    -(q * (u ^ 2 - w ^ 2)) ≤ |q| * (1600 * a + 49999) / (49999 * 640000) := by
  have hplus : |u + w| ≤ 2 * (a / 49999) + 1 / 800 := by
    have := abs_le.mp hclose; have := abs_le.mp hwa; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff : |u ^ 2 - w ^ 2| ≤ (1600 * a + 49999) / (49999 * 640000) := by
    rw [show u ^ 2 - w ^ 2 = (u - w) * (u + w) by ring, abs_mul]
    exact (mul_le_mul hclose hplus (abs_nonneg _) (by norm_num)).trans (le_of_eq (by ring))
  have hneg : -(q * (u ^ 2 - w ^ 2)) ≤ |q| * |u ^ 2 - w ^ 2| := by
    rw [← abs_mul, ← abs_neg]; exact le_abs_self _
  exact hneg.trans ((mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)).trans (le_of_eq (by ring)))

private lemma vicsek_site_weight_term (epp0 epm0 : Fin 20 ≃ Fin 20) (s : ℝ) (hs2 : s ^ 2 = 1)
    (q : Fin 4) (i : Fin 20) :
    let u := s * (quadAdjMat_isHermitian 5 b0Eff 1 1).eigenvectorBasis (epp0 ⟨19, by decide⟩) i
    36 * (144 : ℝ) ^ 11 * ((if (vicsekEquiv (q, i)).1 ∈ mooreEdgeSites (vicsekFractal 1)
        then (1 : ℝ) else -(44 / 36)) *
      ‖r0Skin ^ (vicsekEquiv (q, i)).1.1 *
        vicsekQ 5 b0Eff epp0 epm0 (vicsekEquiv (q, i)) (vicsekEquiv (1, ⟨19, by decide⟩))‖ ^ 2) =
      (siteWeightInt q i : ℝ) * u ^ 2 := by
  intro u; let p := quadRefl q (quadCoord i); let x := p.1.toNat
  have hr0_pow : ‖r0Skin ^ p.1‖ ^ 2 = ((1169 : ℝ) / 144) ^ x := by
    rw [Real.norm_eq_abs, sq_abs, ← Int.toNat_of_nonneg (quadRefl_x_bounds q i).1, zpow_natCast,
      ← pow_mul, mul_comm x 2, pow_mul, r0Skin_sq]
  have h144 : (144 : ℝ) ^ 11 * ((1169 : ℝ) / 144) ^ x = (1169 : ℝ) ^ x * (144 : ℝ) ^ (11 - x) := by
    have hpow : (144 : ℝ) ^ 11 = (144 : ℝ) ^ x * (144 : ℝ) ^ (11 - x) := by
      rw [← pow_add, Nat.add_sub_cancel' (by
        have := (quadRefl_x_bounds q i).2; dsimp only [x, p]; omega)]
    have hx0 : (144 : ℝ) ^ x ≠ 0 := by positivity
    rw [hpow, div_pow]; field_simp
  have hq_sq : (vicsekQ 5 b0Eff epp0 epm0 (vicsekEquiv (q, i))
      (vicsekEquiv (1, ⟨19, by decide⟩))) ^ 2 = (1 / 4) * u ^ 2 := by
    dsimp only [vicsekQ, Matrix.of_apply]
    rw [vicsekEquiv.symm_apply_apply, vicsekEquiv.symm_apply_apply]; dsimp only [sectorVec]
    have hsq_q : (sectorQuadSign 1 q) ^ 2 = 1 := by fin_cases q <;> norm_num [sectorQuadSign]
    have hsq_b : (bipartiteSign i) ^ 2 = 1 := by rw [sq]; exact bipartiteSign_mul_self i
    rw [mul_pow, mul_pow, mul_pow, hsq_q, hsq_b]; dsimp [u]; rw [mul_pow, hs2]; ring
  have hsgn : 36 * (1 / 4 : ℝ) * (if inMooreEdge1 p = true then (1 : ℝ) else -(44 / 36)) =
      ((if inMooreEdge1 p then (9 : ℤ) else -11 : ℤ) : ℝ) := by
    by_cases hm : inMooreEdge1 p = true <;> simp [hm] <;> norm_num
  simp only [show (vicsekEquiv (q, i)).1 = p from rfl, mem_mooreEdgeSites_one_iff]
  rw [norm_mul, mul_pow, hr0_pow, Real.norm_eq_abs, sq_abs, hq_sq]
  calc 36 * (144 : ℝ) ^ 11 * ((if inMooreEdge1 p = true then (1 : ℝ) else -(44 / 36)) *
        (((1169 : ℝ) / 144) ^ x * (1 / 4 * u ^ 2)))
      = (36 * (1 / 4 : ℝ) * (if inMooreEdge1 p = true then (1 : ℝ) else -(44 / 36))) *
          ((144 : ℝ) ^ 11 * ((1169 : ℝ) / 144) ^ x) * u ^ 2 := by ring
    _ = (siteWeightInt q i : ℝ) * u ^ 2 := by
          rw [hsgn, h144]; dsimp [siteWeightInt, p, x]; push_cast; ring

private lemma vicsek_dk_edge_dom (epp0 epm0 : Fin 20 ≃ Fin 20)
    (hepp0 : ∀ i : Fin 20, |(quadAdjMat_isHermitian 5 b0Eff 1 1).eigenvalues (epp0 i) -
        ((certs58pp.getD i.val (1, 0, 1, [])).2.1 : ℝ) /
          (certs58pp.getD i.val (1, 0, 1, [])).1| <
      ((certs58pp.getD i.val (1, 0, 1, [])).2.2.1 + 12 : ℝ) / 10000)
    (hres0 : let c := certs58pp.getD 19 (1, 0, 1, [])
      let v : Fin 20 → ℝ := fun q ↦ (c.2.2.2.getD q.val 0 : ℝ)
      ∑ p, ((quadAdjMat 5 b0Eff 1 1 *ᵥ v - ((c.2.1 : ℝ) / c.1) • v) p) ^ 2 <
        (((c.2.2.1 + 12 : ℝ) / 10000)) ^ 2 * ∑ p, (v p) ^ 2) :
    let q_star : vicsekFractal 1 := vicsekEquiv (1, ⟨19, by decide⟩)
    let r₀ : vicsekFractal 1 := vicsekEquiv (0, ⟨19, by decide⟩)
    vicsekQ 5 b0Eff epp0 epm0 r₀ q_star ≠ 0 ∧
    0 < edgeOccupationRatioOn (vicsekFractal 1) (mooreEdgeSites (vicsekFractal 1))
      (fun r ↦ r0Skin ^ r.1.1 * vicsekQ 5 b0Eff epp0 epm0 r q_star) := by
  intro q_star r₀; let H₀ := quadAdjMat 5 b0Eff 1 1
  have hH₀ : H₀.IsHermitian := quadAdjMat_isHermitian 5 b0Eff 1 1
  let vStar : Fin 20 → ℝ := fun q ↦ (vStarInt.getD q.val 0 : ℝ)
  have hv_sum : ∑ p : Fin 20, (vStar p) ^ 2 = (listSumSq vStarInt : ℝ) := by
    have hvsq := listSumSq_eq vStarInt; rw [vStarInt_len, ← Fin.sum_univ_eq_sum_range] at hvsq
    exact hvsq.symm
  have hres_star : ∑ p : Fin 20, ((H₀ *ᵥ vStar - ((1211205 : ℝ) / 50000) • vStar) p) ^ 2 ≤
      ((20 : ℝ) / 10000) ^ 2 * ∑ p : Fin 20, (vStar p) ^ 2 := by
    have h := hres0; dsimp only at h
    rw [cStar_vals.1, cStar_vals.2.1, cStar_vals.2.2] at h; push_cast at h
    rw [show (8 + 12 : ℝ) / 10000 = (20 : ℝ) / 10000 by norm_num] at h; exact le_of_lt h
  have hgap_H0 : ∀ j ≠ epp0 ⟨19, by decide⟩,
      (5 : ℝ) / 2 ≤ |hH₀.eigenvalues j - (1211205 : ℝ) / 50000| := fun j hj ↦ by
    let i := epp0.symm j
    have h1 := List.all_eq_true.mp checkStarGap58_ok i (List.mem_finRange i)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    rcases h1 with hi | ⟨hc1, hgap_int⟩
    · exact absurd (by rw [← (Fin.ext hi : i = ⟨19, by decide⟩), Equiv.apply_symm_apply]) hj
    · let ci := certs58pp.getD i.val (1, 0, 1, [])
      have hc1r : (0 : ℝ) < ci.1 := Int.cast_pos.mpr hc1
      have hgapr : (25000 + (ci.2.2.1 + 12) : ℝ) * ci.1 * 50000 ≤
          |(ci.2.1 : ℝ) * 50000 - 1211205 * ci.1| * 10000 := by
        have hg : (25000 + (ci.2.2.1 + 12) : ℝ) * ci.1 * 50000 ≤
            ((Int.natAbs (ci.2.1 * 50000 - 1211205 * ci.1) : ℤ) : ℝ) * 10000 := by
          exact_mod_cast hgap_int
        rwa [show ((Int.natAbs (ci.2.1 * 50000 - 1211205 * ci.1) : ℤ) : ℝ) =
            |(ci.2.1 : ℝ) * 50000 - 1211205 * ci.1| by
          rw [← Int.abs_eq_natAbs, Int.cast_abs]; push_cast; rfl] at hg
      have hdiv : (5 : ℝ) / 2 + (ci.2.2.1 + 12 : ℝ) / 10000 ≤
          |(ci.2.1 : ℝ) / ci.1 - 1211205 / 50000| := by
        rw [div_sub_div _ _ (ne_of_gt hc1r) (by norm_num), abs_div,
          abs_of_pos (mul_pos hc1r (by norm_num)), le_div_iff₀ (mul_pos hc1r (by norm_num)),
          mul_comm (ci.1 : ℝ) 1211205]; ring_nf at hgapr ⊢; linarith
      have htri : |(ci.2.1 : ℝ) / ci.1 - 1211205 / 50000| ≤
          |hH₀.eigenvalues j - (ci.2.1 : ℝ) / ci.1| + |hH₀.eigenvalues j - 1211205 / 50000| := by
        rw [show (ci.2.1 : ℝ) / ci.1 - 1211205 / 50000 =
            (hH₀.eigenvalues j - 1211205 / 50000) - (hH₀.eigenvalues j - (ci.2.1 : ℝ) / ci.1) by
          ring]; exact (abs_sub _ _).trans_eq (add_comm _ _)
      linarith [show |hH₀.eigenvalues j - (ci.2.1 : ℝ) / ci.1| < (ci.2.2.1 + 12 : ℝ) / 10000
        from by
          have h := hepp0 i
          rw [Equiv.apply_symm_apply] at h
          exact h]
  obtain ⟨s, hs, hdk⟩ := davis_kahan_top_eigenvector hH₀ vStar
    (by rw [hv_sum, vStarInt_sumSq]; norm_num) (epp0 ⟨19, by decide⟩)
    (by norm_num : (0 : ℝ) < 5 / 2) hres_star hgap_H0
  let u : Fin 20 → ℝ := fun i ↦ s * hH₀.eigenvectorBasis (epp0 ⟨19, by decide⟩) i
  let w : Fin 20 → ℝ := fun i ↦ vStar i / Real.sqrt (listSumSq vStarInt : ℝ)
  have hclose : ∀ i : Fin 20, |u i - w i| ≤ 1 / 800 := fun i ↦
    abs_le.mpr (abs_le_of_sq_le_sq' (by
      have h1 := Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        (f := fun p ↦ (u p - w p) ^ 2)
      have h2 : ∑ p : Fin 20, (u p - w p) ^ 2 ≤ 2 * (((20 : ℝ) / 10000) / (5 / 2)) ^ 2 := by
        simpa only [u, w, hv_sum] using hdk
      linarith [show (2 : ℝ) * (((20 : ℝ) / 10000) / (5 / 2)) ^ 2 ≤ (1 / 800) ^ 2 by norm_num])
      (by norm_num))
  have hnorm_lo : (49999 : ℝ) ≤ Real.sqrt (listSumSq vStarInt : ℝ) :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 49999)).symm.trans_le
      (Real.sqrt_le_sqrt (by rw [vStarInt_sumSq]; norm_num))
  have hnorm_pos : 0 < Real.sqrt (listSumSq vStarInt : ℝ) := by rw [vStarInt_sumSq]; positivity
  have hu19 : u ⟨19, by decide⟩ ≠ 0 := by
    have hnorm_hi : Real.sqrt (listSumSq vStarInt : ℝ) ≤ 50000 :=
      (Real.sqrt_le_sqrt (by rw [vStarInt_sumSq]; norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
    have hw19 : 22517 / 50000 ≤ w ⟨19, by decide⟩ := by
      dsimp only [w, vStar]; rw [vStarInt_last]; push_cast
      exact div_le_div_of_nonneg_left (by norm_num) hnorm_pos hnorm_hi
    linarith [(abs_le.mp (hclose ⟨19, by decide⟩)).1]
  have hbulk_nz : vicsekQ 5 b0Eff epp0 epm0 r₀ q_star ≠ 0 := by
    dsimp only [vicsekQ, Matrix.of_apply, r₀, q_star]
    rw [vicsekEquiv.symm_apply_apply, vicsekEquiv.symm_apply_apply]
    dsimp only [sectorQuadSign, sectorVec]
    have hbi : bipartiteSign ⟨19, by decide⟩ ≠ 0 := fun hz ↦ by
      have := bipartiteSign_mul_self ⟨19, by decide⟩; rw [hz] at this; norm_num at this
    exact mul_ne_zero (by norm_num) (mul_ne_zero hbi fun hz ↦ hu19 (by
      dsimp only [u]; rw [show (hH₀.eigenvectorBasis (epp0 ⟨19, by decide⟩) ⟨19, by decide⟩) = 0
        from hz, mul_zero]))
  refine ⟨hbulk_nz, ?_⟩
  let ψ : vicsekFractal 1 → ℝ := fun r ↦ r0Skin ^ r.1.1 * vicsekQ 5 b0Eff epp0 epm0 r q_star
  rw [edgeOccupationRatioOn_def]
  refine div_pos ?_ (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨r₀, Finset.mem_univ _,
    sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (ne_of_gt (zpow_pos r0Skin_pos _)) hbulk_nz))⟩)
  rw [card_mooreEdgeSites_vicsekFractal (by omega),
    show (vicsekFractal 1 \ mooreEdgeSites (vicsekFractal 1)).card = 36 by
      rw [← mooreBulkSites_def]; exact card_mooreBulkSites_vicsekFractal (by omega)]
  have hnum_eq : (∑ r : vicsekFractal 1 with r.1 ∈ mooreEdgeSites (vicsekFractal 1), ‖ψ r‖ ^ 2) -
        (44 : ℝ) / 36 * ∑ r : vicsekFractal 1 with r.1 ∈
          vicsekFractal 1 \ mooreEdgeSites (vicsekFractal 1), ‖ψ r‖ ^ 2 =
      ∑ r : vicsekFractal 1,
        (if r.1 ∈ mooreEdgeSites (vicsekFractal 1) then (1 : ℝ) else -(44 / 36)) * ‖ψ r‖ ^ 2 := by
    rw [show (Finset.univ.filter fun r : vicsekFractal 1 ↦
          r.1 ∈ vicsekFractal 1 \ mooreEdgeSites (vicsekFractal 1)) =
        Finset.univ.filter fun r : vicsekFractal 1 ↦ r.1 ∉ mooreEdgeSites (vicsekFractal 1) from by
      ext r; simp [Finset.mem_sdiff], Finset.sum_filter, Finset.sum_filter, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hscaled : 36 * (144 : ℝ) ^ 11 * (∑ r : vicsekFractal 1,
        (if r.1 ∈ mooreEdgeSites (vicsekFractal 1) then (1 : ℝ) else -(44 / 36)) * ‖ψ r‖ ^ 2) =
      ∑ i : Fin 20, (quadWeightInt i : ℝ) * (u i) ^ 2 := by
    rw [Finset.mul_sum, ← vicsekEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (quadWeightInt i : ℝ) = ∑ q : Fin 4, (siteWeightInt q i : ℝ) by
      rw [Fin.sum_univ_four]; dsimp [quadWeightInt]; push_cast; rfl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ vicsek_site_weight_term epp0 epm0 s hs2 q i
  have hmain_pos : 0 < ∑ i : Fin 20, (quadWeightInt i : ℝ) * (u i) ^ 2 := by
    have hsplit : ∑ i : Fin 20, (quadWeightInt i : ℝ) * (u i) ^ 2 =
        (∑ i : Fin 20, (quadWeightInt i : ℝ) * (w i) ^ 2) +
          ∑ i : Fin 20, (quadWeightInt i : ℝ) * ((u i) ^ 2 - (w i) ^ 2) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hexact : ∑ i : Fin 20, (quadWeightInt i : ℝ) * (w i) ^ 2 =
        (exactNumInt : ℝ) / (listSumSq vStarInt : ℝ) := by
      have hden_eq : (Real.sqrt (listSumSq vStarInt : ℝ)) ^ 2 = (listSumSq vStarInt : ℝ) :=
        Real.sq_sqrt (by rw [vStarInt_sumSq]; norm_num)
      rw [show (∑ i : Fin 20, (quadWeightInt i : ℝ) * (w i) ^ 2) =
          ∑ i : Fin 20, ((quadWeightInt i * (vStarInt.getD i.val 0) ^ 2 : ℤ) : ℝ) /
            (listSumSq vStarInt : ℝ) from Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [w]; rw [div_pow, hden_eq]; push_cast; ring, ← Finset.sum_div,
        sum_fin20_int_cast]; rfl
    have herr : -∑ i : Fin 20, (quadWeightInt i : ℝ) * ((u i) ^ 2 - (w i) ^ 2) ≤
        (errInt : ℝ) / (49999 * 640000) := by
      rw [← Finset.sum_neg_distrib]
      calc ∑ i : Fin 20, -((quadWeightInt i : ℝ) * ((u i) ^ 2 - (w i) ^ 2))
          ≤ ∑ i : Fin 20, (((Int.natAbs (quadWeightInt i) : ℤ) *
                (1600 * (Int.natAbs (vStarInt.getD i.val 0) : ℤ) + 49999) : ℤ) : ℝ) /
                (49999 * 640000) := Finset.sum_le_sum fun i _ ↦ by
              have ha_v : |(vStar i)| = (Int.natAbs (vStarInt.getD i.val 0) : ℝ) := by
                dsimp only [vStar]; rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
              have ha_q : |(quadWeightInt i : ℝ)| = (Int.natAbs (quadWeightInt i) : ℝ) := by
                rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
              have hwi_le : |w i| ≤ (Int.natAbs (vStarInt.getD i.val 0) : ℝ) / 49999 := by
                dsimp only [w]; rw [abs_div, abs_of_pos hnorm_pos, ha_v]
                exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hnorm_lo
              exact (weight_sq_err_le (quadWeightInt i) (w i) (u i) _ (hclose i) hwi_le).trans
                (le_of_eq (by
                  rw [ha_q]
                  simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat]))
        _ = (errInt : ℝ) / (49999 * 640000) := by rw [← Finset.sum_div, sum_fin20_int_cast]; rfl
    have hgap_r : (errInt : ℝ) / (49999 * 640000) <
        (exactNumInt : ℝ) / (listSumSq vStarInt : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) (by rw [vStarInt_sumSq]; norm_num)]
      exact_mod_cast vicsek_weight_gap_ok
    linarith
  have h44 : ((40 * 5 ^ (1 - 1) + 4 : ℕ) : ℝ) / ((36 : ℕ) : ℝ) = (44 : ℝ) / 36 := by norm_num
  rw [h44]
  change 0 < (∑ r : vicsekFractal 1 with r.1 ∈ mooreEdgeSites (vicsekFractal 1), ‖ψ r‖ ^ 2) -
    (44 : ℝ) / 36 * ∑ r : vicsekFractal 1 with r.1 ∈
      vicsekFractal 1 \ mooreEdgeSites (vicsekFractal 1), ‖ψ r‖ ^ 2
  rw [hnum_eq]; nlinarith [show (0 : ℝ) < 36 * (144 : ℝ) ^ 11 by positivity]

/-! ### Section 4: Joint-Hypothesis Non-Vacuity Witness on `vicsekFractal 1` -/

/-- **Non-vacuous joint-hypothesis witness for `vicsekFractal_bulk_to_edge_localization` at
generation `g = 1` (Fig. 5 & Supp. Mat. Section S11)**: there exist concrete parameters with
anti-parallel NHSE ($\gamma_1 = -\gamma_2 \ne 0$), nonzero masses ($m_1, m_2, m_3, m_4 \ne 0$), and
nonzero inter-layer couplings ($\mu \ne 0, \nu \ne 0$), together with a pure-bulk initial state
$\psi_0$ vanishing on `mooreEdgeSites (vicsekFractal 1)` and an eigenmode decomposition satisfying
every hypothesis of `vicsekFractal_bulk_to_edge_localization`, yielding
$\rho(0) = -44 / 36 < 0$ and $\rho(t) \to \rho[\psi_*] > 0$. -/
theorem exists_nonvacuous_vicsekFractal_bulk_to_edge :
    ∃ (m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν : ℝ) (B : Finset (vicsekFractal 1 × Fin 4))
      (ψ₀ ψ_star : vicsekFractal 1 × Fin 8 → ℂ) (E_star c_star : ℂ)
      (ψ_sub : vicsekFractal 1 × Fin 4 → vicsekFractal 1 × Fin 8 → ℂ)
      (E_sub c_sub : vicsekFractal 1 × Fin 4 → ℂ),
      γ₁ = -γ₂ ∧ γ₁ ≠ 0 ∧ m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ m₃ ≠ 0 ∧ m₄ ≠ 0 ∧ μ ≠ 0 ∧ ν ≠ 0 ∧
      ψ₀ = c_star • ψ_star + ∑ j ∈ B, c_sub j • ψ_sub j ∧
      ψ_star ≠ 0 ∧ c_star ≠ 0 ∧
      stackedQshRealSpaceOBC (vicsekFractal 1) m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν *ᵥ ψ_star =
        E_star • ψ_star ∧
      (∀ j ∈ B, stackedQshRealSpaceOBC (vicsekFractal 1) m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν *ᵥ ψ_sub j =
        E_sub j • ψ_sub j) ∧
      (∀ j ∈ B, (E_sub j).im < E_star.im) ∧
      (∀ r : vicsekFractal 1, r.1 ∈ mooreEdgeSites (vicsekFractal 1) →
        ∀ a : Fin 8, ψ₀ (r, a) = 0) ∧
      0 < mooreEdgeOccupationRatio (vicsekFractal 1)
        (toSiteState (vicsekFractal 1) ψ_star) ∧
      mooreEdgeOccupationRatio (vicsekFractal 1)
        (toSiteState (vicsekFractal 1)
          (timeEvolution (stackedQshRealSpaceOBC (vicsekFractal 1) m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν)
            0 ψ₀)) = -((44 : ℝ) / 36) ∧
      mooreEdgeOccupationRatio (vicsekFractal 1)
        (toSiteState (vicsekFractal 1)
          (timeEvolution (stackedQshRealSpaceOBC (vicsekFractal 1) m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν)
            0 ψ₀)) < 0 ∧
      Filter.Tendsto
        (fun t : ℝ ↦ mooreEdgeOccupationRatio (vicsekFractal 1)
          (toSiteState (vicsekFractal 1)
            (timeEvolution (stackedQshRealSpaceOBC (vicsekFractal 1) m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν)
              t ψ₀)))
        Filter.atTop
        (nhds (mooreEdgeOccupationRatio (vicsekFractal 1)
          (toSiteState (vicsekFractal 1) ψ_star))) ∧
      ∀ᶠ t : ℝ in Filter.atTop,
        0 < mooreEdgeOccupationRatio (vicsekFractal 1)
          (toSiteState (vicsekFractal 1)
            (timeEvolution (stackedQshRealSpaceOBC (vicsekFractal 1) m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν)
              t ψ₀)) := by
  let q_star : vicsekFractal 1 := vicsekEquiv (1, ⟨19, by decide⟩)
  let r₀ : vicsekFractal 1 := vicsekEquiv (0, ⟨19, by decide⟩)
  have : Nonempty (vicsekFractal 1) := ⟨r₀⟩
  obtain ⟨epp0, epm0, he0_ne, hepp0, hepm0, hres0⟩ := quadAdjMat_eigs_of_certs (a := 5) (b := 8)
    (pert := 12) (by decide) certs58pp_ok certs58pm_ok disjoint58_ok b0Eff_close
  obtain ⟨epp1, epm1, he1_ne, _, _, _⟩ := quadAdjMat_eigs_of_certs (a := 6) (b := 7)
    (pert := 32) (by decide) certs67pp_ok certs67pm_ok disjoint67_ok b1Eff_close
  rw [show ((5 : ℤ) : ℝ) = 5 by norm_num] at he0_ne hepp0 hepm0 hres0
  rw [show ((6 : ℤ) : ℝ) = 6 by norm_num] at he1_ne
  have he₀_inj : Function.Injective (vicsekE 5 b0Eff epp0 epm0) := fun x y hxy ↦ by
    by_contra hne
    exact he0_ne _ _ (fun h ↦ hne (vicsekEquiv.symm.injective h)) (by
      convert hxy using 1
      · dsimp only [vicsekE, sectorEig]; generalize (vicsekEquiv.symm x).1 = k; fin_cases k <;> rfl
      · dsimp only [vicsekE, sectorEig]; generalize (vicsekEquiv.symm y).1 = k; fin_cases k <;> rfl)
  have he₁_inj : Function.Injective (vicsekE 6 b1Eff epp1 epm1) := fun x y hxy ↦ by
    by_contra hne
    exact he1_ne _ _ (fun h ↦ hne (vicsekEquiv.symm.injective h)) (by
      convert hxy using 1
      · dsimp only [vicsekE, sectorEig]; generalize (vicsekEquiv.symm x).1 = k; fin_cases k <;> rfl
      · dsimp only [vicsekE, sectorEig]; generalize (vicsekEquiv.symm y).1 = k; fin_cases k <;> rfl)
  have hr₀_bulk : r₀.1 ∉ mooreEdgeSites (vicsekFractal 1) := by
    rw [mem_mooreEdgeSites_one_iff]
    change inMooreEdge1 (quadRefl 0 (quadCoord ⟨19, by decide⟩)) ≠ true; decide
  obtain ⟨hbulk_nz, hrho_pos⟩ := vicsek_dk_edge_dom epp0 epm0 hepp0 (hres0 ⟨19, by decide⟩)
  obtain ⟨M, B, ψ₀, ψ_star, E_star, c_star, ψ_sub, E_sub, c_sub, hM_pos, hdecomp, hstar_ne,
    hc_star, heig_star, heig_sub, hgap, hψ₀_bulk, hρ_on⟩ :=
    exists_bulk_to_edge_of_diag_blocks (vicsekFractal 1) (mooreEdgeSites (vicsekFractal 1))
      r₀ hr₀_bulk (vicsekQ 5 b0Eff epp0 epm0) (vicsekQ 6 b1Eff epp1 epm1)
      (vicsekE 5 b0Eff epp0 epm0) (vicsekE 6 b1Eff epp1 epm1)
      (vicsekQ_orth 5 b0Eff epp0 epm0) (vicsekQ_orth 6 b1Eff epp1 epm1)
      (vicsekQ_diag 5 b0Eff epp0 epm0) (vicsekQ_diag 6 b1Eff epp1 epm1)
      he₀_inj he₁_inj q_star (vicsekE_star_min epp0 epm0 hepp0 hepm0) hbulk_nz hrho_pos
  have hρ_star : 0 < mooreEdgeOccupationRatio (vicsekFractal 1)
      (toSiteState (vicsekFractal 1) ψ_star) := by rwa [mooreEdgeOccupationRatio_def]
  obtain ⟨h0, hneg, htend, hev⟩ := vicsekFractal_bulk_to_edge_localization (by omega : 1 ≤ 1)
    (137 * M) (-(117 * M)) (117 * M) (-(137 * M)) (205 * M) (-(205 * M)) (24 * M) 1 B
    hdecomp hstar_ne hc_star heig_star heig_sub hgap hψ₀_bulk hρ_star
  exact ⟨137 * M, -(117 * M), 117 * M, -(137 * M), 205 * M, -(205 * M), 24 * M, 1, B, ψ₀,
    ψ_star, E_star, c_star, ψ_sub, E_sub, c_sub, by ring, by positivity, by positivity,
    by linarith, by positivity, by linarith, by positivity, one_ne_zero, hdecomp, hstar_ne, hc_star,
    heig_star, heig_sub, hgap, hψ₀_bulk, hρ_star, h0.trans (by norm_num), hneg, htend, hev⟩

end VicsekWitness

end Papers.arxiv_2507_17295
