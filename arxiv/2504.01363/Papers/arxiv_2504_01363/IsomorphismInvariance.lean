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

public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2504_01363.DiagonalUnitaries

/-!
# Algebraic characterization of `DU(L_ℤ(G, r))` and isomorphism invariance of `HT(T(G, r))`

This module formalizes Lemmas 8, 9, 10 and Theorem 1 (`ch4-thm2`) in Section 4 of Roman Gorazd,
*Embedding Higman-Thompson groups of unfolding trees into the Leavitt path algebras*
(`arXiv:2504.01363`, lines 524–635):

1. **Symmetric elements & Lemmas 8–9 (`ch4-lem8`, `ch4-lem9`)**: `symmetricElements R V r`,
   symmetry of matrix-like coefficients on a basis (`matrixLike_symmetric_coeff_symm`), and
   coefficient symmetry on `B ⊆ M` (`symmetric_coeff_symm_of_basis_subset`). Note: the
   basis-equality claim `B = C` in Lemma 8 (`ch4-lem8`) is false even on `R_2`
   (`Errata.lean`, `Papers/arxiv-2504.01363/README.md`); Lemma 10 and Theorem 1 do not rely on it.
2. **Lemma 10 (`ch4-lem10`)**: Algebraic characterization `definableDiagonalUnitary`
   (`\widetilde{DU}(L_ℤ(G, r))`) of `diagonalUnitarySubgroup` via `±1`-eigenspace decompositions.
3. **Theorem 1 (`ch4-thm2`)**: Any unital `*`-algebra isomorphism
   `Φ : L_ℤ(G, r) ≃⋆ₐ[ℤ] L_ℤ(H, s)` induces a group isomorphism
   `HT(T(G, r)) ≃* HT(T(H, s))` on sinkless rooted graphs.

## Main declarations

* `symmetricElements`, `matrixLike_symmetric_coeff_symm`,
  `symmetric_coeff_symm_of_basis_subset`: Lemmas 8 (coefficient symmetry) and 9 (`ch4-lem9`).
* `definableDiagonalUnitary`, `mem_definableDiagonalUnitary_iff`: Lemma 10 (`ch4-lem10`).
* `htMulEquivOfStarAlgEquiv`: Theorem 1 (`ch4-thm2`).

## Source correspondence

* Section 4 (`arXiv:2504.01363`, lines 524–635): Lemma 8 (`ch4-lem8`, coefficient symmetry half),
  Lemma 9 (`ch4-lem9`), Lemma 10 (`ch4-lem10`), and Theorem 1 (`ch4-thm2`).

## Formalization notes

* See `Papers/arxiv-2504.01363/README.md` (`## Formalization Notes`) and `Errata.lean` for the
  disproof of Lemma 10's basis-equality claim (`ch4-lem8`) and the standing non-sink assumption
  in Section 4.
-/

public section

namespace Papers.arxiv_2504_01363

universe u v w u' v'

open Quiver.RowFiniteLeavittPathAlgebra

/-! ### 1. Symmetric elements and Lemmas 8–9 (`ch4-lem8`, `ch4-lem9`) -/

section SymmetricElements

variable {V : Type u} [Quiver.{v} V] {r : V}

/-- The additive subgroup `S(L_R(G, r)) = { x ∈ L_R(G, r) | x* = x }` of symmetric elements. -/
def symmetricElements (R : Type w) [CommRing R] (V : Type u) [Quiver.{v} V] (r : V) :
    AddSubgroup (RootedLeavittPathAlgebra R V r) where
  carrier := { x | star x = x }
  zero_mem' := star_zero _
  add_mem' ha hb := by
    change star (_ + _) = _ + _
    rw [star_add]
    exact congrArg₂ (· + ·) ha hb
  neg_mem' ha := by
    change star (-_) = -_
    rw [star_neg]
    exact congrArg Neg.neg ha

@[simp]
theorem mem_symmetricElements_iff (R : Type w) [CommRing R] (V : Type u) [Quiver.{v} V]
    (r : V) (x : RootedLeavittPathAlgebra R V r) :
    x ∈ symmetricElements R V r ↔ star x = x :=
  Iff.rfl

private theorem star_smul_eq {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V] {r : V}
    (c : R) (y : RootedLeavittPathAlgebra R V r) :
    star (c • y) = c • star y :=
  Subtype.ext (by
    rw [RootedLeavittPathAlgebra.val_star, RootedLeavittPathAlgebra.val_smul,
      RootedLeavittPathAlgebra.val_smul, RootedLeavittPathAlgebra.val_star, map_smul])

private theorem deg0_ghostPath_mul_realPath (R : Type w) [CommRing R]
    [DecidableEq (RootedPath V r)] (m n : RootedPath V r) :
    (DirectSum.decompose (unweightedGrading R V)
      (ghostPath (k := R) m.2 * realPath n.2) 0 :
      Quiver.RowFiniteLeavittPathAlgebra R V) =
    if m = n then vertex m.terminus else 0 := by
  by_cases hnt : Nontrivial R
  · rcases m with ⟨wm, pm⟩
    rcases n with ⟨wn, pn⟩
    rcases ghostPath_mul_realPath_trichotomy (k := R) pm pn with ⟨t, ht⟩ | ⟨t, ht⟩ | h0
    · by_cases ht0 : t.length = 0
      · have hw : wm = wn := Quiver.Path.eq_of_length_zero t ht0
        subst hw
        obtain rfl := Quiver.Path.eq_nil_of_length_zero t ht0
        rw [Quiver.Path.comp_nil] at ht
        subst ht
        rw [ghostPath_mul_realPath_self, ite_eq_left rfl, RootedPath.terminus_mk,
          DirectSum.decompose_of_mem_same _ (vertex_mem_unweightedGrading _)]
      · have htpos : 0 < t.length := Nat.pos_of_ne_zero ht0
        have hne : (⟨wm, pm⟩ : RootedPath V r) ≠ ⟨wn, pn⟩ := by
          intro h
          injection h with hw hq
          subst hw
          obtain rfl := eq_of_heq hq
          have := congrArg Quiver.Path.length ht
          rw [Quiver.Path.length_comp] at this
          omega
        rw [ite_eq_right hne, ht, ghostPath_mul_realPath_comp]
        have hmem := realPath_mem_unweightedGrading (k := R) t
        have hd : (t.length : ℤ) ≠ 0 := by omega
        rw [DirectSum.decompose_of_mem_ne _ hmem hd]
    · by_cases ht0 : t.length = 0
      · have hw : wn = wm := Quiver.Path.eq_of_length_zero t ht0
        subst hw
        obtain rfl := Quiver.Path.eq_nil_of_length_zero t ht0
        rw [Quiver.Path.comp_nil] at ht
        subst ht
        rw [ghostPath_mul_realPath_self, ite_eq_left rfl, RootedPath.terminus_mk,
          DirectSum.decompose_of_mem_same _ (vertex_mem_unweightedGrading _)]
      · have hne : (⟨wm, pm⟩ : RootedPath V r) ≠ ⟨wn, pn⟩ := by
          intro h
          injection h with hw hq
          subst hw
          obtain rfl := eq_of_heq hq
          have := congrArg Quiver.Path.length ht
          rw [Quiver.Path.length_comp] at this
          omega
        rw [ite_eq_right hne, ht, ghostPath_comp_mul_realPath]
        have hmem := ghostPath_mem_unweightedGrading (R := R) t
        have hd : -(t.length : ℤ) ≠ 0 := by omega
        rw [DirectSum.decompose_of_mem_ne _ hmem hd]
    · rw [h0, DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero,
        ite_eq_right]
      intro h
      cases h
      rw [ghostPath_mul_realPath_self] at h0
      have h10 : (1 : R) = 0 :=
        (smul_vertex_eq_zero_iff R wm (1 : R)).1 (by rw [one_smul]; exact h0)
      exact not_subsingleton_iff_nontrivial.2 hnt (subsingleton_of_zero_eq_one h10.symm)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h10 : (1 : R) = 0 := Subsingleton.elim 1 0
    rw [← one_smul R (DirectSum.decompose (unweightedGrading R V)
        (ghostPath (k := R) m.2 * realPath n.2) 0 :
        Quiver.RowFiniteLeavittPathAlgebra R V),
      ← one_smul R (if m = n then vertex (k := R) m.terminus else 0),
      h10, zero_smul, zero_smul]

private theorem ghostPath_mul_realPath_of_basis_ne {R : Type w} [CommRing R]
    {V : Type u} [Quiver.{v} V] {r : V}
    (B : MaximalBasis V r) {b₁ b₂ : RootedPath V r}
    (hb₁ : b₁ ∈ B.paths) (hb₂ : b₂ ∈ B.paths) (hne : b₁ ≠ b₂) :
    ghostPath (k := R) b₁.2 * realPath b₂.2 = 0 := by
  rcases b₁ with ⟨w₁, p₁⟩
  rcases b₂ with ⟨w₂, p₂⟩
  rcases ghostPath_mul_realPath_trichotomy (k := R) p₁ p₂ with ⟨t, ht⟩ | ⟨t, ht⟩ | h0
  · exact False.elim (hne (B.independent.eq_of_le hb₁ hb₂ ((IsPrefix.mk_iff p₁ p₂).2 ⟨t, ht⟩)))
  · exact False.elim
      (hne (B.independent.eq_of_le hb₂ hb₁ ((IsPrefix.mk_iff p₂ p₁).2 ⟨t, ht⟩)).symm)
  · exact h0

private theorem ghostPath_rootedPathOfTerminus_eq {R : Type w} [CommRing R]
    {V : Type u} [Quiver.{v} V] {r : V} {b m : RootedPath V r} (hbm : b.terminus = m.terminus) :
    vertex (k := R) b.1 * ghostPath (rootedPathOfTerminus hbm) = ghostPath m.2 := by
  rcases b with ⟨wb, pb⟩
  rcases m with ⟨wm, pm⟩
  rw [RootedPath.terminus_mk, RootedPath.terminus_mk] at hbm
  subst hbm
  rw [rootedPathOfTerminus_mk]
  exact vertex_mul_ghostPath pm

/-- **Lemma 9 (`ch4-lem9`)**: If `x = ∑ b ∈ B, ∑ m ∈ M, k b m • b m*` is symmetric with `B` a
finite maximal basis, `B ⊆ M`, and `T(b) ≠ T(m) → k b m = 0`, then `k b c = k c b` for all
`b, c ∈ B`. -/
theorem symmetric_coeff_symm_of_basis_subset (R : Type w) [CommRing R]
    (B : MaximalBasis V r) (M : Finset (RootedPath V r)) (hBM : B.paths ⊆ M)
    (k : B.paths → RootedPath V r → R)
    (hterm : ∀ (b : B.paths) (m : RootedPath V r), b.1.terminus ≠ m.terminus → k b m = 0)
    (hsym : star (∑ b : B.paths, ∑ m ∈ M, k b m • rootedMonomial (R := R) b.1 m) =
      ∑ b : B.paths, ∑ m ∈ M, k b m • rootedMonomial (R := R) b.1 m) :
    ∀ b c : B.paths, k b c.1 = k c b.1 := by
  classical
  intro b₀ c₀
  by_cases ht : b₀.1.terminus = c₀.1.terminus
  · have hcalc : ∀ (b c : B.paths), b.1.terminus = c.1.terminus →
        (DirectSum.decompose (unweightedGrading R V)
          (ghostPath (k := R) b.1.2 *
            (∑ b' : B.paths, ∑ m ∈ M, k b' m • rootedMonomial (R := R) b'.1 m).1 *
            realPath c.1.2) 0 : Quiver.RowFiniteLeavittPathAlgebra R V) =
        k b c.1 • vertex c.1.terminus := by
      intro b c hbc
      have hmul : ghostPath (k := R) b.1.2 *
          (∑ b' : B.paths, ∑ m ∈ M, k b' m • rootedMonomial (R := R) b'.1 m).1 *
          realPath c.1.2 =
          ∑ m ∈ M, k b m • (ghostPath (k := R) m.2 * realPath c.1.2) := by
        rw [RootedLeavittPathAlgebra.val_sum, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_eq_single b]
        · rw [RootedLeavittPathAlgebra.val_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [RootedLeavittPathAlgebra.val_smul, val_rootedMonomial]
          by_cases hbm : b.1.terminus = m.terminus
          · rw [dite_eq_left hbm, mul_smul_comm, smul_mul_assoc,
              ← mul_assoc (ghostPath b.1.2), ghostPath_mul_realPath_self,
              ghostPath_rootedPathOfTerminus_eq hbm]
          · rw [hterm b m hbm, zero_smul, zero_smul, mul_zero, zero_mul]
        · intro b' _ hne
          rw [RootedLeavittPathAlgebra.val_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_eq_zero fun m _ => ?_
          rw [RootedLeavittPathAlgebra.val_smul, val_rootedMonomial]
          by_cases hbm : b'.1.terminus = m.terminus
          · rw [dite_eq_left hbm, mul_smul_comm, smul_mul_assoc,
              ← mul_assoc (ghostPath b.1.2)]
            have h0 : ghostPath (k := R) b.1.2 * realPath b'.1.2 = 0 :=
              ghostPath_mul_realPath_of_basis_ne B b.2 b'.2 (fun h => hne (Subtype.ext h.symm))
            rw [h0, zero_mul, zero_mul, smul_zero]
          · rw [dite_eq_right hbm, smul_zero, mul_zero, zero_mul]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ b))
      rw [hmul]
      have hdec_sum : ∀ (s : Finset (RootedPath V r))
          (f : RootedPath V r → Quiver.RowFiniteLeavittPathAlgebra R V),
          (DirectSum.decompose (unweightedGrading R V) (∑ i ∈ s, f i) 0 :
            Quiver.RowFiniteLeavittPathAlgebra R V) =
          ∑ i ∈ s, (DirectSum.decompose (unweightedGrading R V) (f i) 0 :
            Quiver.RowFiniteLeavittPathAlgebra R V) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty, DirectSum.decompose_zero, DirectSum.zero_apply,
            ZeroMemClass.coe_zero]
        | @insert a s' ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.decompose_add,
            DirectSum.add_apply, Submodule.coe_add, ih]
      rw [hdec_sum]
      simp_rw [DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul,
        deg0_ghostPath_mul_realPath]
      rw [Finset.sum_eq_single c.1]
      · rw [ite_eq_left rfl]
      · intro m _ hne; rw [ite_eq_right hne, smul_zero]
      · intro hnot; exact False.elim (hnot (hBM c.2))
    have h1 := hcalc b₀ c₀ ht
    have h2 := hcalc c₀ b₀ ht.symm
    have hinvol : ghostPath (k := R) b₀.1.2 *
        (∑ b' : B.paths, ∑ m ∈ M, k b' m • rootedMonomial (R := R) b'.1 m).1 *
        realPath c₀.1.2 =
        invol R V (ghostPath (k := R) c₀.1.2 *
          (∑ b' : B.paths, ∑ m ∈ M, k b' m • rootedMonomial (R := R) b'.1 m).1 *
          realPath b₀.1.2) := by
      rw [invol_mul, invol_mul, invol_realPath, invol_ghostPath,
        ← RootedLeavittPathAlgebra.val_star, hsym, mul_assoc]
    have hinv_deg0 :
        (DirectSum.decompose (unweightedGrading R V)
          (invol R V (ghostPath (k := R) c₀.1.2 *
            (∑ b' : B.paths, ∑ m ∈ M, k b' m • rootedMonomial (R := R) b'.1 m).1 *
            realPath b₀.1.2)) 0 : Quiver.RowFiniteLeavittPathAlgebra R V) =
        k c₀ b₀.1 • vertex b₀.1.terminus := by
      have hmul' : ghostPath (k := R) c₀.1.2 *
          (∑ b' : B.paths, ∑ m ∈ M, k b' m • rootedMonomial (R := R) b'.1 m).1 *
          realPath b₀.1.2 =
          ∑ m ∈ M, k c₀ m • (ghostPath (k := R) m.2 * realPath b₀.1.2) := by
        rw [RootedLeavittPathAlgebra.val_sum, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_eq_single c₀]
        · rw [RootedLeavittPathAlgebra.val_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [RootedLeavittPathAlgebra.val_smul, val_rootedMonomial]
          by_cases hcm : c₀.1.terminus = m.terminus
          · rw [dite_eq_left hcm, mul_smul_comm, smul_mul_assoc,
              ← mul_assoc (ghostPath c₀.1.2), ghostPath_mul_realPath_self,
              ghostPath_rootedPathOfTerminus_eq hcm]
          · rw [hterm c₀ m hcm, zero_smul, zero_smul, mul_zero, zero_mul]
        · intro b' _ hne
          rw [RootedLeavittPathAlgebra.val_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_eq_zero fun m _ => ?_
          rw [RootedLeavittPathAlgebra.val_smul, val_rootedMonomial]
          by_cases hbm : b'.1.terminus = m.terminus
          · rw [dite_eq_left hbm, mul_smul_comm, smul_mul_assoc,
              ← mul_assoc (ghostPath c₀.1.2)]
            have h0 : ghostPath (k := R) c₀.1.2 * realPath b'.1.2 = 0 :=
              ghostPath_mul_realPath_of_basis_ne B c₀.2 b'.2 (fun h => hne (Subtype.ext h.symm))
            rw [h0, zero_mul, zero_mul, smul_zero]
          · rw [dite_eq_right hbm, smul_zero, mul_zero, zero_mul]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ c₀))
      rw [hmul', map_sum]
      simp_rw [map_smul, invol_mul, invol_realPath, invol_ghostPath]
      have hdec_sum : ∀ (s : Finset (RootedPath V r))
          (f : RootedPath V r → Quiver.RowFiniteLeavittPathAlgebra R V),
          (DirectSum.decompose (unweightedGrading R V) (∑ i ∈ s, f i) 0 :
            Quiver.RowFiniteLeavittPathAlgebra R V) =
          ∑ i ∈ s, (DirectSum.decompose (unweightedGrading R V) (f i) 0 :
            Quiver.RowFiniteLeavittPathAlgebra R V) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty, DirectSum.decompose_zero, DirectSum.zero_apply,
            ZeroMemClass.coe_zero]
        | @insert a s' ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.decompose_add,
            DirectSum.add_apply, Submodule.coe_add, ih]
      rw [hdec_sum]
      simp_rw [DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul,
        deg0_ghostPath_mul_realPath]
      rw [Finset.sum_eq_single b₀.1]
      · rw [ite_eq_left rfl]
      · intro m _ hne; rw [ite_eq_right hne.symm, smul_zero]
      · intro hnot; exact False.elim (hnot (hBM b₀.2))
    rw [hinvol, hinv_deg0, ht] at h1
    have hdiff : (k b₀ c₀.1 - k c₀ b₀.1) • vertex (k := R) c₀.1.terminus = 0 := by
      rw [sub_smul, h1, sub_self]
    rwa [smul_vertex_eq_zero_iff, sub_eq_zero] at hdiff
  · rw [hterm b₀ c₀.1 ht, hterm c₀ b₀.1 (Ne.symm ht)]

/-- **Lemma 8 (`ch4-lem8`, symmetry of coefficients on a basis)**: Special case of Lemma 9
when `M = B`. -/
theorem matrixLike_symmetric_coeff_symm (R : Type w) [CommRing R]
    (B : MaximalBasis V r) (k : B.paths → B.paths → R)
    (hterm : ∀ b c : B.paths, b.1.terminus ≠ c.1.terminus → k b c = 0)
    (hsym : star (∑ b : B.paths, ∑ c : B.paths, k b c • rootedMonomial (R := R) b.1 c.1) =
      ∑ b : B.paths, ∑ c : B.paths, k b c • rootedMonomial (R := R) b.1 c.1) :
    ∀ b c : B.paths, k b c = k c b := by
  classical
  let k' : B.paths → RootedPath V r → R := fun b m =>
    if hm : m ∈ B.paths then k b ⟨m, hm⟩ else 0
  have heq :
      (∑ b : B.paths, ∑ c : B.paths, k b c • rootedMonomial (R := R) b.1 c.1) =
      ∑ b : B.paths, ∑ m ∈ B.paths, k' b m • rootedMonomial (R := R) b.1 m := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_coe_sort B.paths (fun m => k' b m • rootedMonomial (R := R) b.1 m)]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only [k']
    rw [dite_eq_left c.2]
  rw [heq] at hsym
  have h9 := symmetric_coeff_symm_of_basis_subset R B B.paths (Finset.Subset.refl _) k'
    (fun b m ht' => by
      dsimp only [k']
      split_ifs with hm
      · exact hterm b ⟨m, hm⟩ ht'
      · rfl)
    hsym
  intro b c
  have hbc := h9 b c
  dsimp only [k'] at hbc
  rw [dite_eq_left c.2, dite_eq_left b.2] at hbc
  exact hbc

end SymmetricElements

/-! ### 2. Definable characterization of `DU(L_ℤ(G, r))` (`ch4-lem10`) and Theorem 1 (`ch4-thm2`) -/

section DefinableAndIsomorphism

variable {V : Type u} [Quiver.{v} V] {r : V}

/-- The algebraically definable subset `\widetilde{DU}(L_ℤ(G, r))` of symmetric unitaries `x`
such that every `y ∈ L_ℤ(G, r)` splits as `y = y₊ + y₋` with `x y₊ = y₊` and `x y₋ = -y₋`. -/
def definableDiagonalUnitary (V : Type u) [Quiver.{v} V] (r : V) :
    Set (unitary (RootedLeavittPathAlgebra ℤ V r)) :=
  { x | star (x : RootedLeavittPathAlgebra ℤ V r) = (x : RootedLeavittPathAlgebra ℤ V r) ∧
      ∀ y : RootedLeavittPathAlgebra ℤ V r,
        ∃ y_pos y_neg : RootedLeavittPathAlgebra ℤ V r,
          y = y_pos + y_neg ∧
            (x : RootedLeavittPathAlgebra ℤ V r) * y_pos = y_pos ∧
            (x : RootedLeavittPathAlgebra ℤ V r) * y_neg = -y_neg }

theorem mem_definableDiagonalUnitary_set_iff (V : Type u) [Quiver.{v} V] (r : V)
    (x : unitary (RootedLeavittPathAlgebra ℤ V r)) :
    x ∈ definableDiagonalUnitary V r ↔
      star (x : RootedLeavittPathAlgebra ℤ V r) = (x : RootedLeavittPathAlgebra ℤ V r) ∧
        ∀ y : RootedLeavittPathAlgebra ℤ V r,
          ∃ y_pos y_neg : RootedLeavittPathAlgebra ℤ V r,
            y = y_pos + y_neg ∧
              (x : RootedLeavittPathAlgebra ℤ V r) * y_pos = y_pos ∧
              (x : RootedLeavittPathAlgebra ℤ V r) * y_neg = -y_neg :=
  Iff.rfl

private theorem applyPath_eq_append {V : Type u} [Quiver.{v} V] {r : V}
    (φ : HigmanThompsonRep V r) (b : φ.domBasis.paths)
    {wφ : V} {pφ : Quiver.Path r wφ} (hφ : φ.applyBasis b = ⟨wφ, pφ⟩)
    (ht : b.1.terminus = wφ)
    {c : RootedPath V r} (r₀ : Quiver.Path b.1.terminus c.terminus)
    (hr : c = b.1.append r₀)
    (hc : c ∈ generatedSubspace (φ.domBasis.paths : Set _)) :
    φ.applyPath hc = RootedPath.append ⟨wφ, pφ⟩ (ht ▸ r₀) := by
  have haux : ∀ (y : RootedPath V r)
      (he : b.1.terminus = y.terminus) (hy' : y = ⟨wφ, pφ⟩) (ht' : b.1.terminus = wφ),
      y.append (transportPath he r₀) = RootedPath.append ⟨wφ, pφ⟩ (ht' ▸ r₀) := by
    intro y he hy' ht'
    subst hy'
    subst ht'
    rfl
  exact (φ.applyPath_append_of_eq b r₀ hc hr).trans
    (haux (φ.applyBasis b) (φ.terminus_eq b) hφ ht)

private theorem rootedPathPair_eq_rootedProj_of_applyBasis_eq {R : Type w} [CommRing R]
    {V : Type u} [Quiver.{v} V] {r : V} (φ : HigmanThompsonRep V r) (b : φ.domBasis.paths)
    (h : φ.applyBasis b = b.1) :
    rootedPathPair (R := R) (φ.applyBasis b) (φ.terminus_eq b ▸ b.1.2) =
      rootedProj (R := R) b.1 := by
  have haux : ∀ (y : RootedPath V r)
      (he : b.1.terminus = y.terminus) (hy' : y = b.1),
      rootedPathPair (R := R) y (he ▸ b.1.2) = rootedProj (R := R) b.1 := by
    intro y he hy'
    subst hy'
    rfl
  exact haux (φ.applyBasis b) (φ.terminus_eq b) h

private theorem val_zsmul {V : Type u} [Quiver.{v} V] {r : V}
    (c : ℤ) (x : RootedLeavittPathAlgebra ℤ V r) :
    ((c • x : RootedLeavittPathAlgebra ℤ V r) : Quiver.RowFiniteLeavittPathAlgebra ℤ V) =
      c • x.1 :=
  map_zsmul (rootedLeavittSubalgebra ℤ V r).toSubmodule.subtype c x

private theorem deg0_int_smul {V : Type u} [Quiver.{v} V] (c : ℤ)
    (a : Quiver.RowFiniteLeavittPathAlgebra ℤ V) :
    (DirectSum.decompose (unweightedGrading ℤ V) (c • a) 0 :
      Quiver.RowFiniteLeavittPathAlgebra ℤ V) =
    c • (DirectSum.decompose (unweightedGrading ℤ V) a 0 :
      Quiver.RowFiniteLeavittPathAlgebra ℤ V) := by
  erw [DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
  rfl

private theorem deg0_zsmul {V : Type u} [Quiver.{v} V] (c : ℤ)
    (a : Quiver.RowFiniteLeavittPathAlgebra ℤ V) :
    (DirectSum.decompose (unweightedGrading ℤ V)
      (@HSMul.hSMul ℤ (Quiver.RowFiniteLeavittPathAlgebra ℤ V)
        (Quiver.RowFiniteLeavittPathAlgebra ℤ V)
        (@instHSMul ℤ (Quiver.RowFiniteLeavittPathAlgebra ℤ V) ZSMul.toSMul) c a) 0 :
      Quiver.RowFiniteLeavittPathAlgebra ℤ V) =
    c • (DirectSum.decompose (unweightedGrading ℤ V) a 0 :
      Quiver.RowFiniteLeavittPathAlgebra ℤ V) := by
  rw [← Int.cast_smul_eq_zsmul ℤ c a, Int.cast_id]
  exact deg0_int_smul c a

private theorem mem_span_rootedPathPair_left_of_refines_int {V : Type u} [Quiver.{v} V]
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] {r : V}
    {ι : Type*} (s : Finset ι) (k : ι → ℤ)
    (m : ι → RootedPath V r) (n : ∀ i, Quiver.Path r (m i).terminus)
    (B : MaximalBasis V r) (href : ∀ i ∈ s, ∃ b ∈ B.paths, m i ≼ₚ b) :
    (∑ i ∈ s, k i • rootedPathPair (R := ℤ) (m i) (n i)) ∈
      Submodule.span ℤ (Set.range fun x : Σ b : B.paths, Quiver.Path r b.1.terminus =>
        rootedPathPair (R := ℤ) x.1.1 x.2) := by
  have hs := mem_span_rootedPathPair_left_of_refines ℤ s k m n B href
  rw [Finset.sum_congr rfl fun i _ =>
    (Int.cast_smul_eq_zsmul ℤ (k i) (rootedPathPair (R := ℤ) (m i) (n i))).symm]
  exact hs

private theorem zsmul_vertex_eq_zero_iff {V : Type u} [Quiver.{v} V] (w : V) (c : ℤ) :
    @HSMul.hSMul ℤ (Quiver.RowFiniteLeavittPathAlgebra ℤ V)
      (Quiver.RowFiniteLeavittPathAlgebra ℤ V)
      (@instHSMul ℤ (Quiver.RowFiniteLeavittPathAlgebra ℤ V) ZSMul.toSMul)
      c (vertex (k := ℤ) w) = 0 ↔ c = 0 := by
  rw [← Int.cast_smul_eq_zsmul ℤ c (vertex (k := ℤ) w), Int.cast_id]
  exact smul_vertex_eq_zero_iff ℤ w c

private theorem applyPath_comp_of_applyBasis {V : Type u} [Quiver.{v} V] {r : V}
    (φ : HigmanThompsonRep V r) {wb wc : V}
    {pb : Quiver.Path r wb} (hb : (⟨wb, pb⟩ : RootedPath V r) ∈ φ.domBasis.paths)
    {pφ : Quiver.Path r wb} (hφ : φ.applyBasis ⟨⟨wb, pb⟩, hb⟩ = ⟨wb, pφ⟩)
    (s : Quiver.Path wb wc)
    (hc : (⟨wc, pb.comp s⟩ : RootedPath V r) ∈
      generatedSubspace (φ.domBasis.paths : Set (RootedPath V r))) :
    φ.applyPath hc = ⟨wc, pφ.comp s⟩ := by
  have happ : φ.applyPath hc =
      (φ.applyBasis ⟨⟨wb, pb⟩, hb⟩).append (transportPath (φ.terminus_eq ⟨⟨wb, pb⟩, hb⟩) s) :=
    φ.applyPath_append_of_eq ⟨⟨wb, pb⟩, hb⟩ s hc (RootedPath.append_mk wb wc pb s).symm
  have haux : ∀ (y : RootedPath V r)
      (he : RootedPath.terminus (⟨wb, pb⟩ : RootedPath V r) = y.terminus),
      y = ⟨wb, pφ⟩ → y.append (transportPath he s) = ⟨wc, pφ.comp s⟩ := by
    rintro y he rfl
    obtain rfl : he = rfl := Subsingleton.elim _ _
    exact RootedPath.append_mk wb wc pφ s
  exact happ.trans (haux _ _ hφ)

private theorem smul_applyBasis_mul_rootedPathPair_of_prefix {V : Type u} [Quiver.{v} V] {r : V}
    (φ : HigmanThompsonRep V r) (c : ℤ) (b₀ : φ.domBasis.paths)
    {c₀ : RootedPath V r} (hc₀ : c₀ ∈ generatedSubspace (φ.domBasis.paths : Set (RootedPath V r)))
    (r₀ : Quiver.Path b₀.1.terminus c₀.terminus) (hr₀ : c₀ = b₀.1.append r₀)
    (q : Quiver.Path r c₀.terminus) :
    (c • rootedPathPair (R := ℤ) (φ.applyBasis b₀) (φ.terminus_eq b₀ ▸ b₀.1.2)).1 *
      (rootedPathPair (R := ℤ) c₀ q).1 =
    c • (realPath (k := ℤ) (φ.applyPath hc₀).2 * ghostPath q) := by
  have hb₀c₀ : b₀.1 ≼ₚ c₀ := IsPrefix.of_append r₀ hr₀
  rcases b₀ with ⟨⟨wb₀, pb₀⟩, hb₀B⟩
  rcases c₀ with ⟨wc₀, pc₀⟩
  obtain ⟨s₀, rfl⟩ := (IsPrefix.mk_iff pb₀ pc₀).1 hb₀c₀
  obtain ⟨wφ, pφ, hφ⟩ :
      ∃ (wφ : V) (pφ : Quiver.Path r wφ), φ.applyBasis ⟨⟨wb₀, pb₀⟩, hb₀B⟩ = ⟨wφ, pφ⟩ :=
    ⟨_, _, rfl⟩
  have htw : wφ = wb₀ := by
    rw [← RootedPath.terminus_mk wb₀ pb₀,
      ← φ.terminus_applyBasis ⟨⟨wb₀, pb₀⟩, hb₀B⟩, hφ, RootedPath.terminus_mk]
  obtain rfl := htw.symm
  have happ := applyPath_comp_of_applyBasis φ hb₀B hφ s₀ hc₀
  have hleft :
      (c • rootedPathPair (R := ℤ) (φ.applyBasis ⟨⟨wb₀, pb₀⟩, hb₀B⟩)
        (φ.terminus_eq ⟨⟨wb₀, pb₀⟩, hb₀B⟩ ▸ pb₀)).1 =
      c • (realPath (k := ℤ) pφ * ghostPath pb₀) := by
    have haux :
        ∀ (y : RootedPath V r)
          (he : RootedPath.terminus (⟨wb₀, pb₀⟩ : RootedPath V r) = y.terminus),
          y = ⟨wb₀, pφ⟩ →
          (c • rootedPathPair (R := ℤ) y (he ▸ pb₀)).1 =
            c • (realPath (k := ℤ) pφ * ghostPath pb₀) := by
      rintro y he rfl
      obtain rfl : he = rfl := Subsingleton.elim _ _
      rw [val_zsmul, val_rootedPathPair]
      rfl
    exact haux _ (φ.terminus_eq ⟨⟨wb₀, pb₀⟩, hb₀B⟩) hφ
  have hright :
      (rootedPathPair (R := ℤ) (⟨wc₀, pb₀.comp s₀⟩ : RootedPath V r) q).1 =
        realPath (k := ℤ) (pb₀.comp s₀) * ghostPath q :=
    val_rootedPathPair _ _
  have hreal_phi : realPath (k := ℤ) (φ.applyPath hc₀).2 = realPath (k := ℤ) (pφ.comp s₀) := by
    have aux : ∀ (a : RootedPath V r), a = ⟨wc₀, pφ.comp s₀⟩ →
        realPath (k := ℤ) a.2 = realPath (pφ.comp s₀) := by
      rintro a rfl; rfl
    exact aux _ happ
  rw [hleft, hright, hreal_phi, smul_mul_assoc]
  calc
    c • ((realPath (k := ℤ) pφ * ghostPath pb₀) * (realPath (pb₀.comp s₀) * ghostPath q))
      = c • (realPath pφ * ((ghostPath pb₀ * realPath (pb₀.comp s₀)) * ghostPath q)) := by
          simp only [mul_assoc]
    _ = c • (realPath (pφ.comp s₀) * ghostPath q) := by
          rw [ghostPath_mul_realPath_comp, realPath_comp, mul_assoc]

private theorem smul_applyBasis_mul_rootedPathPair_of_ne {V : Type u} [Quiver.{v} V] {r : V}
    (φ : HigmanThompsonRep V r) (c : ℤ) (b₀ b : φ.domBasis.paths) (hne : b ≠ b₀)
    {c₀ : RootedPath V r} (r₀ : Quiver.Path b₀.1.terminus c₀.terminus)
    (hr₀ : c₀ = b₀.1.append r₀) (q : Quiver.Path r c₀.terminus) :
    (c • rootedPathPair (R := ℤ) (φ.applyBasis b) (φ.terminus_eq b ▸ b.1.2)).1 *
      (rootedPathPair (R := ℤ) c₀ q).1 = 0 := by
  have hb₀c₀ : b₀.1 ≼ₚ c₀ := IsPrefix.of_append r₀ hr₀
  rcases b with ⟨⟨wb, pb⟩, hbB⟩
  rcases b₀ with ⟨⟨wb₀, pb₀⟩, hb₀B⟩
  rcases c₀ with ⟨wc₀, pc₀⟩
  obtain ⟨s₀, rfl⟩ := (IsPrefix.mk_iff pb₀ pc₀).1 hb₀c₀
  obtain ⟨wφ, pφ, hφ⟩ :
      ∃ (wφ : V) (pφ : Quiver.Path r wφ), φ.applyBasis ⟨⟨wb, pb⟩, hbB⟩ = ⟨wφ, pφ⟩ :=
    ⟨_, _, rfl⟩
  have htw : wφ = wb := by
    rw [← RootedPath.terminus_mk wb pb,
      ← φ.terminus_applyBasis ⟨⟨wb, pb⟩, hbB⟩, hφ, RootedPath.terminus_mk]
  obtain rfl := htw.symm
  have hleft :
      (c • rootedPathPair (R := ℤ) (φ.applyBasis ⟨⟨wb, pb⟩, hbB⟩)
        (φ.terminus_eq ⟨⟨wb, pb⟩, hbB⟩ ▸ pb)).1 =
      c • (realPath (k := ℤ) pφ * ghostPath pb) := by
    have haux :
        ∀ (y : RootedPath V r)
          (he : RootedPath.terminus (⟨wb, pb⟩ : RootedPath V r) = y.terminus),
          y = ⟨wb, pφ⟩ →
          (c • rootedPathPair (R := ℤ) y (he ▸ pb)).1 =
            c • (realPath (k := ℤ) pφ * ghostPath pb) := by
      rintro y he rfl
      obtain rfl : he = rfl := Subsingleton.elim _ _
      rw [val_zsmul, val_rootedPathPair]
      rfl
    exact haux _ (φ.terminus_eq ⟨⟨wb, pb⟩, hbB⟩) hφ
  have hright :
      (rootedPathPair (R := ℤ) (⟨wc₀, pb₀.comp s₀⟩ : RootedPath V r) q).1 =
        realPath (k := ℤ) (pb₀.comp s₀) * ghostPath q :=
    val_rootedPathPair _ _
  rw [hleft, hright, realPath_comp, smul_mul_assoc]
  have h0 : ghostPath (k := ℤ) pb * realPath pb₀ = 0 :=
    ghostPath_mul_realPath_of_basis_ne φ.domBasis hbB hb₀B (fun h => hne (Subtype.ext h))
  calc
    c • ((realPath (k := ℤ) pφ * ghostPath pb) *
        ((realPath pb₀ * realPath s₀) * ghostPath q))
      = c • ((realPath pφ * (ghostPath pb * realPath pb₀)) * realPath s₀ * ghostPath q) := by
          simp only [mul_assoc]
    _ = 0 := by rw [h0, mul_zero, zero_mul, zero_mul, smul_zero]

private theorem ghostPath_applyPath_mul_realPath_of_same_prefix {V : Type u}
    [Quiver.{v} V] {r : V} (φ : HigmanThompsonRep V r) (b₁ b₂ : φ.domBasis.paths) (hb : b₁ = b₂)
    {c₁ c₂ : RootedPath V r}
    (hc₁ : c₁ ∈ generatedSubspace (φ.domBasis.paths : Set (RootedPath V r)))
    (hc₂ : c₂ ∈ generatedSubspace (φ.domBasis.paths : Set (RootedPath V r)))
    (r₁ : Quiver.Path b₁.1.terminus c₁.terminus) (hr₁ : c₁ = b₁.1.append r₁)
    (r₂ : Quiver.Path b₂.1.terminus c₂.terminus) (hr₂ : c₂ = b₂.1.append r₂)
    (h0 : ghostPath (k := ℤ) c₁.2 * realPath c₂.2 = 0) :
    ghostPath (k := ℤ) (φ.applyPath hc₁).2 * realPath (φ.applyPath hc₂).2 = 0 := by
  subst hb
  have hb₁c₁ : b₁.1 ≼ₚ c₁ := IsPrefix.of_append r₁ hr₁
  have hb₁c₂ : b₁.1 ≼ₚ c₂ := IsPrefix.of_append r₂ hr₂
  rcases b₁ with ⟨⟨wb, pb⟩, hbB⟩
  rcases c₁ with ⟨wc₁, pc₁⟩
  rcases c₂ with ⟨wc₂, pc₂⟩
  obtain ⟨s₁, rfl⟩ := (IsPrefix.mk_iff pb pc₁).1 hb₁c₁
  obtain ⟨s₂, rfl⟩ := (IsPrefix.mk_iff pb pc₂).1 hb₁c₂
  obtain ⟨wφ, pφ, hφ⟩ :
      ∃ (wφ : V) (pφ : Quiver.Path r wφ), φ.applyBasis ⟨⟨wb, pb⟩, hbB⟩ = ⟨wφ, pφ⟩ :=
    ⟨_, _, rfl⟩
  have htw : wφ = wb := by
    rw [← RootedPath.terminus_mk wb pb,
      ← φ.terminus_applyBasis ⟨⟨wb, pb⟩, hbB⟩, hφ, RootedPath.terminus_mk]
  obtain rfl := htw.symm
  have happ₁ := applyPath_comp_of_applyBasis φ hbB hφ s₁ hc₁
  have happ₂ := applyPath_comp_of_applyBasis φ hbB hφ s₂ hc₂
  have hghost : ghostPath (k := ℤ) (φ.applyPath hc₁).2 = ghostPath (k := ℤ) (pφ.comp s₁) := by
    have aux : ∀ (a : RootedPath V r), a = ⟨wc₁, pφ.comp s₁⟩ →
        ghostPath (k := ℤ) a.2 = ghostPath (pφ.comp s₁) := by
      rintro a rfl; rfl
    exact aux _ happ₁
  have hreal : realPath (k := ℤ) (φ.applyPath hc₂).2 = realPath (k := ℤ) (pφ.comp s₂) := by
    have aux : ∀ (a : RootedPath V r), a = ⟨wc₂, pφ.comp s₂⟩ →
        realPath (k := ℤ) a.2 = realPath (pφ.comp s₂) := by
      rintro a rfl; rfl
    exact aux _ happ₂
  rw [hghost, hreal, ghostPath_comp, realPath_comp, ← mul_assoc (ghostPath s₁ * ghostPath pφ),
    mul_assoc (ghostPath s₁) (ghostPath pφ) (realPath pφ),
    ghostPath_mul_realPath_self, mul_assoc (ghostPath s₁), vertex_mul_realPath]
  change ghostPath (k := ℤ) (pb.comp s₁) * realPath (pb.comp s₂) = 0 at h0
  rw [ghostPath_comp, realPath_comp, ← mul_assoc (ghostPath s₁ * ghostPath pb),
    mul_assoc (ghostPath s₁) (ghostPath pb) (realPath pb),
    ghostPath_mul_realPath_self, mul_assoc (ghostPath s₁), vertex_mul_realPath] at h0
  exact h0

private theorem deg0_vertex_mul_ghostPath_mul_realPath_of_ne {V : Type u} [Quiver.{v} V] {r : V}
    (c₁ c₂ : RootedPath V r) (heq : c₁ = c₂)
    (q : Quiver.Path r c₁.terminus) (hne : (⟨c₁.terminus, q⟩ : RootedPath V r) ≠ c₂) :
    (DirectSum.decompose (unweightedGrading ℤ V)
      (vertex (k := ℤ) c₂.terminus * ghostPath q * realPath c₂.2) 0 :
      Quiver.RowFiniteLeavittPathAlgebra ℤ V) = 0 := by
  classical
  subst heq
  rw [vertex_mul_ghostPath]
  exact (deg0_ghostPath_mul_realPath ℤ ⟨c₁.terminus, q⟩ c₁).trans (ite_eq_right hne)

/-- **Lemma 10 (`ch4-lem10`)**: For any sinkless rooted graph `(G, r)`,
`x ∈ \widetilde{DU}(L_ℤ(G, r))` if and only if `x ∈ DU(L_ℤ(G, r))`. -/
theorem mem_definableDiagonalUnitary_iff
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] [∀ v : V, Nonempty (Σ w : V, v ⟶ w)]
    (x : unitary (RootedLeavittPathAlgebra ℤ V r)) :
    x ∈ definableDiagonalUnitary V r ↔ x ∈ diagonalUnitarySubgroup V r := by
  classical
  constructor
  · rintro ⟨_, hsplit⟩
    obtain ⟨φ, κ, hx⟩ := exists_rep_signs_of_mem_unitary x
    let B := φ.domBasis
    have hfix : ∀ b₀ : B.paths, φ.applyBasis b₀ = b₀.1 := by
      intro b₀
      by_contra hne_φ
      obtain ⟨y_pos, y_neg, hy_sum, hy_pos, hy_neg⟩ := hsplit (rootedProj (R := ℤ) b₀.1)
      have hpos_mem : y_pos.1 ∈ (rootedLeavittSubalgebra ℤ V r).toSubmodule := y_pos.2
      have hneg_mem : y_neg.1 ∈ (rootedLeavittSubalgebra ℤ V r).toSubmodule := y_neg.2
      rw [← rootedLeavittSubalgebra_eq_span, Finsupp.mem_span_range_iff_exists_finsupp]
        at hpos_mem hneg_mem
      obtain ⟨c_pos, hc_pos⟩ := hpos_mem
      obtain ⟨c_neg, hc_neg⟩ := hneg_mem
      have hy_pos_c : y_pos = ∑ z ∈ c_pos.support, c_pos z • rootedPathPair (R := ℤ) z.1 z.2 := by
        apply Subtype.ext
        rw [← hc_pos, Finsupp.sum, RootedLeavittPathAlgebra.val_sum]
        exact Finset.sum_congr rfl fun _ _ => (val_zsmul _ _).symm
      have hy_neg_c : y_neg = ∑ z ∈ c_neg.support, c_neg z • rootedPathPair (R := ℤ) z.1 z.2 := by
        apply Subtype.ext
        rw [← hc_neg, Finsupp.sum, RootedLeavittPathAlgebra.val_sum]
        exact Finset.sum_congr rfl fun _ _ => (val_zsmul _ _).symm
      let S₀ : Finset (RootedPath V r) :=
        B.paths ∪ c_pos.support.image (fun z => z.1) ∪
          c_neg.support.image (fun z => z.1)
      obtain ⟨C₀, hC₀⟩ := MaximalBasis.exists_refining S₀
      obtain ⟨C, hC₀C, hlenC⟩ := C₀.exists_refining_le_length
        (b₀.1.length + (φ.applyBasis b₀).length + 1)
      have hBC : ∀ b ∈ B.paths, ∃ c ∈ C.paths, b ≼ₚ c := by
        intro b hb
        obtain ⟨c₀, hc₀, hbc₀⟩ := hC₀ b (Finset.mem_union_left _ (Finset.mem_union_left _ hb))
        obtain ⟨c, hc, hc₀c⟩ := hC₀C c₀ hc₀
        exact ⟨c, hc, hbc₀.trans hc₀c⟩
      have hC_sub_B : (C.paths : Set (RootedPath V r)) ⊆
          generatedSubspace (B.paths : Set (RootedPath V r)) :=
        HigmanThompsonRep.subset_generatedSubspace_of_refines hBC
      obtain ⟨c₀, hc₀C, hb₀c₀⟩ := hBC b₀.1 b₀.2
      let c₀' : C.paths := ⟨c₀, hc₀C⟩
      have hRHS_deg0 :
          (DirectSum.decompose (unweightedGrading ℤ V)
            (ghostPath (k := ℤ) (φ.applyPath (hC_sub_B c₀'.2)).2 *
              (rootedProj (R := ℤ) b₀.1).1 * realPath c₀'.1.2) 0 :
            Quiver.RowFiniteLeavittPathAlgebra ℤ V) = 0 := by
        rcases b₀ with ⟨⟨wb₀, pb₀⟩, hb₀B⟩
        rcases c₀ with ⟨wc₀, pc₀⟩
        obtain ⟨r₀, hr₀_eq⟩ := (IsPrefix.mk_iff pb₀ pc₀).1 hb₀c₀
        obtain ⟨wφ, pφ, hφb⟩ :
            ∃ (wφ : V) (pφ : Quiver.Path r wφ), φ.applyBasis ⟨⟨wb₀, pb₀⟩, hb₀B⟩ = ⟨wφ, pφ⟩ :=
          ⟨_, _, rfl⟩
        have ht : wφ = wb₀ := by
          rw [← RootedPath.terminus_mk wb₀ pb₀, ← φ.terminus_applyBasis ⟨⟨wb₀, pb₀⟩, hb₀B⟩,
            hφb, RootedPath.terminus_mk]
        obtain rfl := ht.symm
        have hc₀_app :
            (⟨wc₀, pb₀.comp r₀⟩ : RootedPath V r) ∈
              generatedSubspace (B.paths : Set (RootedPath V r)) := by
          rw [← hr₀_eq]
          exact hC_sub_B c₀'.2
        have h_eq : φ.applyPath (hC_sub_B c₀'.2) = ⟨wc₀, pφ.comp r₀⟩ := by
          have happ := applyPath_comp_of_applyBasis φ hb₀B hφb r₀ hc₀_app
          have hsub : c₀'.1 = ⟨wc₀, pb₀.comp r₀⟩ := Sigma.ext rfl (heq_of_eq hr₀_eq)
          have hcongr : φ.applyPath (hC_sub_B c₀'.2) = φ.applyPath hc₀_app := by
            have aux : ∀ {q₁ q₂ : RootedPath V r} (hq : q₁ = q₂)
                (h₁ : q₁ ∈ generatedSubspace (B.paths : Set _))
                (h₂ : q₂ ∈ generatedSubspace (B.paths : Set _)),
                φ.applyPath h₁ = φ.applyPath h₂ := by rintro _ _ rfl _ _; rfl
            exact aux hsub _ _
          exact hcongr.trans happ
        have hghost_eq :
            ghostPath (k := ℤ) (φ.applyPath (hC_sub_B c₀'.2)).2 =
              ghostPath (k := ℤ) (pφ.comp r₀) := by
          have aux : ∀ (a : RootedPath V r), a = ⟨wc₀, pφ.comp r₀⟩ →
              ghostPath (k := ℤ) a.2 = ghostPath (pφ.comp r₀) := by
            rintro ⟨_, _⟩ h; injection h with h1 h2; subst h1; obtain rfl := eq_of_heq h2; rfl
          exact aux _ h_eq
        have hreal_c₀ : realPath (k := ℤ) c₀'.1.2 = realPath (k := ℤ) (pb₀.comp r₀) := by
          have hc₀_val : c₀'.1 = ⟨wc₀, pc₀⟩ := rfl
          rw [hc₀_val, hr₀_eq]
        have hproj_val :
            (rootedProj (R := ℤ) (⟨wb₀, pb₀⟩ : RootedPath V r)).1 =
              realPath pb₀ * ghostPath pb₀ :=
          val_rootedProj _
        rw [hghost_eq, hreal_c₀, hproj_val]
        have hprod : ghostPath (k := ℤ) (pφ.comp r₀) * (realPath pb₀ * ghostPath pb₀) *
            realPath (pb₀.comp r₀) =
            (ghostPath (k := ℤ) (pφ.comp r₀) * realPath pb₀) * realPath r₀ := by
          calc
            ghostPath (k := ℤ) (pφ.comp r₀) * (realPath pb₀ * ghostPath pb₀) *
                realPath (pb₀.comp r₀)
              = (ghostPath (k := ℤ) (pφ.comp r₀) * realPath pb₀) *
                  (ghostPath pb₀ * realPath (pb₀.comp r₀)) := by simp only [mul_assoc]
            _ = (ghostPath (k := ℤ) (pφ.comp r₀) * realPath pb₀) * realPath r₀ := by
                  rw [ghostPath_mul_realPath_comp]
        rw [hprod]
        rcases ghostPath_mul_realPath_trichotomy (k := ℤ) (pφ.comp r₀) pb₀ with
          ⟨t, ht_eq⟩ | ⟨t, ht_eq⟩ | h0
        · rw [ht_eq, ghostPath_mul_realPath_comp, ← realPath_comp]
          have : 0 < (t.comp r₀).length := by
            have hlen := hlenC ⟨wc₀, pc₀⟩ hc₀C
            rw [RootedPath.length_mk, hφb, RootedPath.length_mk,
              RootedPath.length_mk, hr₀_eq] at hlen
            rw [Quiver.Path.length_comp] at hlen ⊢
            omega
          have hmem := realPath_mem_unweightedGrading (k := ℤ) (t.comp r₀)
          have hd : ((t.comp r₀).length : ℤ) ≠ 0 := by omega
          rw [DirectSum.decompose_of_mem_ne _ hmem hd]
        · rw [ht_eq, ghostPath_comp_mul_realPath]
          rcases ghostPath_mul_realPath_trichotomy (k := ℤ) t r₀ with
            ⟨u, hu⟩ | ⟨u, hu⟩ | h0'
          · by_cases hu0 : u.length = 0
            · exfalso
              obtain rfl := Quiver.Path.eq_nil_of_length_zero u hu0
              rw [Quiver.Path.comp_nil] at hu
              subst hu
              have h_eq : φ.applyBasis ⟨⟨wb₀, pb₀⟩, hb₀B⟩ = ⟨wb₀, pb₀⟩ := by
                rw [hφb]
                exact Sigma.ext rfl (heq_of_eq (Quiver.Path.comp_inj_left.1 ht_eq))
              exact hne_φ h_eq
            · rw [hu, ghostPath_mul_realPath_comp]
              have hmem := realPath_mem_unweightedGrading (k := ℤ) u
              have hd : (u.length : ℤ) ≠ 0 := by omega
              rw [DirectSum.decompose_of_mem_ne _ hmem hd]
          · by_cases hu0 : u.length = 0
            · exfalso
              obtain rfl := Quiver.Path.eq_nil_of_length_zero u hu0
              rw [Quiver.Path.comp_nil] at hu
              subst hu
              have h_eq : φ.applyBasis ⟨⟨wb₀, pb₀⟩, hb₀B⟩ = ⟨wb₀, pb₀⟩ := by
                rw [hφb]
                exact Sigma.ext rfl (heq_of_eq (Quiver.Path.comp_inj_left.1 ht_eq))
              exact hne_φ h_eq
            · rw [hu, ghostPath_comp_mul_realPath]
              have hmem := ghostPath_mem_unweightedGrading (R := ℤ) u
              have hd : -(u.length : ℤ) ≠ 0 := by omega
              rw [DirectSum.decompose_of_mem_ne _ hmem hd]
          · rw [h0', DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
        · rw [h0, zero_mul, DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
      have hpos_span : y_pos ∈ Submodule.span ℤ
          (Set.range fun x : Σ b : C.paths, Quiver.Path r b.1.terminus =>
            rootedPathPair (R := ℤ) x.1.1 x.2) := by
        rw [hy_pos_c]
        exact mem_span_rootedPathPair_left_of_refines_int c_pos.support c_pos
          (fun z => z.1) (fun z => z.2) C
          (fun z hz => by
            obtain ⟨c, hc, hzc⟩ := hC₀ z.1
              (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)))
            obtain ⟨c', hc', hcc'⟩ := hC₀C c hc
            exact ⟨c', hc', hzc.trans hcc'⟩)
      have hneg_span : y_neg ∈ Submodule.span ℤ
          (Set.range fun x : Σ b : C.paths, Quiver.Path r b.1.terminus =>
            rootedPathPair (R := ℤ) x.1.1 x.2) := by
        rw [hy_neg_c]
        exact mem_span_rootedPathPair_left_of_refines_int c_neg.support c_neg
          (fun z => z.1) (fun z => z.2) C
          (fun z hz => by
            obtain ⟨c, hc, hzc⟩ := hC₀ z.1
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))
            obtain ⟨c', hc', hcc'⟩ := hC₀C c hc
            exact ⟨c', hc', hzc.trans hcc'⟩)
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hpos_span hneg_span
      obtain ⟨d_pos, hd_pos⟩ := hpos_span
      obtain ⟨d_neg, hd_neg⟩ := hneg_span
      let z₀ : Σ c : C.paths, Quiver.Path r c.1.terminus := ⟨c₀', c₀'.1.2⟩
      let S_z : Finset (Σ c : C.paths, Quiver.Path r c.1.terminus) :=
        d_pos.support ∪ d_neg.support ∪ {z₀}
      have hy_pos_eq : y_pos = ∑ z ∈ S_z, d_pos z • rootedPathPair (R := ℤ) z.1.1 z.2 := by
        rw [← hd_pos, Finsupp.sum]
        refine Finset.sum_subset (Finset.subset_union_left.trans Finset.subset_union_left)
          fun z _ hz => ?_
        rw [Finsupp.notMem_support_iff.1 hz, zero_smul]
      have hy_neg_eq : y_neg = ∑ z ∈ S_z, d_neg z • rootedPathPair (R := ℤ) z.1.1 z.2 := by
        rw [← hd_neg, Finsupp.sum]
        refine Finset.sum_subset (Finset.subset_union_right.trans Finset.subset_union_left)
          fun z _ hz => ?_
        rw [Finsupp.notMem_support_iff.1 hz, zero_smul]
      have hdec_sum : ∀ (s : Finset (Σ c : C.paths, Quiver.Path r c.1.terminus))
          (f : (Σ c : C.paths, Quiver.Path r c.1.terminus) →
            Quiver.RowFiniteLeavittPathAlgebra ℤ V),
          (DirectSum.decompose (unweightedGrading ℤ V) (∑ i ∈ s, f i) 0 :
            Quiver.RowFiniteLeavittPathAlgebra ℤ V) =
          ∑ i ∈ s, (DirectSum.decompose (unweightedGrading ℤ V) (f i) 0 :
            Quiver.RowFiniteLeavittPathAlgebra ℤ V) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty, DirectSum.decompose_zero, DirectSum.zero_apply,
            ZeroMemClass.coe_zero]
        | @insert a s' ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.decompose_add,
            DirectSum.add_apply, Submodule.coe_add, ih]
      -- Project y_pos + y_neg = rootedProj b₀.1 at c₀' to get d_pos z₀ + d_neg z₀ = 1
      have hsum_coeff : d_pos z₀ + d_neg z₀ = 1 := by
        have hproj1 := congrArg (fun a : RootedLeavittPathAlgebra ℤ V r =>
          (DirectSum.decompose (unweightedGrading ℤ V)
            (ghostPath (k := ℤ) c₀'.1.2 * a.1 * realPath c₀'.1.2) 0 :
            Quiver.RowFiniteLeavittPathAlgebra ℤ V)) hy_sum
        have h_eq1 : (DirectSum.decompose (unweightedGrading ℤ V)
            (ghostPath (k := ℤ) c₀'.1.2 * (rootedProj (R := ℤ) b₀.1).1 * realPath c₀'.1.2) 0 :
            Quiver.RowFiniteLeavittPathAlgebra ℤ V) =
            (1 : ℤ) • vertex (k := ℤ) c₀'.1.terminus := by
          have heq_calc : ghostPath (k := ℤ) c₀'.1.2 * (rootedProj (R := ℤ) b₀.1).1 *
              realPath c₀'.1.2 = vertex (k := ℤ) c₀'.1.terminus := by
            dsimp only [c₀']
            rcases b₀ with ⟨⟨wb₀, pb₀⟩, hb₀B⟩
            rcases c₀ with ⟨wc₀, pc₀⟩
            obtain ⟨s₀, hs₀⟩ := (IsPrefix.mk_iff pb₀ pc₀).1 hb₀c₀
            have hproj_val :
                (rootedProj (R := ℤ) (⟨wb₀, pb₀⟩ : RootedPath V r)).1 =
                  realPath pb₀ * ghostPath pb₀ :=
              val_rootedProj _
            change ghostPath (k := ℤ) pc₀ *
                (rootedProj (R := ℤ) (⟨wb₀, pb₀⟩ : RootedPath V r)).1 * realPath pc₀ =
              vertex (k := ℤ) (RootedPath.terminus ⟨wc₀, pc₀⟩)
            rw [hs₀, hproj_val, RootedPath.terminus_mk, ← mul_assoc (ghostPath (pb₀.comp s₀)),
              ghostPath_comp_mul_realPath, mul_assoc (ghostPath s₀),
              ghostPath_mul_realPath_comp, ghostPath_mul_realPath_self]
          rw [heq_calc, one_smul,
            DirectSum.decompose_of_mem_same _ (vertex_mem_unweightedGrading _)]
        have h_eq2 : (DirectSum.decompose (unweightedGrading ℤ V)
            (ghostPath (k := ℤ) c₀'.1.2 * (y_pos + y_neg).1 * realPath c₀'.1.2) 0 :
            Quiver.RowFiniteLeavittPathAlgebra ℤ V) =
            (d_pos z₀ + d_neg z₀) • vertex (k := ℤ) c₀'.1.terminus := by
          rw [hy_pos_eq, hy_neg_eq, ← Finset.sum_add_distrib, RootedLeavittPathAlgebra.val_sum,
            Finset.mul_sum, Finset.sum_mul, hdec_sum]
          rw [Finset.sum_eq_single z₀]
          · have hz₀_prod : ghostPath (k := ℤ) c₀'.1.2 *
                ((d_pos z₀ + d_neg z₀) • rootedPathPair (R := ℤ) z₀.1.1 z₀.2).1 *
                realPath c₀'.1.2 =
                (d_pos z₀ + d_neg z₀) • vertex (k := ℤ) c₀'.1.terminus := by
              have aux : ∀ (c : RootedPath V r) (q : Quiver.Path r c.terminus) (k : ℤ),
                  q = c.path →
                  ghostPath (k := ℤ) c.2 * (k • rootedPathPair (R := ℤ) c q).1 *
                    realPath c.2 = k • vertex (k := ℤ) c.terminus := by
                intro c q k hq
                subst hq
                rw [val_zsmul, val_rootedPathPair, mul_smul_comm, smul_mul_assoc]
                rcases c with ⟨wc, pc⟩
                change k • (ghostPath (k := ℤ) pc * (realPath pc * ghostPath pc) *
                    realPath pc) = k • vertex (k := ℤ) wc
                rw [← mul_assoc (ghostPath pc), ghostPath_mul_realPath_self,
                  vertex_mul_ghostPath, ghostPath_mul_realPath_self]
              exact aux c₀'.1 z₀.2 (d_pos z₀ + d_neg z₀) rfl
            rw [← add_smul, hz₀_prod, deg0_zsmul,
              DirectSum.decompose_of_mem_same _ (vertex_mem_unweightedGrading _)]
          · intro z _ hne
            rw [← add_smul, val_zsmul, val_rootedPathPair,
              mul_smul_comm, smul_mul_assoc, ← mul_assoc (ghostPath c₀'.1.2)]
            by_cases hc_eq : z.1 = c₀'
            · have hp_ne : (⟨z.1.1.terminus, z.2⟩ : RootedPath V r) ≠ c₀'.1 := by
                intro h
                apply hne
                rcases z with ⟨zc, zp⟩
                dsimp only at hc_eq
                subst hc_eq
                have hq : zp = c₀'.1.2 := eq_of_heq (Sigma.ext_iff.1 h).2
                subst hq
                rfl
              have heq_sub : z.1.1 = c₀'.1 := congrArg Subtype.val hc_eq
              have h_v : ghostPath (k := ℤ) c₀'.1.2 * realPath z.1.1.2 =
                  vertex (k := ℤ) c₀'.1.terminus := by
                rw [heq_sub, ghostPath_mul_realPath_self, RootedPath.terminus_def]
              rw [h_v, deg0_zsmul,
                deg0_vertex_mul_ghostPath_mul_realPath_of_ne z.1.1 c₀'.1 heq_sub z.2 hp_ne,
                smul_zero]
            · have h0 : ghostPath (k := ℤ) c₀'.1.2 * realPath z.1.1.2 = 0 :=
                ghostPath_mul_realPath_of_basis_ne C c₀'.2 z.1.2
                  (fun h => hc_eq (Subtype.ext h.symm))
              rw [h0, zero_mul, zero_mul, smul_zero, DirectSum.decompose_zero,
                DirectSum.zero_apply, ZeroMemClass.coe_zero]
          · intro hnot
            exact False.elim (hnot (Finset.mem_union_right _ (Finset.mem_singleton_self z₀)))
        rw [h_eq1, h_eq2] at hproj1
        have hdiff : ((1 : ℤ) - (d_pos z₀ + d_neg z₀)) • vertex (k := ℤ) c₀'.1.terminus = 0 := by
          rw [sub_smul, hproj1, sub_self]
        rw [zsmul_vertex_eq_zero_iff, sub_eq_zero] at hdiff
        exact hdiff.symm
      -- Project y_pos + y_neg = x * y_pos - x * y_neg along φ(c₀') and c₀'
      have h_orth_φ : ∀ c : C.paths,
          ghostPath (k := ℤ) (φ.applyPath (hC_sub_B c₀'.2)).2 *
            realPath (φ.applyPath (hC_sub_B c.2)).2 =
          if c = c₀' then vertex (k := ℤ) c₀'.1.terminus else 0 := by
        intro c
        by_cases hcc : c = c₀'
        · subst hcc
          rw [ite_eq_left rfl, ghostPath_mul_realPath_self]
          exact congrArg vertex (φ.terminus_applyPath (hC_sub_B c₀'.2))
        · rw [ite_eq_right hcc]
          let b₁ : B.paths := ⟨B.prefixOf (hC_sub_B c₀'.2), B.prefixOf_mem (hC_sub_B c₀'.2)⟩
          let b₂ : B.paths := ⟨B.prefixOf (hC_sub_B c.2), B.prefixOf_mem (hC_sub_B c.2)⟩
          obtain ⟨r₁, hr₁⟩ := (B.prefixOf_le (hC_sub_B c₀'.2)).exists_append
          obtain ⟨r₂, hr₂⟩ := (B.prefixOf_le (hC_sub_B c.2)).exists_append
          by_cases hb12 : b₁ = b₂
          · have h0 : ghostPath (k := ℤ) c₀'.1.2 * realPath c.1.2 = 0 :=
              ghostPath_mul_realPath_of_basis_ne C c₀'.2 c.2 (fun h => hcc (Subtype.ext h.symm))
            exact ghostPath_applyPath_mul_realPath_of_same_prefix φ b₁ b₂ hb12
              (hC_sub_B c₀'.2) (hC_sub_B c.2) r₁ hr₁ r₂ hr₂ h0
          · rcases hφ1 : φ.applyBasis b₁ with ⟨wφ₁, pφ₁⟩
            have ht1 : wφ₁ = b₁.1.terminus := by
              rw [← φ.terminus_applyBasis b₁, hφ1, RootedPath.terminus_mk]
            subst ht1
            rw [applyPath_eq_append φ b₁ hφ1 rfl r₁ hr₁ (hC_sub_B c₀'.2)]
            rcases hφ2 : φ.applyBasis b₂ with ⟨wφ₂, pφ₂⟩
            have ht2 : wφ₂ = b₂.1.terminus := by
              rw [← φ.terminus_applyBasis b₂, hφ2, RootedPath.terminus_mk]
            subst ht2
            rw [applyPath_eq_append φ b₂ hφ2 rfl r₂ hr₂ (hC_sub_B c.2)]
            have hφ_ne : φ.applyBasis b₁ ≠ φ.applyBasis b₂ := fun h =>
              hb12 (φ.bij.injective (Subtype.ext h))
            have h0 : ghostPath (k := ℤ) pφ₁ * realPath pφ₂ = 0 := by
              have h0' := ghostPath_mul_realPath_of_basis_ne (R := ℤ) φ.codBasis
                (φ.applyBasis_mem b₁) (φ.applyBasis_mem b₂) hφ_ne
              rw [hφ1, hφ2] at h0'
              exact h0'
            rw [RootedPath.append_mk, RootedPath.append_mk]
            dsimp only
            rw [ghostPath_comp, realPath_comp,
              ← mul_assoc (ghostPath _ * ghostPath pφ₁),
              mul_assoc (ghostPath _) (ghostPath pφ₁) (realPath pφ₂), h0, mul_zero, zero_mul]
      have h_x_action : ∀ (a : (Σ c : C.paths, Quiver.Path r c.1.terminus) → ℤ),
          (DirectSum.decompose (unweightedGrading ℤ V)
            (ghostPath (k := ℤ) (φ.applyPath (hC_sub_B c₀'.2)).2 *
              ((x : RootedLeavittPathAlgebra ℤ V r) *
                (∑ z ∈ S_z, a z • rootedPathPair (R := ℤ) z.1.1 z.2)).1 *
              realPath c₀'.1.2) 0 : Quiver.RowFiniteLeavittPathAlgebra ℤ V) =
          ((κ b₀).1 * a z₀) • vertex (k := ℤ) c₀'.1.terminus := by
        intro a
        rw [RootedLeavittPathAlgebra.val_mul, RootedLeavittPathAlgebra.val_sum,
          Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, hdec_sum]
        rw [Finset.sum_eq_single z₀]
        · rw [val_zsmul, mul_smul_comm, mul_smul_comm, smul_mul_assoc]
          have hxz₀ : (x : RootedLeavittPathAlgebra ℤ V r).1 *
              (rootedPathPair (R := ℤ) z₀.1.1 z₀.2).1 =
              (κ b₀).1 • (realPath (k := ℤ) (φ.applyPath (hC_sub_B c₀'.2)).2 *
                ghostPath z₀.2) := by
            rw [hx, RootedLeavittPathAlgebra.val_sum, Finset.sum_mul, Finset.sum_eq_single b₀]
            · obtain ⟨r₀, hr₀⟩ := hb₀c₀.exists_append
              exact smul_applyBasis_mul_rootedPathPair_of_prefix φ (κ b₀).1 b₀
                (hC_sub_B c₀'.2) r₀ hr₀ z₀.2
            · intro b _ hne
              obtain ⟨r₀, hr₀⟩ := hb₀c₀.exists_append
              exact smul_applyBasis_mul_rootedPathPair_of_ne φ (κ b).1 b₀ b hne r₀ hr₀ z₀.2
            · intro hnot; exact False.elim (hnot (Finset.mem_univ b₀))
          have hz₀_self : ghostPath (k := ℤ) z₀.2 * realPath c₀'.1.2 =
              vertex (k := ℤ) c₀'.1.terminus := by
            dsimp only [z₀]
            exact ghostPath_mul_realPath_self c₀'.1.2
          rw [hxz₀, mul_smul_comm, smul_mul_assoc, smul_smul,
            ← mul_assoc (ghostPath (φ.applyPath (hC_sub_B c₀'.2)).2),
            h_orth_φ c₀', ite_eq_left rfl, vertex_mul_ghostPath, hz₀_self,
            deg0_zsmul, DirectSum.decompose_of_mem_same _ (vertex_mem_unweightedGrading _),
            mul_comm (a z₀) (κ b₀).1]
        · intro z _ hne
          rw [val_zsmul, mul_smul_comm, mul_smul_comm, smul_mul_assoc]
          let b_z : B.paths := ⟨B.prefixOf (hC_sub_B z.1.2), B.prefixOf_mem (hC_sub_B z.1.2)⟩
          obtain ⟨r_z, hr_z⟩ := (B.prefixOf_le (hC_sub_B z.1.2)).exists_append
          have hxz : (x : RootedLeavittPathAlgebra ℤ V r).1 *
              (rootedPathPair (R := ℤ) z.1.1 z.2).1 =
              (κ b_z).1 • (realPath (k := ℤ) (φ.applyPath (hC_sub_B z.1.2)).2 *
                ghostPath z.2) := by
            rw [hx, RootedLeavittPathAlgebra.val_sum, Finset.sum_mul, Finset.sum_eq_single b_z]
            · exact smul_applyBasis_mul_rootedPathPair_of_prefix φ (κ b_z).1 b_z
                (hC_sub_B z.1.2) r_z hr_z z.2
            · intro b _ hne_b
              exact smul_applyBasis_mul_rootedPathPair_of_ne φ (κ b).1 b_z b hne_b r_z hr_z z.2
            · intro hnot; exact False.elim (hnot (Finset.mem_univ b_z))
          rw [hxz, mul_smul_comm, smul_mul_assoc,
            ← mul_assoc (ghostPath (φ.applyPath (hC_sub_B c₀'.2)).2), h_orth_φ z.1]
          by_cases hzc : z.1 = c₀'
          · have hp_ne : (⟨z.1.1.terminus, z.2⟩ : RootedPath V r) ≠ c₀'.1 := by
              intro h
              apply hne
              rcases z with ⟨zc, zp⟩
              dsimp only at hzc
              subst hzc
              have hq : zp = c₀'.1.2 := eq_of_heq (Sigma.ext_iff.1 h).2
              subst hq
              rfl
            rw [ite_eq_left hzc, deg0_zsmul, deg0_zsmul,
              deg0_vertex_mul_ghostPath_mul_realPath_of_ne z.1.1 c₀'.1
                (congrArg Subtype.val hzc) z.2 hp_ne,
              smul_zero, smul_zero]
          · rw [ite_eq_right hzc, zero_mul, zero_mul, smul_zero, smul_zero,
              DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
        · intro hnot
          exact False.elim (hnot (Finset.mem_union_right _ (Finset.mem_singleton_self z₀)))
      have h_pos_deg0 :
          (DirectSum.decompose (unweightedGrading ℤ V)
            (ghostPath (k := ℤ) (φ.applyPath (hC_sub_B c₀'.2)).2 * y_pos.1 *
              realPath c₀'.1.2) 0 : Quiver.RowFiniteLeavittPathAlgebra ℤ V) =
          ((κ b₀).1 * d_pos z₀) • vertex (k := ℤ) c₀'.1.terminus := by
        have h1 := congrArg (fun a : RootedLeavittPathAlgebra ℤ V r =>
          (DirectSum.decompose (unweightedGrading ℤ V)
            (ghostPath (k := ℤ) (φ.applyPath (hC_sub_B c₀'.2)).2 * a.1 *
              realPath c₀'.1.2) 0 : Quiver.RowFiniteLeavittPathAlgebra ℤ V)) hy_pos
        rw [← h1]
        have h2 := h_x_action d_pos
        rw [← hy_pos_eq] at h2
        exact h2
      have h_neg_deg0 :
          (DirectSum.decompose (unweightedGrading ℤ V)
            (ghostPath (k := ℤ) (φ.applyPath (hC_sub_B c₀'.2)).2 * y_neg.1 *
              realPath c₀'.1.2) 0 : Quiver.RowFiniteLeavittPathAlgebra ℤ V) =
          -((κ b₀).1 * d_neg z₀) • vertex (k := ℤ) c₀'.1.terminus := by
        have h1 := congrArg (fun a : RootedLeavittPathAlgebra ℤ V r =>
          (DirectSum.decompose (unweightedGrading ℤ V)
            (ghostPath (k := ℤ) (φ.applyPath (hC_sub_B c₀'.2)).2 * a.1 *
              realPath c₀'.1.2) 0 : Quiver.RowFiniteLeavittPathAlgebra ℤ V)) hy_neg
        have h2 := h_x_action d_neg
        rw [← hy_neg_eq] at h2
        have hneg_dec : ∀ u : Quiver.RowFiniteLeavittPathAlgebra ℤ V,
            (DirectSum.decompose (unweightedGrading ℤ V) (-u) 0 :
              Quiver.RowFiniteLeavittPathAlgebra ℤ V) =
            -(DirectSum.decompose (unweightedGrading ℤ V) u 0 :
              Quiver.RowFiniteLeavittPathAlgebra ℤ V) := by
          intro u
          refine eq_neg_of_add_eq_zero_left ?_
          rw [← Submodule.coe_add, ← DirectSum.add_apply, ← DirectSum.decompose_add,
            neg_add_cancel, DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
        rw [h2, RootedLeavittPathAlgebra.val_neg, mul_neg, neg_mul, hneg_dec] at h1
        rw [neg_smul]
        exact neg_eq_iff_eq_neg.1 h1.symm
      have h_total :
          ((κ b₀).1 * d_pos z₀ - (κ b₀).1 * d_neg z₀) • vertex (k := ℤ) c₀'.1.terminus = 0 := by
        calc
          ((κ b₀).1 * d_pos z₀ - (κ b₀).1 * d_neg z₀) • vertex (k := ℤ) c₀'.1.terminus
            = ((κ b₀).1 * d_pos z₀) • vertex (k := ℤ) c₀'.1.terminus +
                (-((κ b₀).1 * d_neg z₀) • vertex (k := ℤ) c₀'.1.terminus) := by
                rw [sub_eq_add_neg, add_smul, neg_smul]
          _ = (DirectSum.decompose (unweightedGrading ℤ V)
                (ghostPath (k := ℤ) (φ.applyPath (hC_sub_B c₀'.2)).2 * (y_pos + y_neg).1 *
                  realPath c₀'.1.2) 0 : Quiver.RowFiniteLeavittPathAlgebra ℤ V) := by
                rw [← h_pos_deg0, ← h_neg_deg0, RootedLeavittPathAlgebra.val_add, mul_add, add_mul,
                  DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
          _ = 0 := by rw [← hy_sum, hRHS_deg0]
      rw [zsmul_vertex_eq_zero_iff] at h_total
      rcases Set.mem_insert_iff.1 (κ b₀).2 with hk1 | hk1
      · rw [hk1, one_mul] at h_total
        omega
      · rw [Set.mem_singleton_iff] at hk1
        rw [hk1, neg_one_mul] at h_total
        omega
    rw [mem_diagonalUnitarySubgroup_iff, isDiagonalUnitary_iff]
    refine ⟨B, κ, ?_⟩
    rw [hx]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    exact rootedPathPair_eq_rootedProj_of_applyBasis_eq φ b (hfix b)
  · rw [mem_diagonalUnitarySubgroup_iff, isDiagonalUnitary_iff]
    rintro ⟨B, κ, hx⟩
    refine ⟨?_, fun y => ?_⟩
    · rw [hx, star_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [star_zsmul, star_rootedProj]
    · have hy_mem : y.1 ∈ (rootedLeavittSubalgebra ℤ V r).toSubmodule := y.2
      rw [← rootedLeavittSubalgebra_eq_span, Finsupp.mem_span_range_iff_exists_finsupp] at hy_mem
      obtain ⟨c₀, hc₀⟩ := hy_mem
      have hy_c₀ : y = ∑ z ∈ c₀.support, c₀ z • rootedPathPair (R := ℤ) z.1 z.2 := by
        apply Subtype.ext
        rw [← hc₀, Finsupp.sum, RootedLeavittPathAlgebra.val_sum]
        exact Finset.sum_congr rfl fun _ _ => (val_zsmul _ _).symm
      let S₀ : Finset (RootedPath V r) := B.paths ∪ c₀.support.image (fun z => z.1)
      obtain ⟨C, hC⟩ := MaximalBasis.exists_refining S₀
      have hBC : ∀ b ∈ B.paths, ∃ c ∈ C.paths, b ≼ₚ c := fun b hb =>
        hC b (Finset.mem_union_left _ hb)
      have hy_span : y ∈ Submodule.span ℤ
          (Set.range fun x : Σ b : C.paths, Quiver.Path r b.1.terminus =>
            rootedPathPair (R := ℤ) x.1.1 x.2) := by
        rw [hy_c₀]
        exact mem_span_rootedPathPair_left_of_refines_int c₀.support c₀
          (fun z => z.1) (fun z => z.2) C
          (fun z hz => hC z.1 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)))
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy_span
      obtain ⟨c₁, hc₁⟩ := hy_span
      have hC_sub_B : (C.paths : Set (RootedPath V r)) ⊆
          generatedSubspace (B.paths : Set (RootedPath V r)) :=
        HigmanThompsonRep.subset_generatedSubspace_of_refines hBC
      let sgn : C.paths → ℤ := fun c =>
        (κ ⟨B.prefixOf (hC_sub_B c.2), B.prefixOf_mem (hC_sub_B c.2)⟩).1
      let y_pos : RootedLeavittPathAlgebra ℤ V r :=
        ∑ z ∈ c₁.support, if sgn z.1 = 1 then c₁ z • rootedPathPair (R := ℤ) z.1.1 z.2 else 0
      let y_neg : RootedLeavittPathAlgebra ℤ V r :=
        ∑ z ∈ c₁.support, if sgn z.1 = -1 then c₁ z • rootedPathPair (R := ℤ) z.1.1 z.2 else 0
      have hx_pair : ∀ (c : C.paths) (p : Quiver.Path r c.1.terminus),
          (x : RootedLeavittPathAlgebra ℤ V r) * rootedPathPair (R := ℤ) c.1 p =
          sgn c • rootedPathPair (R := ℤ) c.1 p := by
        intro c p
        let b₀ : B.paths := ⟨B.prefixOf (hC_sub_B c.2), B.prefixOf_mem (hC_sub_B c.2)⟩
        have hpre : b₀.1 ≼ₚ c.1 := B.prefixOf_le (hC_sub_B c.2)
        apply Subtype.ext
        rw [RootedLeavittPathAlgebra.val_mul, hx, RootedLeavittPathAlgebra.val_sum,
          Finset.sum_mul, Finset.sum_eq_single b₀]
        · rw [val_zsmul, val_rootedProj, val_rootedPathPair,
            val_zsmul, val_rootedPathPair, smul_mul_assoc]
          congr 1
          have haux : ∀ (wb wc : V) (pb : Quiver.Path r wb) (pc : Quiver.Path r wc)
              (p' : Quiver.Path r wc),
              (⟨wb, pb⟩ : RootedPath V r) ≼ₚ ⟨wc, pc⟩ →
              realPath (k := ℤ) pb * ghostPath pb * (realPath pc * ghostPath p') =
                realPath pc * ghostPath p' := by
            intro wb wc pb pc p' hp'
            obtain ⟨s, rfl⟩ := (IsPrefix.mk_iff pb pc).1 hp'
            rw [mul_assoc (realPath pb), ← mul_assoc (ghostPath pb),
              ghostPath_mul_realPath_comp, ← mul_assoc (realPath pb), realPath_comp]
          exact haux b₀.1.1 c.1.1 b₀.1.2 c.1.2 p hpre
        · intro b _ hne
          rw [val_zsmul, val_rootedProj, val_rootedPathPair,
            smul_mul_assoc, mul_assoc (realPath b.1.2), ← mul_assoc (ghostPath b.1.2)]
          have h0 : ghostPath (k := ℤ) b.1.2 * realPath c.1.2 = 0 := by
            rcases b with ⟨⟨wb, pb⟩, hbB⟩
            rcases c with ⟨⟨wc, pc⟩, hcC⟩
            rcases ghostPath_mul_realPath_trichotomy (k := ℤ) pb pc with ⟨t, ht⟩ | ⟨t, ht⟩ | h0
            · exfalso
              have hbc : (⟨wb, pb⟩ : RootedPath V r) ≼ₚ ⟨wc, pc⟩ :=
                (IsPrefix.mk_iff pb pc).2 ⟨t, ht⟩
              exact hne (Subtype.ext (B.prefixOf_unique (hC_sub_B hcC) hbB hbc))
            · exfalso
              have hcb : (⟨wc, pc⟩ : RootedPath V r) ≼ₚ ⟨wb, pb⟩ :=
                (IsPrefix.mk_iff pc pb).2 ⟨t, ht⟩
              have hb₀_le := B.prefixOf_le (hC_sub_B hcC)
              have hb_eq := B.independent.eq_of_le (B.prefixOf_mem (hC_sub_B hcC)) hbB
                (hb₀_le.trans hcb)
              exact hne (Subtype.ext hb_eq.symm)
            · exact h0
          rw [h0, zero_mul, mul_zero, smul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ b₀))
      refine ⟨y_pos, y_neg, ?_, ?_, ?_⟩
      · rw [← hc₁, Finsupp.sum]
        dsimp only [y_pos, y_neg]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        rcases (κ ⟨B.prefixOf (hC_sub_B z.1.2), B.prefixOf_mem (hC_sub_B z.1.2)⟩).2 with h1 | h1
        · have hsgn : sgn z.1 = 1 := h1
          rw [ite_eq_left hsgn, ite_eq_right (by rw [hsgn]; decide), add_zero]
        · have hsgn : sgn z.1 = -1 := h1
          rw [ite_eq_right (by rw [hsgn]; decide), ite_eq_left hsgn, zero_add]
      · dsimp only [y_pos]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs with hs1
        · rw [mul_smul_comm, hx_pair, hs1, one_smul]
        · rw [mul_zero]
      · dsimp only [y_neg]
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs with hs1
        · rw [mul_smul_comm, hx_pair, hs1, neg_one_smul, smul_neg]
        · rw [mul_zero, neg_zero]

/-- **Theorem 1 (`ch4-thm2`)**: For any sinkless rooted graphs `(G, r)` and `(H, s)`, if
`Φ : L_ℤ(G, r) ≃⋆ₐ[ℤ] L_ℤ(H, s)` is a `*`-algebra isomorphism, then
`HT(T(G, r)) ≃* HT(T(H, s))`. -/
noncomputable def htMulEquivOfStarAlgEquiv
    {W : Type u'} [Quiver.{v'} W] {s : W}
    [∀ v : V, Finite (Σ u : V, v ⟶ u)] [∀ v : V, Nonempty (Σ u : V, v ⟶ u)]
    [∀ w : W, Finite (Σ u : W, w ⟶ u)] [∀ w : W, Nonempty (Σ u : W, w ⟶ u)]
    (Φ : RootedLeavittPathAlgebra ℤ V r ≃⋆ₐ[ℤ] RootedLeavittPathAlgebra ℤ W s) :
    HigmanThompsonGroup V r ≃* HigmanThompsonGroup W s := by
  let uEquiv : unitary (RootedLeavittPathAlgebra ℤ V r) ≃*
      unitary (RootedLeavittPathAlgebra ℤ W s) :=
    { toFun := fun x => ⟨Φ x.1, Unitary.mem_iff.2
        ⟨by rw [← map_star, ← map_mul, (Unitary.mem_iff.1 x.2).1, map_one],
         by rw [← map_star, ← map_mul, (Unitary.mem_iff.1 x.2).2, map_one]⟩⟩
      invFun := fun y => ⟨Φ.symm y.1, Unitary.mem_iff.2
        ⟨by rw [← map_star, ← map_mul, (Unitary.mem_iff.1 y.2).1, map_one],
         by rw [← map_star, ← map_mul, (Unitary.mem_iff.1 y.2).2, map_one]⟩⟩
      left_inv := fun x => Subtype.ext (Φ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (Φ.apply_symm_apply y.1)
      map_mul' := fun x₁ x₂ => Subtype.ext (map_mul Φ x₁.1 x₂.1) }
  have hmap : (diagonalUnitarySubgroup V r).map uEquiv.toMonoidHom =
      diagonalUnitarySubgroup W s := by
    ext y
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← mem_definableDiagonalUnitary_iff, mem_definableDiagonalUnitary_set_iff] at hx ⊢
      rcases hx with ⟨hsym, hsplit⟩
      have huval : ((uEquiv x : unitary _) : RootedLeavittPathAlgebra ℤ W s) = Φ x.1 := rfl
      refine ⟨by rw [huval, ← map_star, hsym], fun z => ?_⟩
      obtain ⟨y_pos, y_neg, hy, hy_pos, hy_neg⟩ := hsplit (Φ.symm z)
      refine ⟨Φ y_pos, Φ y_neg, ?_, ?_, ?_⟩
      · rw [← map_add, ← hy, Φ.apply_symm_apply]
      · rw [huval, ← map_mul, hy_pos]
      · rw [huval, ← map_mul, hy_neg, map_neg]
    · intro hy
      refine ⟨uEquiv.symm y, ?_, uEquiv.apply_symm_apply y⟩
      rw [← mem_definableDiagonalUnitary_iff, mem_definableDiagonalUnitary_set_iff] at hy ⊢
      rcases hy with ⟨hsym, hsplit⟩
      have huval : ((uEquiv.symm y : unitary _) : RootedLeavittPathAlgebra ℤ V r) =
          Φ.symm y.1 := rfl
      refine ⟨by rw [huval, ← map_star, hsym], fun z => ?_⟩
      obtain ⟨y_pos, y_neg, hy', hy_pos, hy_neg⟩ := hsplit (Φ z)
      refine ⟨Φ.symm y_pos, Φ.symm y_neg, ?_, ?_, ?_⟩
      · rw [← map_add, ← hy', Φ.symm_apply_apply]
      · rw [huval, ← map_mul, hy_pos]
      · rw [huval, ← map_mul, hy_neg, map_neg]
  exact quotientDiagonalUnitaryMulEquiv.symm.trans
    ((QuotientGroup.congr (diagonalUnitarySubgroup V r) (diagonalUnitarySubgroup W s)
      uEquiv hmap).trans quotientDiagonalUnitaryMulEquiv)

end DefinableAndIsomorphism

end Papers.arxiv_2504_01363

