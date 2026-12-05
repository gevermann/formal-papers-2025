module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeraj Kumar Tomar, Fahed Zulfeqarr,
   M. C. Sharma, "Softly $\pi g\widehat{D}$-Normal Spaces", arXiv:2506.08431 (v1),
   https://arxiv.org/abs/2506.08431 (DOI: 10.5281/zenodo.15551191). Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08431.FiniteTopologies
public import Papers.arxiv_2506_08431.Maps

/-!
# Section 4 Map Examples and Strictness Witnesses (`arXiv:2506.08431v1`, Section 4)

Formalizes the finite-space strictness witnesses for all ten arrows of the Section 4 closed-map
implication diagram, `Example 4.2`, repaired `Example 4.3`, the `Definition 4.1` continuity,
$rc$-preserving, and softly $\pi g\widehat{D}$-irresolute benchmark witnesses, and the joint
non-vacuity witness for the repaired `Theorem 4.4` image preservation theorems from
Neeraj Kumar Tomar, Fahed Zulfeqarr, and M. C. Sharma, *Softly $\pi g\widehat{D}$-Normal Spaces*
(`arXiv:2506.08431v1`).

All declarations live strictly in `namespace Papers.«arxiv-2506.08431»` and use the decidable
`Finset` bridges from `Papers.«arxiv-2506.08431».FiniteTopologies`.

## Main declarations

- **Preorder relations**: `relFin3Disc`, `relFin3Edge01`, `relFin3Edge10`, `relFin3Sym01`,
  `relFin3Star0`, `relFin3Path021`, `relFin3Path102`, `relFin3Ord`, `relEx42Tau`, `relEx42Sigma`,
  `relFin3Sink2`, `relFin3Source2`.
- **Section 4 diagram strictness witnesses (10 theorems)**:
  `exists_almostClosedMap_not_closedMap`, `exists_almostDHatClosedMap_not_alphaClosedMap`,
  `exists_almostGDHatClosedMap_not_gAlphaClosedMap`,
  `exists_almostPiGDHatClosedMap_not_piGAlphaClosedMap`, `exists_alphaClosedMap_not_closedMap`,
  `exists_gAlphaClosedMap_not_alphaClosedMap`, `exists_piGAlphaClosedMap_not_gAlphaClosedMap`,
  `exists_almostDHatClosedMap_not_almostClosedMap`,
  `exists_almostGDHatClosedMap_not_almostDHatClosedMap`,
  `exists_almostPiGDHatClosedMap_not_almostGDHatClosedMap`.
- **Examples and benchmark witnesses**: `ex4_2_id_piGAlphaClosed_and_piGDHatClosed_not_piGClosed`,
  `ex4_3_repaired_almostPiGAlpha_and_almostPiGDHat_not_piGDHatClosed`,
  `def4_1_continuity_witnesses`, `thm4_4_repaired_witness`.

## Source notes

See `Papers/arxiv-2506.08431/README.md` and `Papers/arxiv-2506.08431/Errata.lean` for the
counterexamples to the printed `Example 4.3` and `Theorem 4.4`.
-/

public section

namespace Papers.arxiv_2506_08431

open Set TopologicalSpace

/-! ### Finite preorder relations (exposed so decidable `Finset` checks unfold cleanly) -/

/-- Preorder on `Fin 3` with discrete topology. -/
@[expose] def relFin3Disc : Fin 3 → Fin 3 → Bool := fun x y ↦ decide (x = y)

/-- Preorder on `Fin 3` with edge `(0, 1)` (opens `{∅, {1}, {2}, {0, 1}, {1, 2}, univ}`). -/
@[expose] def relFin3Edge01 : Fin 3 → Fin 3 → Bool := fun x y ↦ decide (x = y ∨ (x = 0 ∧ y = 1))

/-- Preorder on `Fin 3` with edge `(1, 0)`. -/
@[expose] def relFin3Edge10 : Fin 3 → Fin 3 → Bool := fun x y ↦ decide (x = y ∨ (x = 1 ∧ y = 0))

/-- Indiscrete block `{0, 1}` on `Fin 3`. -/
@[expose] def relFin3Sym01 : Fin 3 → Fin 3 → Bool :=
  fun x y ↦ decide (x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))

/-- Preorder on `Fin 3` with edges `(0, 1)` and `(0, 2)`. -/
@[expose] def relFin3Star0 : Fin 3 → Fin 3 → Bool :=
  fun x y ↦ decide (x = y ∨ (x = 0 ∧ (y = 1 ∨ y = 2)))

/-- Preorder on `Fin 3` with edges `(0, 2)` and `(2, 1)`. -/
@[expose] def relFin3Path021 : Fin 3 → Fin 3 → Bool :=
  fun x y ↦ decide (x = y ∨ (x = 0 ∧ (y = 1 ∨ y = 2)) ∨ (x = 2 ∧ y = 1))

/-- Preorder on `Fin 3` with edges `(0, 2)` and `(1, 0)`. -/
@[expose] def relFin3Path102 : Fin 3 → Fin 3 → Bool :=
  fun x y ↦ decide (x = y ∨ (x = 1 ∧ (y = 0 ∨ y = 2)) ∨ (x = 0 ∧ y = 2))

/-- Preorder on `Fin 3` for `0 ≤ 1 ≤ 2`. -/
@[expose] def relFin3Ord : Fin 3 → Fin 3 → Bool := fun x y ↦ decide (x ≤ y)

/-- Preorder on `Fin 4` with opens `{∅, {2}, {0, 1, 3}, univ}`. -/
@[expose] def relEx42Tau : Fin 4 → Fin 4 → Bool :=
  fun x y ↦ decide (x = y ∨ (x ≠ 2 ∧ y ≠ 2))

/-- Preorder on `Fin 4` with opens `{∅, {0}, {3}, {0, 3}, {2, 3}, {0, 2, 3}, univ}`. -/
@[expose] def relEx42Sigma : Fin 4 → Fin 4 → Bool :=
  fun x y ↦ decide (x = y ∨ (x = 1 ∧ (y = 0 ∨ y = 2 ∨ y = 3)) ∨ (x = 2 ∧ y = 3))

/-- Preorder on `Fin 3` with edges `(0, 2)` and `(1, 2)`. -/
@[expose] def relFin3Sink2 : Fin 3 → Fin 3 → Bool :=
  fun x y ↦ decide (x = y ∨ ((x = 0 ∨ x = 1) ∧ y = 2))

/-- Preorder on `Fin 3` with edges `(2, 0)` and `(2, 1)`. -/
@[expose] def relFin3Source2 : Fin 3 → Fin 3 → Bool :=
  fun x y ↦ decide (x = y ∨ (x = 2 ∧ (y = 0 ∨ y = 1)))

section Helpers

private lemma relFin3Disc_refl : ∀ x : Fin 3, relFin3Disc x x = true := by decide
private lemma relFin3Disc_trans :
    ∀ x y z : Fin 3, relFin3Disc x y = true → relFin3Disc y z = true →
      relFin3Disc x z = true := by decide
private lemma relFin3Edge01_refl : ∀ x : Fin 3, relFin3Edge01 x x = true := by decide
private lemma relFin3Edge01_trans :
    ∀ x y z : Fin 3, relFin3Edge01 x y = true → relFin3Edge01 y z = true →
      relFin3Edge01 x z = true := by decide
private lemma relFin3Edge10_refl : ∀ x : Fin 3, relFin3Edge10 x x = true := by decide
private lemma relFin3Edge10_trans :
    ∀ x y z : Fin 3, relFin3Edge10 x y = true → relFin3Edge10 y z = true →
      relFin3Edge10 x z = true := by decide
private lemma relFin3Sym01_refl : ∀ x : Fin 3, relFin3Sym01 x x = true := by decide
private lemma relFin3Sym01_trans :
    ∀ x y z : Fin 3, relFin3Sym01 x y = true → relFin3Sym01 y z = true →
      relFin3Sym01 x z = true := by decide
private lemma relFin3Star0_refl : ∀ x : Fin 3, relFin3Star0 x x = true := by decide
private lemma relFin3Star0_trans :
    ∀ x y z : Fin 3, relFin3Star0 x y = true → relFin3Star0 y z = true →
      relFin3Star0 x z = true := by decide
private lemma relFin3Path021_refl : ∀ x : Fin 3, relFin3Path021 x x = true := by decide
private lemma relFin3Path021_trans :
    ∀ x y z : Fin 3, relFin3Path021 x y = true → relFin3Path021 y z = true →
      relFin3Path021 x z = true := by decide
private lemma relFin3Path102_refl : ∀ x : Fin 3, relFin3Path102 x x = true := by decide
private lemma relFin3Path102_trans :
    ∀ x y z : Fin 3, relFin3Path102 x y = true → relFin3Path102 y z = true →
      relFin3Path102 x z = true := by decide
private lemma relFin3Ord_refl : ∀ x : Fin 3, relFin3Ord x x = true := by decide
private lemma relFin3Ord_trans :
    ∀ x y z : Fin 3, relFin3Ord x y = true → relFin3Ord y z = true →
      relFin3Ord x z = true := by decide
private lemma relEx42Tau_refl : ∀ x : Fin 4, relEx42Tau x x = true := by decide
private lemma relEx42Tau_trans :
    ∀ x y z : Fin 4, relEx42Tau x y = true → relEx42Tau y z = true →
      relEx42Tau x z = true := by decide
private lemma relEx42Sigma_refl : ∀ x : Fin 4, relEx42Sigma x x = true := by decide
private lemma relEx42Sigma_trans :
    ∀ x y z : Fin 4, relEx42Sigma x y = true → relEx42Sigma y z = true →
      relEx42Sigma x z = true := by decide
private lemma relFin3Sink2_refl : ∀ x : Fin 3, relFin3Sink2 x x = true := by decide
private lemma relFin3Sink2_trans :
    ∀ x y z : Fin 3, relFin3Sink2 x y = true → relFin3Sink2 y z = true →
      relFin3Sink2 x z = true := by decide
private lemma relFin3Source2_refl : ∀ x : Fin 3, relFin3Source2 x x = true := by decide
private lemma relFin3Source2_trans :
    ∀ x y z : Fin 3, relFin3Source2 x y = true → relFin3Source2 y z = true →
      relFin3Source2 x z = true := by decide

private lemma fin_id_map_of_eval {X : Type*} [Fintype X]
    {P1 P2 : Set X → Prop} {B1 B2 : Finset X → Bool}
    (hB1 : ∀ F : Finset X, B1 F = true ↔ P1 (F : Set X))
    (hB2 : ∀ F : Finset X, B2 F = true ↔ P2 (F : Set X))
    (heval : decide (∀ F : Finset X, B1 F = true → B2 F = true) = true) :
    ∀ F : Set X, P1 F → P2 (id '' F) := by
  classical
  intro F hF1
  have hmem : B2 F.toFinset = true :=
    of_decide_eq_true heval F.toFinset ((hB1 F.toFinset).mpr (by simpa using hF1))
  have hP2 : P2 (F.toFinset : Set X) := (hB2 F.toFinset).mp hmem
  simpa using hP2

private lemma fin_id_not_map_of_eval {X : Type*}
    {P1 P2 : Set X → Prop} {B1 B2 : Finset X → Bool}
    (hB1 : ∀ F : Finset X, B1 F = true ↔ P1 (F : Set X))
    (hB2 : ∀ F : Finset X, B2 F = true ↔ P2 (F : Set X))
    (F : Finset X) (h1 : B1 F = true) (h2 : B2 F = false) :
    ¬ (∀ S : Set X, P1 S → P2 (id '' S)) := by
  intro hmap
  have hP2 : P2 (F : Set X) := by simpa using hmap F ((hB1 F).mp h1)
  have htrue : B2 F = true := (hB2 F).mpr hP2
  rw [h2] at htrue
  exact Bool.false_ne_true htrue

end Helpers

/-! ### Section 4 diagram strictness witnesses (10 theorems) -/

section DiagramStrictness

/-- Strictness of `IsClosedMap → IsAlmostClosedMap`. -/
theorem exists_almostClosedMap_not_closedMap :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (f : X → Y),
      IsAlmostClosedMap f ∧ ¬ IsClosedMap f := by
  let τ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Edge01 x y = true)
  let σ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Edge10 x y = true)
  refine ⟨Fin 3, Fin 3, τ, σ, id, ?_, ?_⟩
  · exact (@isAlmostClosedMap_iff _ _ τ σ _).mpr <| fin_id_map_of_eval
      (isRegClosedB_eq_true_iff relFin3Edge01_refl relFin3Edge01_trans)
      (isClosedB_eq_true_iff (R := relFin3Edge10)) (by decide)
  · intro hcm
    exact fin_id_not_map_of_eval
      (isClosedB_eq_true_iff (R := relFin3Edge01))
      (isClosedB_eq_true_iff (R := relFin3Edge10))
      ({0, 2} : Finset (Fin 3)) (by decide) (by decide) (fun S hS ↦ hcm S hS)

/-- Strictness of `IsAlphaClosedMap → IsAlmostDHatClosedMap`. -/
theorem exists_almostDHatClosedMap_not_alphaClosedMap :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (f : X → Y),
      IsAlmostDHatClosedMap f ∧ ¬ IsAlphaClosedMap f := by
  let τ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Disc x y = true)
  let σ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Sym01 x y = true)
  refine ⟨Fin 3, Fin 3, τ, σ, id, ?_, ?_⟩
  · exact (@isAlmostDHatClosedMap_iff _ _ τ σ _).mpr <| fin_id_map_of_eval
      (isRegClosedB_eq_true_iff relFin3Disc_refl relFin3Disc_trans)
      (isDHatClosedB_eq_true_iff relFin3Sym01_refl relFin3Sym01_trans) (by decide)
  · exact fun hcm ↦ fin_id_not_map_of_eval
      (isClosedB_eq_true_iff (R := relFin3Disc))
      (isAlphaClosedB_eq_true_iff relFin3Sym01_refl relFin3Sym01_trans)
      ({0} : Finset (Fin 3)) (by decide) (by decide) ((@isAlphaClosedMap_iff _ _ τ σ _).mp hcm)

/-- Strictness of `IsGAlphaClosedMap → IsAlmostGDHatClosedMap`. -/
theorem exists_almostGDHatClosedMap_not_gAlphaClosedMap :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (f : X → Y),
      IsAlmostGDHatClosedMap f ∧ ¬ IsGAlphaClosedMap f := by
  let τ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Edge01 x y = true)
  let σ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Edge10 x y = true)
  refine ⟨Fin 3, Fin 3, τ, σ, id, ?_, ?_⟩
  · exact (@isAlmostGDHatClosedMap_iff _ _ τ σ _).mpr <| fin_id_map_of_eval
      (isRegClosedB_eq_true_iff relFin3Edge01_refl relFin3Edge01_trans)
      (isGDHatClosedB_eq_true_iff relFin3Edge10_refl relFin3Edge10_trans) (by decide)
  · exact fun hcm ↦ fin_id_not_map_of_eval
      (isClosedB_eq_true_iff (R := relFin3Edge01))
      (isGAlphaClosedB_eq_true_iff relFin3Edge10_refl relFin3Edge10_trans)
      ({0, 2} : Finset (Fin 3)) (by decide) (by decide) ((@isGAlphaClosedMap_iff _ _ τ σ _).mp hcm)

/-- Strictness of `IsPiGAlphaClosedMap → IsAlmostPiGDHatClosedMap`. -/
theorem exists_almostPiGDHatClosedMap_not_piGAlphaClosedMap :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (f : X → Y),
      IsAlmostPiGDHatClosedMap f ∧ ¬ IsPiGAlphaClosedMap f := by
  let τ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Edge01 x y = true)
  let σ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Star0 x y = true)
  refine ⟨Fin 3, Fin 3, τ, σ, id, ?_, ?_⟩
  · exact (@isAlmostPiGDHatClosedMap_iff_forall _ _ τ σ _).mpr <| fin_id_map_of_eval
      (isRegClosedB_eq_true_iff relFin3Edge01_refl relFin3Edge01_trans)
      (isPiGDHatClosedB_eq_true_iff relFin3Star0_refl relFin3Star0_trans) (by decide)
  · exact fun hcm ↦ fin_id_not_map_of_eval
      (isClosedB_eq_true_iff (R := relFin3Edge01))
      (isPiGAlphaClosedB_eq_true_iff relFin3Star0_refl relFin3Star0_trans)
      ({2} : Finset (Fin 3)) (by decide) (by decide) ((@isPiGAlphaClosedMap_iff _ _ τ σ _).mp hcm)

/-- Strictness of `IsClosedMap → IsAlphaClosedMap`. -/
theorem exists_alphaClosedMap_not_closedMap :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (f : X → Y),
      IsAlphaClosedMap f ∧ ¬ IsClosedMap f := by
  let τ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Ord x y = true)
  let σ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Path102 x y = true)
  refine ⟨Fin 3, Fin 3, τ, σ, id, ?_, ?_⟩
  · exact (@isAlphaClosedMap_iff _ _ τ σ _).mpr <| fin_id_map_of_eval
      (isClosedB_eq_true_iff (R := relFin3Ord))
      (isAlphaClosedB_eq_true_iff relFin3Path102_refl relFin3Path102_trans) (by decide)
  · intro hcm
    exact fin_id_not_map_of_eval
      (isClosedB_eq_true_iff (R := relFin3Ord))
      (isClosedB_eq_true_iff (R := relFin3Path102))
      ({0} : Finset (Fin 3)) (by decide) (by decide) (fun S hS ↦ hcm S hS)

/-- Strictness of `IsAlphaClosedMap → IsGAlphaClosedMap`. -/
theorem exists_gAlphaClosedMap_not_alphaClosedMap :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (f : X → Y),
      IsGAlphaClosedMap f ∧ ¬ IsAlphaClosedMap f := by
  let τ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Disc x y = true)
  let σ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Sym01 x y = true)
  refine ⟨Fin 3, Fin 3, τ, σ, id, ?_, ?_⟩
  · exact (@isGAlphaClosedMap_iff _ _ τ σ _).mpr <| fin_id_map_of_eval
      (isClosedB_eq_true_iff (R := relFin3Disc))
      (isGAlphaClosedB_eq_true_iff relFin3Sym01_refl relFin3Sym01_trans) (by decide)
  · exact fun hcm ↦ fin_id_not_map_of_eval
      (isClosedB_eq_true_iff (R := relFin3Disc))
      (isAlphaClosedB_eq_true_iff relFin3Sym01_refl relFin3Sym01_trans)
      ({0} : Finset (Fin 3)) (by decide) (by decide) ((@isAlphaClosedMap_iff _ _ τ σ _).mp hcm)

/-- Strictness of `IsGAlphaClosedMap → IsPiGAlphaClosedMap`. -/
theorem exists_piGAlphaClosedMap_not_gAlphaClosedMap :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (f : X → Y),
      IsPiGAlphaClosedMap f ∧ ¬ IsGAlphaClosedMap f := by
  let τ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Disc x y = true)
  let σ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Edge01 x y = true)
  refine ⟨Fin 3, Fin 3, τ, σ, id, ?_, ?_⟩
  · exact (@isPiGAlphaClosedMap_iff _ _ τ σ _).mpr <| fin_id_map_of_eval
      (isClosedB_eq_true_iff (R := relFin3Disc))
      (isPiGAlphaClosedB_eq_true_iff relFin3Edge01_refl relFin3Edge01_trans) (by decide)
  · exact fun hcm ↦ fin_id_not_map_of_eval
      (isClosedB_eq_true_iff (R := relFin3Disc))
      (isGAlphaClosedB_eq_true_iff relFin3Edge01_refl relFin3Edge01_trans)
      ({1} : Finset (Fin 3)) (by decide) (by decide) ((@isGAlphaClosedMap_iff _ _ τ σ _).mp hcm)

/-- Strictness of `IsAlmostClosedMap → IsAlmostDHatClosedMap`. -/
theorem exists_almostDHatClosedMap_not_almostClosedMap :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (f : X → Y),
      IsAlmostDHatClosedMap f ∧ ¬ IsAlmostClosedMap f := by
  let τ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Disc x y = true)
  let σ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Sym01 x y = true)
  refine ⟨Fin 3, Fin 3, τ, σ, id, ?_, ?_⟩
  · exact (@isAlmostDHatClosedMap_iff _ _ τ σ _).mpr <| fin_id_map_of_eval
      (isRegClosedB_eq_true_iff relFin3Disc_refl relFin3Disc_trans)
      (isDHatClosedB_eq_true_iff relFin3Sym01_refl relFin3Sym01_trans) (by decide)
  · exact fun hcm ↦ fin_id_not_map_of_eval
      (isRegClosedB_eq_true_iff relFin3Disc_refl relFin3Disc_trans)
      (isClosedB_eq_true_iff (R := relFin3Sym01))
      ({0} : Finset (Fin 3)) (by decide) (by decide) ((@isAlmostClosedMap_iff _ _ τ σ _).mp hcm)

/-- Strictness of `IsAlmostDHatClosedMap → IsAlmostGDHatClosedMap`. -/
theorem exists_almostGDHatClosedMap_not_almostDHatClosedMap :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (f : X → Y),
      IsAlmostGDHatClosedMap f ∧ ¬ IsAlmostDHatClosedMap f := by
  let τ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Edge01 x y = true)
  let σ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Path021 x y = true)
  refine ⟨Fin 3, Fin 3, τ, σ, id, ?_, ?_⟩
  · exact (@isAlmostGDHatClosedMap_iff _ _ τ σ _).mpr <| fin_id_map_of_eval
      (isRegClosedB_eq_true_iff relFin3Edge01_refl relFin3Edge01_trans)
      (isGDHatClosedB_eq_true_iff relFin3Path021_refl relFin3Path021_trans) (by decide)
  · exact fun hcm ↦ fin_id_not_map_of_eval
      (isRegClosedB_eq_true_iff relFin3Edge01_refl relFin3Edge01_trans)
      (isDHatClosedB_eq_true_iff relFin3Path021_refl relFin3Path021_trans)
      ({0, 1} : Finset (Fin 3)) (by decide) (by decide)
      ((@isAlmostDHatClosedMap_iff _ _ τ σ _).mp hcm)

/-- Strictness of `IsAlmostGDHatClosedMap → IsAlmostPiGDHatClosedMap`. -/
theorem exists_almostPiGDHatClosedMap_not_almostGDHatClosedMap :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (f : X → Y),
      IsAlmostPiGDHatClosedMap f ∧ ¬ IsAlmostGDHatClosedMap f := by
  let τ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Disc x y = true)
  let σ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Edge01 x y = true)
  refine ⟨Fin 3, Fin 3, τ, σ, id, ?_, ?_⟩
  · exact (@isAlmostPiGDHatClosedMap_iff_forall _ _ τ σ _).mpr <| fin_id_map_of_eval
      (isRegClosedB_eq_true_iff relFin3Disc_refl relFin3Disc_trans)
      (isPiGDHatClosedB_eq_true_iff relFin3Edge01_refl relFin3Edge01_trans) (by decide)
  · exact fun hcm ↦ fin_id_not_map_of_eval
      (isRegClosedB_eq_true_iff relFin3Disc_refl relFin3Disc_trans)
      (isGDHatClosedB_eq_true_iff relFin3Edge01_refl relFin3Edge01_trans)
      ({1} : Finset (Fin 3)) (by decide) (by decide)
      ((@isAlmostGDHatClosedMap_iff _ _ τ σ _).mp hcm)

end DiagramStrictness

/-! ### Examples `4.2`, `4.3` (repaired), `Definition 4.1`, and `Theorem 4.4` witness -/

section Examples

/-- The identity map from `(Fin 4, relEx42Tau)` to `(Fin 4, relEx42Sigma)` is both
$\pi g\alpha$-closed and $\pi g\widehat{D}$-closed, but not $\pi g$-closed (witnessed by `{2}`). -/
theorem ex4_2_id_piGAlphaClosed_and_piGDHatClosed_not_piGClosed :
    let τ : TopologicalSpace (Fin 4) := topologyOfPreorder (fun x y ↦ relEx42Tau x y = true)
    let σ : TopologicalSpace (Fin 4) := topologyOfPreorder (fun x y ↦ relEx42Sigma x y = true)
    @IsPiGAlphaClosedMap (Fin 4) (Fin 4) τ σ id ∧
      @IsPiGDHatClosedMap (Fin 4) (Fin 4) τ σ id ∧
      ¬ @IsPiGClosedMap (Fin 4) (Fin 4) τ σ id := by
  let τ : TopologicalSpace (Fin 4) := topologyOfPreorder (fun x y ↦ relEx42Tau x y = true)
  let σ : TopologicalSpace (Fin 4) := topologyOfPreorder (fun x y ↦ relEx42Sigma x y = true)
  have hpiA : @IsPiGAlphaClosedMap (Fin 4) (Fin 4) τ σ id := by
    rw [@isPiGAlphaClosedMap_iff (Fin 4) (Fin 4) τ σ id]
    intro F hF
    have h4 : (F = ∅ ∨ F = {2} ∨ F = {0, 1, 3} ∨ F = Set.univ) := by
      let _ := τ
      rw [isClosed_topologyOfPreorder_iff] at hF
      by_cases h2 : (2 : Fin 4) ∈ F
      · by_cases h0 : (0 : Fin 4) ∈ F
        · right; right; right
          refine eq_univ_of_forall fun x ↦ ?_
          fin_cases x
          · exact h0
          · exact hF 1 0 h0 (by decide)
          · exact h2
          · exact hF 3 0 h0 (by decide)
        · right; left
          ext x
          fin_cases x
          · simp [h0]
          · exact ⟨fun h ↦ absurd (hF 0 1 h (by decide)) h0, fun h ↦ by simp at h⟩
          · simp [h2]
          · exact ⟨fun h ↦ absurd (hF 0 3 h (by decide)) h0, fun h ↦ by simp at h⟩
      · by_cases h0 : (0 : Fin 4) ∈ F
        · right; right; left
          ext x
          fin_cases x
          · simp [h0]
          · exact ⟨fun _ ↦ by simp, fun _ ↦ hF 1 0 h0 (by decide)⟩
          · simp [h2]
          · exact ⟨fun _ ↦ by simp, fun _ ↦ hF 3 0 h0 (by decide)⟩
        · left
          ext x
          fin_cases x
          · simp [h0]
          · exact ⟨fun h ↦ h0 (hF 0 1 h (by decide)), False.elim⟩
          · simp [h2]
          · exact ⟨fun h ↦ h0 (hF 0 3 h (by decide)), False.elim⟩
    let _ := σ
    rcases h4 with rfl | rfl | rfl | rfl
    · simp only [image_id]
      exact (isAlphaGClosed_of_isGClosed (isGClosed_of_isClosed isClosed_empty)).isPiGAlphaClosed
    · let A : Finset (Fin 4) := {2}
      have hcoe : (A : Set (Fin 4)) = {2} := by simp [A]
      rw [image_id, ← hcoe, ← isPiGAlphaClosedB_eq_true_iff relEx42Sigma_refl relEx42Sigma_trans]
      decide
    · let A : Finset (Fin 4) := {0, 1, 3}
      have hcoe : (A : Set (Fin 4)) = {0, 1, 3} := by simp [A]
      rw [image_id, ← hcoe, ← isPiGAlphaClosedB_eq_true_iff relEx42Sigma_refl relEx42Sigma_trans]
      decide
    · simp only [image_id]
      exact (isAlphaGClosed_of_isGClosed (isGClosed_of_isClosed isClosed_univ)).isPiGAlphaClosed
  refine ⟨hpiA, (@isPiGDHatClosedMap_iff _ _ τ σ _).mpr fun F hF ↦
      ((@isPiGAlphaClosedMap_iff _ _ τ σ _).mp hpiA F hF).isPiGDHatClosed, ?_⟩
  let A : Finset (Fin 4) := {2}
  exact fun h ↦ fin_id_not_map_of_eval
    (isClosedB_eq_true_iff (R := relEx42Tau))
    (isPiGClosedB_eq_true_iff relEx42Sigma_refl relEx42Sigma_trans)
    A (by decide) (by decide) ((@isPiGClosedMap_iff _ _ τ σ _).mp h)

/-- The identity map `id : (Fin 3, relFin3Sink2) → (Fin 3, relFin3Source2)` is almost
$\pi g\alpha$-closed and almost $\pi g\widehat{D}$-closed, but not $\pi g\widehat{D}$-closed
(`{0, 1}` is closed in `relFin3Sink2` and not $\pi g\widehat{D}$-closed in `relFin3Source2`). -/
theorem ex4_3_repaired_almostPiGAlpha_and_almostPiGDHat_not_piGDHatClosed :
    let τ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Sink2 x y = true)
    let σ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Source2 x y = true)
    @IsAlmostPiGAlphaClosedMap (Fin 3) (Fin 3) τ σ id ∧
      @IsAlmostPiGDHatClosedMap (Fin 3) (Fin 3) τ σ id ∧
      ¬ @IsPiGDHatClosedMap (Fin 3) (Fin 3) τ σ id := by
  let τ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Sink2 x y = true)
  let σ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Source2 x y = true)
  have h1 : @IsAlmostPiGAlphaClosedMap (Fin 3) (Fin 3) τ σ id :=
    (@isAlmostPiGAlphaClosedMap_iff _ _ τ σ _).mpr <| fin_id_map_of_eval
      (isRegClosedB_eq_true_iff relFin3Sink2_refl relFin3Sink2_trans)
      (isPiGAlphaClosedB_eq_true_iff relFin3Source2_refl relFin3Source2_trans) (by decide)
  have h2 : @IsAlmostPiGDHatClosedMap (Fin 3) (Fin 3) τ σ id :=
    (@isAlmostPiGDHatClosedMap_iff_forall _ _ τ σ _).mpr <| fin_id_map_of_eval
      (isRegClosedB_eq_true_iff relFin3Sink2_refl relFin3Sink2_trans)
      (isPiGDHatClosedB_eq_true_iff relFin3Source2_refl relFin3Source2_trans) (by decide)
  have h3 : ¬ @IsPiGDHatClosedMap (Fin 3) (Fin 3) τ σ id := by
    intro hmap
    exact fin_id_not_map_of_eval
      (isClosedB_eq_true_iff (R := relFin3Sink2))
      (isPiGDHatClosedB_eq_true_iff relFin3Source2_refl relFin3Source2_trans)
      ({0, 1} : Finset (Fin 3)) (by decide) (by decide)
      ((@isPiGDHatClosedMap_iff _ _ τ σ _).mp hmap)
  exact ⟨h1, h2, h3⟩

/-- Positive and negative benchmark witnesses for the continuity, $rc$-preserving, and softly
$\pi g\widehat{D}$-irresolute map predicates. -/
theorem def4_1_continuity_witnesses :
    let τ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Edge01 x y = true)
    let σ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Disc x y = true)
    let ρ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Source2 x y = true)
    (@IsPiContinuous (Fin 3) (Fin 3) σ τ id ∧
      @IsPiGAlphaContinuous (Fin 3) (Fin 3) σ τ id ∧
      @IsPiGDHatContinuous (Fin 3) (Fin 3) σ τ id ∧
      @IsAlmostContinuous (Fin 3) (Fin 3) σ τ id ∧
      @IsAlmostPiContinuous (Fin 3) (Fin 3) σ τ id ∧
      @IsAlmostPiGAlphaContinuous (Fin 3) (Fin 3) σ τ id ∧
      @IsAlmostPiGDHatContinuous (Fin 3) (Fin 3) σ τ id ∧
      @IsRcPreserving (Fin 3) (Fin 3) τ τ id ∧
      @IsSoftlyPiGDHatIrresolute (Fin 3) (Fin 3) σ τ id) ∧
    (¬ @IsPiContinuous (Fin 3) (Fin 3) τ σ id ∧
      ¬ @IsAlmostContinuous (Fin 3) (Fin 3) τ σ id ∧
      ¬ @IsAlmostPiContinuous (Fin 3) (Fin 3) τ σ id ∧
      ¬ @IsRcPreserving (Fin 3) (Fin 3) σ τ id ∧
      ¬ @IsSoftlyPiGDHatIrresolute (Fin 3) (Fin 3) ρ σ id) := by
  let τ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Edge01 x y = true)
  let σ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Disc x y = true)
  let ρ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Source2 x y = true)
  have hdisc_pi : ∀ S : Set (Fin 3), @IsPiClosed (Fin 3) σ S := by
    intro S
    classical
    let Sf : Finset (Fin 3) := S.toFinset
    have hcoe : (Sf : Set (Fin 3)) = S := by simp [Sf]
    rw [← hcoe, ← isPiClosedB_eq_true_iff relFin3Disc_refl relFin3Disc_trans]
    exact of_decide_eq_true (by decide :
      decide (∀ U : Finset (Fin 3), isPiClosedB relFin3Disc U = true) = true) Sf
  have hdisc_cl : ∀ S : Set (Fin 3), @IsClosed (Fin 3) σ S :=
    fun S ↦ @IsPiClosed.isClosed _ σ _ (hdisc_pi S)
  have hirr : @IsSoftlyPiGDHatIrresolute (Fin 3) (Fin 3) σ τ id := by
    rw [@isSoftlyPiGDHatIrresolute_iff (Fin 3) (Fin 3) σ τ id]
    intro x V hV
    rcases (@isPiGDHatNhds_iff (Fin 3) τ _ _).mp hV with ⟨W, _, hxW, hWV⟩
    have hxo : @IsPiGDHatOpen (Fin 3) σ {x} :=
      (@isPiGDHatOpen_iff (Fin 3) σ {x}).mpr
        (@isPiGDHatClosed_of_isClosed (Fin 3) σ ({x}ᶜ : Set (Fin 3))
          (hdisc_cl ({x}ᶜ : Set (Fin 3))))
    refine (@isPiGDHatNhds_iff (Fin 3) σ _ _).mpr ⟨{x}, hxo, rfl, fun z hz ↦ ?_⟩
    have hzx : z = x := mem_singleton_iff.mp hz
    subst hzx
    exact @subset_piGDHatClosure (Fin 3) σ (id ⁻¹' V) z (hWV hxW)
  have h0d : @IsRegularClosed (Fin 3) σ (({0} : Finset (Fin 3)) : Set (Fin 3)) :=
    (isRegClosedB_eq_true_iff relFin3Disc_refl relFin3Disc_trans {0}).mp (by decide)
  have h0pi : ¬ @IsPiClosed (Fin 3) τ (({0} : Finset (Fin 3)) : Set (Fin 3)) := by
    intro h
    have hb := (isPiClosedB_eq_true_iff relFin3Edge01_refl relFin3Edge01_trans {0}).mpr h
    revert hb; decide
  refine ⟨⟨(@isPiContinuous_iff (Fin 3) (Fin 3) σ τ id).mpr fun F _ ↦ hdisc_pi _,
    (@isPiGAlphaContinuous_iff (Fin 3) (Fin 3) σ τ id).mpr fun F _ ↦
      (@IsAlphaGClosed.isPiGAlphaClosed _ σ _
        (@isAlphaGClosed_of_isGClosed _ σ _ (@isGClosed_of_isClosed _ σ _ (hdisc_cl _)))),
    (@isPiGDHatContinuous_iff (Fin 3) (Fin 3) σ τ id).mpr fun F _ ↦
      @isPiGDHatClosed_of_isClosed _ σ _ (hdisc_cl _),
    (@isAlmostContinuous_iff (Fin 3) (Fin 3) σ τ id).mpr fun F _ ↦ hdisc_cl _,
    (@isAlmostPiContinuous_iff (Fin 3) (Fin 3) σ τ id).mpr fun F _ ↦ hdisc_pi _,
    (@isAlmostPiGAlphaContinuous_iff (Fin 3) (Fin 3) σ τ id).mpr fun F _ ↦
      (@IsAlphaGClosed.isPiGAlphaClosed _ σ _
        (@isAlphaGClosed_of_isGClosed _ σ _ (@isGClosed_of_isClosed _ σ _ (hdisc_cl _)))),
    (@isAlmostPiGDHatContinuous_iff (Fin 3) (Fin 3) σ τ id).mpr fun F _ ↦
      @isPiGDHatClosed_of_isClosed _ σ _ (hdisc_cl _),
    (@isRcPreserving_iff (Fin 3) (Fin 3) τ τ id).mpr fun F hF ↦ by simpa using hF, hirr⟩,
    fun h ↦ h0pi ((@isPiContinuous_iff (Fin 3) (Fin 3) τ σ id).mp h _
      (@IsRegularClosed.isClosed _ σ _ h0d)),
    ?_, fun h ↦ h0pi ((@isAlmostPiContinuous_iff (Fin 3) (Fin 3) τ σ id).mp h _ h0d), ?_, ?_⟩
  · intro h
    have h1d : @IsRegularClosed (Fin 3) σ (({1} : Finset (Fin 3)) : Set (Fin 3)) :=
      (isRegClosedB_eq_true_iff relFin3Disc_refl relFin3Disc_trans {1}).mp (by decide)
    have h1c : @IsClosed (Fin 3) τ (({1} : Finset (Fin 3)) : Set (Fin 3)) := by
      simpa using (@isAlmostContinuous_iff (Fin 3) (Fin 3) τ σ id).mp h _ h1d
    have hb := (isClosedB_eq_true_iff (R := relFin3Edge01) {1}).mpr h1c
    revert hb; decide
  · intro h
    have h1d : @IsRegularClosed (Fin 3) σ (({1} : Finset (Fin 3)) : Set (Fin 3)) :=
      (isRegClosedB_eq_true_iff relFin3Disc_refl relFin3Disc_trans {1}).mp (by decide)
    have h1τ : @IsRegularClosed (Fin 3) τ (({1} : Finset (Fin 3)) : Set (Fin 3)) := by
      simpa using (@isRcPreserving_iff (Fin 3) (Fin 3) σ τ id).mp h _ h1d
    have hb := (isRegClosedB_eq_true_iff relFin3Edge01_refl relFin3Edge01_trans {1}).mpr h1τ
    revert hb; decide
  · intro h
    have h2o : @IsPiGDHatOpen (Fin 3) σ (({2} : Finset (Fin 3)) : Set (Fin 3)) :=
      (isPiGDHatOpenB_eq_true_iff relFin3Disc_refl relFin3Disc_trans {2}).mp (by decide)
    obtain ⟨U, hUo, h2U, hUcl⟩ := (@isPiGDHatNhds_iff (Fin 3) ρ _ _).mp
      ((@isSoftlyPiGDHatIrresolute_iff (Fin 3) (Fin 3) ρ σ id).mp h 2 _
        ((@isPiGDHatNhds_iff (Fin 3) σ _ _).mpr ⟨_, h2o, by simp, subset_rfl⟩))
    have hcl2 : @piGDHatClosure (Fin 3) ρ (({2} : Finset (Fin 3)) : Set (Fin 3)) =
        (({2} : Finset (Fin 3)) : Set (Fin 3)) := by
      rw [← coe_piGDHatClB relFin3Source2_refl relFin3Source2_trans]
      have : piGDHatClB relFin3Source2 ({2} : Finset (Fin 3)) = {2} := by decide
      rw [this]
    have hU2 : U = (({2} : Finset (Fin 3)) : Set (Fin 3)) := by
      rw [preimage_id, hcl2] at hUcl
      refine Subset.antisymm hUcl ?_
      intro z hz
      have hze : z = 2 := by simpa using hz
      exact hze ▸ h2U
    subst hU2
    have hb := (isPiGDHatOpenB_eq_true_iff relFin3Source2_refl relFin3Source2_trans {2}).mpr
      (by simpa using hUo)
    revert hb; decide

/-- Joint non-vacuity witness for the sharp image preservation theorems (`Theorem 4.4` repaired). -/
theorem thm4_4_repaired_witness :
    let τ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Edge01 x y = true)
    let σ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Disc x y = true)
    let A : Set (Fin 3) := {0}
    @IsAlmostPiContinuous (Fin 3) (Fin 3) σ τ id ∧
      @IsPiGDHatClosedMap (Fin 3) (Fin 3) σ τ id ∧
      @IsPiGClosed (Fin 3) σ A ∧
      @IsPiGDHatClosed (Fin 3) σ A ∧
      @IsPiGDHatClosed (Fin 3) τ (id '' @dHatClosure (Fin 3) σ A) ∧
      @IsPiGDHatClosed (Fin 3) τ (id '' A) := by
  let τ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Edge01 x y = true)
  let σ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Disc x y = true)
  let A : Set (Fin 3) := {0}
  have hpi : @IsPiGClosed (Fin 3) σ A := by
    let _ := σ
    let Af : Finset (Fin 3) := {0}
    have hcoe : (Af : Set (Fin 3)) = A := by simp [Af, A]
    rw [← hcoe, ← isPiGClosedB_eq_true_iff relFin3Disc_refl relFin3Disc_trans]
    decide
  have hcont : @IsAlmostPiContinuous (Fin 3) (Fin 3) σ τ id := by
    rw [@isAlmostPiContinuous_iff (Fin 3) (Fin 3) σ τ id]
    intro F hF
    classical
    let Ff : Finset (Fin 3) := F.toFinset
    have hcoe : (Ff : Set (Fin 3)) = F := by simp [Ff]
    have hreg : isRegClosedB relFin3Edge01 Ff = true :=
      (isRegClosedB_eq_true_iff relFin3Edge01_refl relFin3Edge01_trans Ff).mpr (hcoe ▸ hF)
    rw [preimage_id, ← hcoe, ← isPiClosedB_eq_true_iff relFin3Disc_refl relFin3Disc_trans]
    exact of_decide_eq_true (by decide :
      decide (∀ G : Finset (Fin 3), isRegClosedB relFin3Edge01 G = true →
        isPiClosedB relFin3Disc G = true) = true) Ff hreg
  have hcl : @IsPiGDHatClosedMap (Fin 3) (Fin 3) σ τ id := by
    rw [@isPiGDHatClosedMap_iff (Fin 3) (Fin 3) σ τ id]
    intro F hF
    classical
    let Ff : Finset (Fin 3) := F.toFinset
    have hcoe : (Ff : Set (Fin 3)) = F := by simp [Ff]
    have hcf : isClosedB relFin3Disc Ff = true :=
      (isClosedB_eq_true_iff (R := relFin3Disc) Ff).mpr (hcoe ▸ hF)
    rw [image_id, ← hcoe, ← isPiGDHatClosedB_eq_true_iff relFin3Edge01_refl relFin3Edge01_trans]
    exact of_decide_eq_true (by decide :
      decide (∀ G : Finset (Fin 3), isClosedB relFin3Disc G = true →
        isPiGDHatClosedB relFin3Edge01 G = true) = true) Ff hcf
  have hgd : @IsPiGDHatClosed (Fin 3) σ A := hpi.isPiGAlphaClosed.isPiGDHatClosed
  have himg_d : @IsPiGDHatClosed (Fin 3) τ (id '' @dHatClosure (Fin 3) σ A) := by
    have hAc : @IsClosed (Fin 3) σ A := by
      let Af : Finset (Fin 3) := {0}
      have hcoe : (Af : Set (Fin 3)) = A := by simp [Af, A]
      rw [← hcoe, ← isClosedB_eq_true_iff (R := relFin3Disc)]
      decide
    have hd_eq : @dHatClosure (Fin 3) σ A = A := by
      let _ := σ
      exact (@isDHatClosed_of_isBetaClosed (Fin 3) σ A hAc.isBetaClosed).dHatClosure_eq
    rw [hd_eq]
    exact (@isPiGDHatClosedMap_iff (Fin 3) (Fin 3) σ τ id).mp hcl A hAc
  exact ⟨hcont, hcl, hpi, hgd, himg_d,
    @isPiGDHatClosed_image_of_isAlmostPiContinuous_of_isPiGClosed _ _ σ τ _ hcont hcl _ hpi⟩

end Examples

end Papers.arxiv_2506_08431
