module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linda Green, Yadunand Sreelesh, Saanvi
   Arora, "Enumeration formulas for (3, 6)-fullerenes", arXiv:2501.09170 (v3),
   https://arxiv.org/abs/2501.09170, DOI: https://doi.org/10.61091/ars167-01. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09170.SignatureCounting
public import Papers.arxiv_2501_09170.SphereSymmetry

/-!
# Mirror Signature Triples and Bijections for Symmetric `(3, 6)`-Fullerenes

This module formalizes Lemma 6.2 (`lemma-mirrorTriples`) and Corollary 6.3
(`cor-geomAndSigs` / `cor-symmBij`) of Linda Green, Yadunand Sreelesh, and Saanvi Arora,
"Enumeration formulas for (3, 6)-fullerenes" (`arXiv:2501.09170v3`), establishing:

- Well-definedness of vertex count `trihexVerticesCount`, face count `trihexHexagonsCount`, and
  the mirror reflection involution `trihexMirror : Trihex → Trihex` on orientation-preserving
  `(3, 6)`-fullerene equivalence classes `Trihex`.
- **Lemma 6.2 (`lemma-mirrorTriples`)**: any `(3, 6)`-fullerene with mirror symmetry and without
  3-fold rotational symmetry has a unique self-mirror signature, while its other two equivalent
  signatures are mirror signatures of each other.
- **Corollary 6.3 (`cor-geomAndSigs` / `cor-symmBij`)**: `trihexOfSig` restricts to a bijection
  from self-mirror signatures to `(3, 6)`-fullerenes with mirror symmetry, and to a bijection from
  coinciding self-mirror signatures to `(3, 6)`-fullerenes with both mirror symmetry and 3-fold
  rotational symmetry.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2501_09170

/-! ### Invariants and Mirror Involution on `Trihex` -/

/-- Number of vertices of a trihex `T : Trihex` (invariant across equivalent signatures). -/
def trihexVerticesCount (T : Trihex) : ℕ :=
  Quotient.lift verticesCount (fun _ _ h ↦ by
    rcases h with rfl | rfl | rfl
    · rfl
    · exact (verticesCount_rot1 _).symm
    · exact (verticesCount_rot2 _).symm) T

/-- Number of hexagonal faces of a trihex `T : Trihex`. -/
def trihexHexagonsCount (T : Trihex) : ℕ :=
  Quotient.lift hexagonsCount (fun _ _ h ↦ by
    rcases h with rfl | rfl | rfl
    · rfl
    · exact (hexagonsCount_rot1 _).symm
    · exact (hexagonsCount_rot2 _).symm) T

@[simp] theorem trihexVerticesCount_trihexOfSig (sig : Signature) :
    trihexVerticesCount (trihexOfSig sig) = verticesCount sig := rfl

@[simp] theorem trihexHexagonsCount_trihexOfSig (sig : Signature) :
    trihexHexagonsCount (trihexOfSig sig) = hexagonsCount sig := rfl

/-- Algebraic mirror reflection `mirrorSig` preserves signature equivalence `SigEquiv`. -/
theorem sigEquiv_mirrorSig_of_sigEquiv {sig₁ sig₂ : Signature} (h : SigEquiv sig₁ sig₂) :
    SigEquiv (mirrorSig sig₁) (mirrorSig sig₂) := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · rw [mirrorSig_rot1]; exact Or.inr (Or.inr rfl)
  · rw [mirrorSig_rot2]; exact Or.inr (Or.inl rfl)

/-- Mirror-image involution on oriented trihex equivalence classes `Trihex`, induced by
`mirrorSig`. -/
def trihexMirror (T : Trihex) : Trihex :=
  Quotient.lift (fun sig ↦ trihexOfSig (mirrorSig sig))
    (fun _ _ h ↦ Quotient.sound (sigEquiv_mirrorSig_of_sigEquiv h)) T

@[simp] theorem trihexMirror_trihexOfSig (sig : Signature) :
    trihexMirror (trihexOfSig sig) = trihexOfSig (mirrorSig sig) := rfl

/-- Mirror reflection `trihexMirror` is an involution on `Trihex`. -/
theorem trihexMirror_involutive (T : Trihex) : trihexMirror (trihexMirror T) = T :=
  Quotient.inductionOn T fun sig ↦ by
    change trihexOfSig (mirrorSig (mirrorSig sig)) = trihexOfSig sig
    rw [mirrorSig_involutive]

/-- Mirror reflection `trihexMirror` preserves the vertex count `trihexVerticesCount`. -/
theorem trihexVerticesCount_trihexMirror (T : Trihex) :
    trihexVerticesCount (trihexMirror T) = trihexVerticesCount T :=
  Quotient.inductionOn T fun _ ↦ rfl

/-- `sig` has mirror symmetry iff every equivalent signature `sig'` is equivalent to
`mirrorSig sig'`. -/
theorem hasMirrorSymmetrySig_iff_forall (sig : Signature) :
    HasMirrorSymmetrySig sig ↔ ∀ sig', SigEquiv sig sig' → SigEquiv sig' (mirrorSig sig') :=
  (mirrorSymmetry_tfae sig).out 1 2

/-- `sig` has mirror symmetry iff some equivalent signature `sig'` is equivalent to
`mirrorSig sig'`. -/
theorem hasMirrorSymmetrySig_iff_exists (sig : Signature) :
    HasMirrorSymmetrySig sig ↔ ∃ sig', SigEquiv sig sig' ∧ SigEquiv sig' (mirrorSig sig') :=
  (mirrorSymmetry_tfae sig).out 1 3

/-- `sig` has 3-fold rotational symmetry iff `sig` is a coinciding signature. -/
theorem hasThreeFoldRotationalSymmetrySig_iff_coinciding (sig : Signature) :
    HasThreeFoldRotationalSymmetrySig sig ↔ coincidingSig sig :=
  (threeFoldRotationalSymmetry_tfae sig).out 1 2

/-- Every self-mirror signature has mirror symmetry. -/
theorem hasMirrorSymmetrySig_of_selfMirrorSig {sig : Signature} (h : selfMirrorSig sig) :
    HasMirrorSymmetrySig sig :=
  (hasMirrorSymmetrySig_iff_exists sig).mpr ⟨sig, sigEquiv_refl sig, Or.inl h⟩

/-- A trihex `T` equals its mirror image `trihexMirror T` iff `T` has mirror symmetry. -/
theorem trihexMirror_eq_self_iff (T : Trihex) :
    trihexMirror T = T ↔ HasMirrorSymmetry T :=
  Quotient.inductionOn T fun sig ↦ by
    have hq : trihexOfSig (mirrorSig sig) = trihexOfSig sig ↔ SigEquiv (mirrorSig sig) sig :=
      Quotient.eq
    change trihexOfSig (mirrorSig sig) = trihexOfSig sig ↔ HasMirrorSymmetrySig sig
    rw [hq, hasMirrorSymmetrySig_iff_exists]
    exact ⟨fun h ↦ ⟨sig, sigEquiv_refl sig, sigEquiv_symm h⟩,
      fun ⟨sig', heq, hm⟩ ↦ sigEquiv_symm
        ((hasMirrorSymmetrySig_iff_forall sig).mp
          ((hasMirrorSymmetrySig_iff_exists sig).mpr ⟨sig', heq, hm⟩) sig (sigEquiv_refl sig))⟩

/-! ### Lemma 6.2 (`lemma-mirrorTriples`) -/

/-- If `sig` has mirror symmetry and does not have 3-fold rotational symmetry, then uniquely
one of `sig`, `rot1 sig`, `rot2 sig` is self-mirror and the other two are mirror signatures of
each other. -/
theorem hasMirrorSymmetrySig_and_not_threeFold_mirrorTriples {sig : Signature}
    (hm : HasMirrorSymmetrySig sig) (hnc : ¬ HasThreeFoldRotationalSymmetrySig sig) :
    (selfMirrorSig sig ∧ ¬ selfMirrorSig (rot1 sig) ∧ ¬ selfMirrorSig (rot2 sig) ∧
      mirrorSig (rot1 sig) = rot2 sig ∧ mirrorSig (rot2 sig) = rot1 sig) ∨
    (selfMirrorSig (rot1 sig) ∧ ¬ selfMirrorSig sig ∧ ¬ selfMirrorSig (rot2 sig) ∧
      mirrorSig sig = rot2 sig ∧ mirrorSig (rot2 sig) = sig) ∨
    (selfMirrorSig (rot2 sig) ∧ ¬ selfMirrorSig sig ∧ ¬ selfMirrorSig (rot1 sig) ∧
      mirrorSig sig = rot1 sig ∧ mirrorSig (rot1 sig) = sig) := by
  have hm_eq : SigEquiv sig (mirrorSig sig) :=
    (hasMirrorSymmetrySig_iff_forall sig).mp hm sig (sigEquiv_refl sig)
  have hnc' : ¬ coincidingSig sig := fun hc ↦
    hnc ((hasThreeFoldRotationalSymmetrySig_iff_coinciding sig).mpr hc)
  exact mirrorTriples hm_eq hnc'

/-- If a trihex `T` has mirror symmetry and does not have 3-fold rotational symmetry, then one of
its three equivalent signatures is self-mirror and the other two equivalent signatures are each
other's mirror signatures. -/
theorem trihex_mirrorSymmetry_not_threeFold_triple {T : Trihex}
    (hm : HasMirrorSymmetry T) (hnc : ¬ HasThreeFoldRotationalSymmetry T) :
    ∃ sig : Signature, trihexOfSig sig = T ∧
      selfMirrorSig sig ∧ ¬ selfMirrorSig (rot1 sig) ∧ ¬ selfMirrorSig (rot2 sig) ∧
      mirrorSig (rot1 sig) = rot2 sig ∧ mirrorSig (rot2 sig) = rot1 sig := by
  refine Quotient.inductionOn T (fun sig₀ hm₀ hnc₀ ↦ ?_) hm hnc
  rcases hasMirrorSymmetrySig_and_not_threeFold_mirrorTriples hm₀ hnc₀ with
    ⟨hs, hr1, hr2, hm1, hm2⟩ | ⟨hr1, hs, hr2, hm0, hm2⟩ | ⟨hr2, hs, hr1, hm0, hm1⟩
  · exact ⟨sig₀, rfl, hs, hr1, hr2, hm1, hm2⟩
  · refine ⟨rot1 sig₀, Quotient.sound (sigEquiv_symm (Or.inr (Or.inl rfl))), hr1, ?_, ?_, ?_, ?_⟩
    · rwa [rot1_rot1]
    · rwa [rot2_rot1]
    · rw [rot1_rot1, hm2, rot2_rot1]
    · rw [rot2_rot1, hm0, rot1_rot1]
  · refine ⟨rot2 sig₀, Quotient.sound (sigEquiv_symm (Or.inr (Or.inr rfl))), hr2, ?_, ?_, ?_, ?_⟩
    · rwa [rot1_rot2]
    · rwa [rot2_rot2]
    · rw [rot1_rot2, hm0, rot2_rot2]
    · rw [rot2_rot2, hm1, rot1_rot2]

/-- Uniqueness of the self-mirror signature of a trihex with mirror symmetry and without 3-fold
rotational symmetry. -/
theorem trihex_mirrorSymmetry_not_threeFold_unique_selfMirror {T : Trihex}
    (hm : HasMirrorSymmetry T) (hnc : ¬ HasThreeFoldRotationalSymmetry T) :
    ∃! sig : Signature, trihexOfSig sig = T ∧ selfMirrorSig sig := by
  obtain ⟨sig, hT, hself, hns1, hns2, _, _⟩ :=
    trihex_mirrorSymmetry_not_threeFold_triple hm hnc
  refine ⟨sig, ⟨hT, hself⟩, fun sig' ⟨hT', hself'⟩ ↦ ?_⟩
  have heq : SigEquiv sig sig' := Quotient.exact (hT.trans hT'.symm)
  rcases heq with rfl | rfl | rfl
  · rfl
  · exact absurd hself' hns1
  · exact absurd hself' hns2

/-! ### Corollary 6.3 (`cor-geomAndSigs` / `cor-symmBij`) -/

/-- Uniqueness of the self-mirror signature of a trihex with both mirror symmetry and 3-fold
rotational symmetry. -/
theorem trihex_mirrorSymmetry_threeFold_unique_selfMirror {T : Trihex}
    (hm : HasMirrorSymmetry T) (hc : HasThreeFoldRotationalSymmetry T) :
    ∃! sig : Signature, trihexOfSig sig = T ∧ selfMirrorSig sig := by
  refine Quotient.inductionOn T (fun sig₀ hm₀ hc₀ ↦ ?_) hm hc
  have hcoinc : coincidingSig sig₀ :=
    (hasThreeFoldRotationalSymmetrySig_iff_coinciding sig₀).mp hc₀
  have hmeq : SigEquiv sig₀ (mirrorSig sig₀) :=
    (hasMirrorSymmetrySig_iff_forall sig₀).mp hm₀ sig₀ (sigEquiv_refl sig₀)
  have hself₀ : selfMirrorSig sig₀ := by
    rcases hmeq with h | h | h
    · exact h
    · exact h.trans hcoinc.1
    · exact h.trans hcoinc.2
  refine ⟨sig₀, ⟨rfl, hself₀⟩, fun sig' ⟨hT', _⟩ ↦ ?_⟩
  rcases Quotient.exact hT'.symm with rfl | rfl | rfl
  · rfl
  · exact hcoinc.1
  · exact hcoinc.2

/-- Every trihex with mirror symmetry is represented by a unique self-mirror signature. -/
theorem trihex_mirrorSymmetry_unique_selfMirror {T : Trihex} (hm : HasMirrorSymmetry T) :
    ∃! sig : Signature, trihexOfSig sig = T ∧ selfMirrorSig sig := by
  by_cases hc : HasThreeFoldRotationalSymmetry T
  · exact trihex_mirrorSymmetry_threeFold_unique_selfMirror hm hc
  · exact trihex_mirrorSymmetry_not_threeFold_unique_selfMirror hm hc

/-- `trihexOfSig` induces a bijection from self-mirror signatures to trihexes with mirror
symmetry. -/
noncomputable def selfMirrorSigEquivMirrorTrihex :
    { sig : Signature // selfMirrorSig sig } ≃ { T : Trihex // HasMirrorSymmetry T } where
  toFun x := ⟨trihexOfSig x.1, hasMirrorSymmetrySig_of_selfMirrorSig x.2⟩
  invFun y :=
    ⟨(trihex_mirrorSymmetry_unique_selfMirror y.2).choose,
      (trihex_mirrorSymmetry_unique_selfMirror y.2).choose_spec.1.2⟩
  left_inv x := Subtype.ext <|
    (@trihex_mirrorSymmetry_unique_selfMirror (trihexOfSig x.1)
      (hasMirrorSymmetrySig_of_selfMirrorSig x.2)).unique
      (@trihex_mirrorSymmetry_unique_selfMirror (trihexOfSig x.1)
        (hasMirrorSymmetrySig_of_selfMirrorSig x.2)).choose_spec.1
      ⟨rfl, x.2⟩
  right_inv y := Subtype.ext
    (trihex_mirrorSymmetry_unique_selfMirror y.2).choose_spec.1.1

theorem selfMirrorSigEquivMirrorTrihex_apply (x : { sig : Signature // selfMirrorSig sig }) :
    (selfMirrorSigEquivMirrorTrihex x).1 = trihexOfSig x.1 := rfl

/-- `trihexOfSig` restricts to a bijection from self-mirror signatures to trihexes with mirror
symmetry. -/
theorem bijective_trihexOfSig_selfMirror :
    Function.Bijective fun x : { sig : Signature // selfMirrorSig sig } ↦
      (⟨trihexOfSig x.1, hasMirrorSymmetrySig_of_selfMirrorSig x.2⟩ :
        { T : Trihex // HasMirrorSymmetry T }) :=
  selfMirrorSigEquivMirrorTrihex.bijective

/-- `trihexOfSig` induces a bijection from signatures that are both self-mirror and coinciding
to trihexes with both mirror symmetry and 3-fold rotational symmetry. -/
noncomputable def selfMirrorCoincidingSigEquivMirrorThreeFoldTrihex :
    { sig : Signature // selfMirrorSig sig ∧ coincidingSig sig } ≃
      { T : Trihex // HasMirrorSymmetry T ∧ HasThreeFoldRotationalSymmetry T } where
  toFun x := ⟨trihexOfSig x.1, hasMirrorSymmetrySig_of_selfMirrorSig x.2.1,
    (hasThreeFoldRotationalSymmetrySig_iff_coinciding x.1).mpr x.2.2⟩
  invFun y :=
    ⟨(trihex_mirrorSymmetry_unique_selfMirror y.2.1).choose,
      (trihex_mirrorSymmetry_unique_selfMirror y.2.1).choose_spec.1.2,
      (hasThreeFoldRotationalSymmetrySig_iff_coinciding _).mp (by
        have hT := (trihex_mirrorSymmetry_unique_selfMirror y.2.1).choose_spec.1.1
        change HasThreeFoldRotationalSymmetry (trihexOfSig _)
        rw [hT]; exact y.2.2)⟩
  left_inv x := Subtype.ext <|
    (@trihex_mirrorSymmetry_unique_selfMirror (trihexOfSig x.1)
      (hasMirrorSymmetrySig_of_selfMirrorSig x.2.1)).unique
      (@trihex_mirrorSymmetry_unique_selfMirror (trihexOfSig x.1)
        (hasMirrorSymmetrySig_of_selfMirrorSig x.2.1)).choose_spec.1
      ⟨rfl, x.2.1⟩
  right_inv y := Subtype.ext
    (trihex_mirrorSymmetry_unique_selfMirror y.2.1).choose_spec.1.1

theorem selfMirrorCoincidingSigEquivMirrorThreeFoldTrihex_apply
    (x : { sig : Signature // selfMirrorSig sig ∧ coincidingSig sig }) :
    (selfMirrorCoincidingSigEquivMirrorThreeFoldTrihex x).1 = trihexOfSig x.1 := rfl

/-- `trihexOfSig` restricts to a bijection from coinciding self-mirror signatures to trihexes
with both mirror symmetry and 3-fold rotational symmetry. -/
theorem bijective_trihexOfSig_selfMirror_coinciding :
    Function.Bijective fun x : { sig : Signature // selfMirrorSig sig ∧ coincidingSig sig } ↦
      (⟨trihexOfSig x.1, hasMirrorSymmetrySig_of_selfMirrorSig x.2.1,
        (hasThreeFoldRotationalSymmetrySig_iff_coinciding x.1).mpr x.2.2⟩ :
        { T : Trihex // HasMirrorSymmetry T ∧ HasThreeFoldRotationalSymmetry T }) :=
  selfMirrorCoincidingSigEquivMirrorThreeFoldTrihex.bijective

/-! ### Finite Sets of Trihexes with Fixed Vertex Count -/

/-- The finite set of all orientation-preserving trihex equivalence classes with `V` vertices. -/
noncomputable def trihexesWithVertices (V : ℕ) : Finset Trihex := by
  classical
  exact (signaturesWithVertices V).image trihexOfSig

end Papers.arxiv_2501_09170

end
