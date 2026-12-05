module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Badie, R. Nikandish, and M. Pirniia,
   "Sombor index of clean graphs", arXiv:2505.10090 (sombor_index_clean_graph.tex),
   https://arxiv.org/abs/2505.10090. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import PaperLib.Combinatorics.TopologicalIndex.Degree

/-!
# Clean Graphs of Commutative Rings and Algebraic Subsets

Lean 4 formalization (under standard Lean axioms) of the idempotent, unit, and self-inverse
subsets $Id(R)$, $Id^*(R)$, $U(R)$, $U'(R)$, and $U''(R)$ of a ring or monoid, together with the
clean graph $Cl(R)$, the reduced clean graph $Cl_2(R)$, the induced-subgraph isomorphism between
$Cl_2(R)$ and $Cl(R)[Id^*(R) \times U(R)]$, and functoriality under ring isomorphisms, from
`sombor_index_clean_graph.tex`.

## Main declarations

- **Ring algebraic subsets and equivalences**: `Papers.arxiv_2505_10090.idempotents`,
  `Papers.arxiv_2505_10090.nonzeroIdempotents`, `Papers.arxiv_2505_10090.unitSet`,
  `Papers.arxiv_2505_10090.selfInverseSet`, `Papers.arxiv_2505_10090.nonSelfInverseUnits`,
  `Papers.arxiv_2505_10090.unitSetEquivUnits`,
  `Papers.arxiv_2505_10090.selfInverseSetEquivUnits`,
  `Papers.arxiv_2505_10090.nonSelfInverseUnitsEquivUnits`,
  `Papers.arxiv_2505_10090.card_selfInverseSet_le_card_units`,
  `Papers.arxiv_2505_10090.ringEquivIdempotentsEquiv`,
  `Papers.arxiv_2505_10090.ringEquivNonzeroIdempotentsEquiv`,
  `Papers.arxiv_2505_10090.ringEquivSelfInverseSetEquiv`.
- **Clean graphs and functoriality**: `Papers.arxiv_2505_10090.cleanGraph`,
  `Papers.arxiv_2505_10090.cleanGraph₂`, `Papers.arxiv_2505_10090.cleanGraph₂IsoInduce`,
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_eq_induce`,
  `Papers.arxiv_2505_10090.cleanGraphIso`, `Papers.arxiv_2505_10090.cleanGraph₂Iso`,
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph_eq`,
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_eq`.

## Source correspondence

Corresponds to `sombor_index_clean_graph.tex`:
- Section 1 (lines 138–140): `idempotents` ($Id(R)$), `nonzeroIdempotents` ($Id^*(R)$),
  `unitSet` ($U(R)$), `selfInverseSet` ($U'(R)$), `nonSelfInverseUnits` ($U''(R)$),
  `cleanGraph` ($Cl(R)$), `cleanGraph₂` ($Cl_2(R)$), and `cleanGraph₂IsoInduce`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2505_10090

/-! ### 1. Idempotents, Units, and Self-Inverse Elements -/

section BasicSets

/-- The set $Id(R) = \{e \in R \mid e^2 = e\}$ of idempotent elements of `R`. -/
def idempotents (R : Type*) [Mul R] : Set R := {e : R | IsIdempotentElem e}

/-- Definitional characterization of `idempotents R`. -/
theorem idempotents_def (R : Type*) [Mul R] :
    idempotents R = {e : R | IsIdempotentElem e} := rfl

@[simp, grind =] theorem mem_idempotents_iff {R : Type*} [Mul R] {e : R} :
    e ∈ idempotents R ↔ IsIdempotentElem e := Iff.rfl

/-- Decidability of membership in `idempotents R`. -/
instance instDecidablePredMemIdempotents (R : Type*) [Mul R] [DecidableEq R] :
    DecidablePred (· ∈ idempotents R) := fun e ↦ inferInstanceAs (Decidable (e * e = e))

/-- Fintype instance for `idempotents R` when `R` is finite with decidable equality. -/
instance instFintypeIdempotents (R : Type*) [Mul R] [Fintype R] [DecidableEq R] :
    Fintype (idempotents R) := Subtype.fintype _

/-- The set $Id^*(R) = \{e \in R \mid e^2 = e \land e \ne 0\}$ of nonzero idempotents of `R`. -/
def nonzeroIdempotents (R : Type*) [MulZeroClass R] : Set R :=
  {e : R | IsIdempotentElem e ∧ e ≠ 0}

/-- Definitional characterization of `nonzeroIdempotents R`. -/
theorem nonzeroIdempotents_def (R : Type*) [MulZeroClass R] :
    nonzeroIdempotents R = {e : R | IsIdempotentElem e ∧ e ≠ 0} := rfl

@[simp, grind =] theorem mem_nonzeroIdempotents_iff {R : Type*} [MulZeroClass R] {e : R} :
    e ∈ nonzeroIdempotents R ↔ IsIdempotentElem e ∧ e ≠ 0 := Iff.rfl

/-- `nonzeroIdempotents R` equals `idempotents R \ {0}`. -/
theorem nonzeroIdempotents_eq_diff (R : Type*) [MulZeroClass R] :
    nonzeroIdempotents R = idempotents R \ {0} := by
  ext e; simp [nonzeroIdempotents_def, idempotents_def]

/-- Decidability of membership in `nonzeroIdempotents R`. -/
instance instDecidablePredMemNonzeroIdempotents (R : Type*) [MulZeroClass R] [DecidableEq R] :
    DecidablePred (· ∈ nonzeroIdempotents R) := fun e ↦
  inferInstanceAs (Decidable (e * e = e ∧ e ≠ 0))

/-- Fintype instance for `nonzeroIdempotents R` when `R` is finite. -/
instance instFintypeNonzeroIdempotents (R : Type*) [MulZeroClass R] [Fintype R] [DecidableEq R] :
    Fintype (nonzeroIdempotents R) := Subtype.fintype _

/-- The set $U(R) = \{u \in R \mid \mathrm{IsUnit}\ u\}$ of unit elements of `R`. -/
def unitSet (R : Type*) [Monoid R] : Set R := {u : R | IsUnit u}

/-- Definitional characterization of `unitSet R`. -/
theorem unitSet_def (R : Type*) [Monoid R] : unitSet R = {u : R | IsUnit u} := rfl

@[simp, grind =] theorem mem_unitSet_iff {R : Type*} [Monoid R] {u : R} :
    u ∈ unitSet R ↔ IsUnit u := Iff.rfl

/-- The set $U'(R) = \{u \in R \mid u^2 = 1\}$ of self-inverse elements of `R`. -/
def selfInverseSet (R : Type*) [Monoid R] : Set R := {u : R | u * u = 1}

/-- Definitional characterization of `selfInverseSet R`. -/
theorem selfInverseSet_def (R : Type*) [Monoid R] :
    selfInverseSet R = {u : R | u * u = 1} := rfl

@[simp, grind =] theorem mem_selfInverseSet_iff {R : Type*} [Monoid R] {u : R} :
    u ∈ selfInverseSet R ↔ u * u = 1 := Iff.rfl

/-- Every self-inverse element is a unit: `selfInverseSet R ⊆ unitSet R`. -/
theorem selfInverseSet_subset_unitSet (R : Type*) [Monoid R] :
    selfInverseSet R ⊆ unitSet R := fun u hu ↦ ⟨⟨u, u, hu, hu⟩, rfl⟩

/-- Decidability of membership in `selfInverseSet R`. -/
instance instDecidablePredMemSelfInverseSet (R : Type*) [Monoid R] [DecidableEq R] :
    DecidablePred (· ∈ selfInverseSet R) := fun u ↦ inferInstanceAs (Decidable (u * u = 1))

/-- Fintype instance for `selfInverseSet R` when `R` is finite. -/
instance instFintypeSelfInverseSet (R : Type*) [Monoid R] [Fintype R] [DecidableEq R] :
    Fintype (selfInverseSet R) := Subtype.fintype _

/-- The set $U''(R) = U(R) \setminus U'(R)$ of non-self-inverse units of `R`. -/
def nonSelfInverseUnits (R : Type*) [Monoid R] : Set R := unitSet R \ selfInverseSet R

/-- Definitional characterization of `nonSelfInverseUnits R`. -/
theorem nonSelfInverseUnits_def (R : Type*) [Monoid R] :
    nonSelfInverseUnits R = unitSet R \ selfInverseSet R := rfl

@[simp, grind =] theorem mem_nonSelfInverseUnits_iff {R : Type*} [Monoid R] {u : R} :
    u ∈ nonSelfInverseUnits R ↔ IsUnit u ∧ u * u ≠ 1 := Iff.rfl

end BasicSets

section Equivs

/-- Equivalence between `unitSet R` and the unit group `Rˣ`. -/
noncomputable def unitSetEquivUnits (R : Type*) [Monoid R] : unitSet R ≃ Rˣ where
  toFun u := u.2.unit
  invFun u := ⟨u.1, u.isUnit⟩
  left_inv u := Subtype.ext u.2.unit_spec
  right_inv _ := Units.ext rfl

@[simp] theorem unitSetEquivUnits_apply_coe (R : Type*) [Monoid R] (u : unitSet R) :
    (unitSetEquivUnits R u : R) = u := u.2.unit_spec

@[simp] theorem unitSetEquivUnits_symm_apply_coe (R : Type*) [Monoid R] (u : Rˣ) :
    ((unitSetEquivUnits R).symm u : R) = u := rfl

/-- Explicit equivalence between `selfInverseSet R` and `{u : Rˣ // u ^ 2 = 1}`. -/
def selfInverseSetEquivUnits (R : Type*) [Monoid R] :
    selfInverseSet R ≃ {u : Rˣ // u ^ 2 = 1} where
  toFun u := ⟨⟨u.1, u.1, u.2, u.2⟩, Units.ext <| by rw [Units.val_pow_eq_pow_val, sq]; exact u.2⟩
  invFun u := ⟨u.1.1, by simpa [sq] using congrArg Units.val u.2⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext <| Units.ext rfl

@[simp] theorem selfInverseSetEquivUnits_apply_coe (R : Type*) [Monoid R]
    (u : selfInverseSet R) : ((selfInverseSetEquivUnits R u).1 : R) = u := rfl

@[simp] theorem selfInverseSetEquivUnits_symm_apply_coe (R : Type*) [Monoid R]
    (u : {u : Rˣ // u ^ 2 = 1}) : ((selfInverseSetEquivUnits R).symm u : R) = u.1 := rfl

/-- Equivalence between `nonSelfInverseUnits R` and `{u : Rˣ // u ^ 2 ≠ 1}`. -/
noncomputable def nonSelfInverseUnitsEquivUnits (R : Type*) [Monoid R] :
    nonSelfInverseUnits R ≃ {u : Rˣ // u ^ 2 ≠ 1} where
  toFun u := ⟨u.2.1.unit, fun h ↦ u.2.2 <| by
    have hv := congrArg Units.val h
    simpa [sq, u.2.1.unit_spec] using hv⟩
  invFun u := ⟨u.1.1, u.1.isUnit, fun h ↦ u.2 <| Units.ext <| by simpa [sq] using h⟩
  left_inv u := Subtype.ext u.2.1.unit_spec
  right_inv _ := Subtype.ext <| Units.ext rfl

@[simp] theorem nonSelfInverseUnitsEquivUnits_apply_coe (R : Type*) [Monoid R]
    (u : nonSelfInverseUnits R) :
    ((nonSelfInverseUnitsEquivUnits R u).1 : R) = u := u.2.1.unit_spec

@[simp] theorem nonSelfInverseUnitsEquivUnits_symm_apply_coe (R : Type*) [Monoid R]
    (u : {u : Rˣ // u ^ 2 ≠ 1}) : ((nonSelfInverseUnitsEquivUnits R).symm u : R) = u.1 := rfl

/-- The number of self-inverse elements does not exceed the number of units. -/
theorem card_selfInverseSet_le_card_units (R : Type*) [Monoid R] [Fintype R] [DecidableEq R]
    [Fintype Rˣ] : Fintype.card (selfInverseSet R) ≤ Fintype.card Rˣ := by
  classical
  calc
    Fintype.card (selfInverseSet R) = Fintype.card {u : Rˣ // u ^ 2 = 1} :=
      Fintype.card_congr (selfInverseSetEquivUnits R)
    _ ≤ Fintype.card Rˣ := Fintype.card_subtype_le _

/-- A ring isomorphism induces a bijection between idempotent sets. -/
def ringEquivIdempotentsEquiv {R S : Type*} [Mul R] [Add R] [Mul S] [Add S] (e : R ≃+* S) :
    idempotents R ≃ idempotents S where
  toFun x := ⟨e x.1, x.2.map e⟩
  invFun y := ⟨e.symm y.1, y.2.map e.symm⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

@[simp] theorem ringEquivIdempotentsEquiv_apply_coe {R S : Type*} [Mul R] [Add R] [Mul S] [Add S]
    (e : R ≃+* S) (x : idempotents R) : (ringEquivIdempotentsEquiv e x : S) = e x := rfl

@[simp] theorem ringEquivIdempotentsEquiv_symm_apply_coe {R S : Type*} [Mul R] [Add R] [Mul S]
    [Add S] (e : R ≃+* S) (y : idempotents S) :
    ((ringEquivIdempotentsEquiv e).symm y : R) = e.symm y := rfl

/-- A ring isomorphism induces a bijection between nonzero idempotent sets. -/
def ringEquivNonzeroIdempotentsEquiv {R S : Type*} [NonUnitalNonAssocSemiring R]
    [NonUnitalNonAssocSemiring S] (e : R ≃+* S) :
    nonzeroIdempotents R ≃ nonzeroIdempotents S where
  toFun x := ⟨e x.1, x.2.1.map e, e.map_ne_zero_iff.mpr x.2.2⟩
  invFun y := ⟨e.symm y.1, y.2.1.map e.symm, e.symm.map_ne_zero_iff.mpr y.2.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

@[simp] theorem ringEquivNonzeroIdempotentsEquiv_apply_coe {R S : Type*}
    [NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S] (e : R ≃+* S)
    (x : nonzeroIdempotents R) :
    (ringEquivNonzeroIdempotentsEquiv e x : S) = e x := rfl

@[simp] theorem ringEquivNonzeroIdempotentsEquiv_symm_apply_coe {R S : Type*}
    [NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S] (e : R ≃+* S)
    (y : nonzeroIdempotents S) :
    ((ringEquivNonzeroIdempotentsEquiv e).symm y : R) = e.symm y := rfl

/-- A ring isomorphism induces a bijection between self-inverse unit sets. -/
def ringEquivSelfInverseSetEquiv {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S) :
    selfInverseSet R ≃ selfInverseSet S where
  toFun u := ⟨e u.1, by rw [mem_selfInverseSet_iff, ← map_mul, u.2, map_one]⟩
  invFun v := ⟨e.symm v.1, by rw [mem_selfInverseSet_iff, ← map_mul, v.2, map_one]⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.1)
  right_inv v := Subtype.ext (e.apply_symm_apply v.1)

@[simp] theorem ringEquivSelfInverseSetEquiv_apply_coe {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) (u : selfInverseSet R) :
    (ringEquivSelfInverseSetEquiv e u : S) = e u := rfl

@[simp] theorem ringEquivSelfInverseSetEquiv_symm_apply_coe {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) (v : selfInverseSet S) :
    ((ringEquivSelfInverseSetEquiv e).symm v : R) = e.symm v := rfl

end Equivs

/-! ### 2. Clean Graphs $Cl(R)$ and $Cl_2(R)$ and Functoriality -/

section CleanGraphDefs

/-- The **clean graph** $Cl(R)$ of a commutative semiring `R`, with vertex set
`idempotents R × Rˣ` and distinct vertices `(e, u)` and `(f, v)` adjacent iff
`e * f = 0` or `u * v = 1`. -/
def cleanGraph (R : Type*) [CommSemiring R] : SimpleGraph (idempotents R × Rˣ) where
  Adj x y := x ≠ y ∧ ((x.1 : R) * (y.1 : R) = 0 ∨ x.2 * y.2 = 1)
  symm := ⟨fun _ _ h ↦
    ⟨h.1.symm, h.2.imp (fun h0 ↦ by rw [mul_comm, h0]) (fun h1 ↦ by rw [mul_comm, h1])⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional characterization of `cleanGraph R`. -/
theorem cleanGraph_def (R : Type*) [CommSemiring R] :
    cleanGraph R =
      { Adj := fun x y ↦ x ≠ y ∧ ((x.1 : R) * (y.1 : R) = 0 ∨ x.2 * y.2 = 1)
        symm := (cleanGraph R).symm
        loopless := (cleanGraph R).loopless } := rfl

@[simp, grind =] theorem cleanGraph_adj {R : Type*} [CommSemiring R]
    (x y : idempotents R × Rˣ) :
    (cleanGraph R).Adj x y ↔ x ≠ y ∧ ((x.1 : R) * (y.1 : R) = 0 ∨ x.2 * y.2 = 1) := Iff.rfl

/-- Adjacency in `cleanGraph R` expressed with unit multiplication coerced into `R`. -/
theorem cleanGraph_adj_iff_coe {R : Type*} [CommSemiring R] (x y : idempotents R × Rˣ) :
    (cleanGraph R).Adj x y ↔
      x ≠ y ∧ ((x.1 : R) * (y.1 : R) = 0 ∨ (x.2 : R) * (y.2 : R) = 1) := by
  simp [cleanGraph_adj, Units.ext_iff]

/-- Decidable adjacency relation on `cleanGraph R`. -/
instance instDecidableRelCleanGraphAdj (R : Type*) [CommSemiring R] [DecidableEq R] :
    DecidableRel (cleanGraph R).Adj := fun x y ↦
  inferInstanceAs (Decidable (x ≠ y ∧ ((x.1 : R) * (y.1 : R) = 0 ∨ x.2 * y.2 = 1)))

/-- The **reduced clean graph** $Cl_2(R)$ of a commutative semiring `R`, with vertex set
`nonzeroIdempotents R × Rˣ` and distinct vertices `(e, u)` and `(f, v)` adjacent iff
`e * f = 0` or `u * v = 1`. -/
def cleanGraph₂ (R : Type*) [CommSemiring R] :
    SimpleGraph (nonzeroIdempotents R × Rˣ) where
  Adj x y := x ≠ y ∧ ((x.1 : R) * (y.1 : R) = 0 ∨ x.2 * y.2 = 1)
  symm := ⟨fun _ _ h ↦
    ⟨h.1.symm, h.2.imp (fun h0 ↦ by rw [mul_comm, h0]) (fun h1 ↦ by rw [mul_comm, h1])⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional characterization of `cleanGraph₂ R`. -/
theorem cleanGraph₂_def (R : Type*) [CommSemiring R] :
    cleanGraph₂ R =
      { Adj := fun x y ↦ x ≠ y ∧ ((x.1 : R) * (y.1 : R) = 0 ∨ x.2 * y.2 = 1)
        symm := (cleanGraph₂ R).symm
        loopless := (cleanGraph₂ R).loopless } := rfl

@[simp, grind =] theorem cleanGraph₂_adj {R : Type*} [CommSemiring R]
    (x y : nonzeroIdempotents R × Rˣ) :
    (cleanGraph₂ R).Adj x y ↔ x ≠ y ∧ ((x.1 : R) * (y.1 : R) = 0 ∨ x.2 * y.2 = 1) := Iff.rfl

/-- Adjacency in `cleanGraph₂ R` expressed with unit multiplication coerced into `R`. -/
theorem cleanGraph₂_adj_iff_coe {R : Type*} [CommSemiring R] (x y : nonzeroIdempotents R × Rˣ) :
    (cleanGraph₂ R).Adj x y ↔
      x ≠ y ∧ ((x.1 : R) * (y.1 : R) = 0 ∨ (x.2 : R) * (y.2 : R) = 1) := by
  simp [cleanGraph₂_adj, Units.ext_iff]

/-- Decidable adjacency relation on `cleanGraph₂ R`. -/
instance instDecidableRelCleanGraph₂Adj (R : Type*) [CommSemiring R] [DecidableEq R] :
    DecidableRel (cleanGraph₂ R).Adj := fun x y ↦
  inferInstanceAs (Decidable (x ≠ y ∧ ((x.1 : R) * (y.1 : R) = 0 ∨ x.2 * y.2 = 1)))

/-- `cleanGraph₂ R` is isomorphic to the induced subgraph of `cleanGraph R` on vertices with
nonzero idempotent coordinate. -/
def cleanGraph₂IsoInduce (R : Type*) [CommSemiring R] :
    cleanGraph₂ R ≃g (cleanGraph R).induce {v : idempotents R × Rˣ | (v.1 : R) ≠ 0} where
  toFun v := ⟨(⟨v.1.1, v.1.2.1⟩, v.2), v.1.2.2⟩
  invFun w := (⟨w.1.1.1, w.1.1.2, w.2⟩, w.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by simp [cleanGraph₂_adj, cleanGraph_adj, Prod.ext_iff, Subtype.ext_iff]

@[simp] theorem cleanGraph₂IsoInduce_apply (R : Type*) [CommSemiring R]
    (v : nonzeroIdempotents R × Rˣ) :
    (cleanGraph₂IsoInduce R v : idempotents R × Rˣ) = (⟨v.1.1, v.1.2.1⟩, v.2) := rfl

@[simp] theorem cleanGraph₂IsoInduce_symm_apply (R : Type*) [CommSemiring R]
    (w : {v : idempotents R × Rˣ | (v.1 : R) ≠ 0}) :
    (cleanGraph₂IsoInduce R).symm w = (⟨w.1.1.1, w.1.1.2, w.2⟩, w.1.2) := rfl

/-- The Sombor index of `cleanGraph₂ R` equals the Sombor index of the corresponding induced
subgraph of `cleanGraph R`. -/
theorem somborIndex_cleanGraph₂_eq_induce (R : Type*) [CommSemiring R] [Fintype R]
    [DecidableEq R] :
    (cleanGraph₂ R).somborIndex =
      ((cleanGraph R).induce {v : idempotents R × Rˣ | (v.1 : R) ≠ 0}).somborIndex := by
  classical
  exact (cleanGraph₂IsoInduce R).somborIndex_eq

/-- A ring isomorphism `e : R ≃+* S` induces a graph isomorphism `cleanGraph R ≃g cleanGraph S`. -/
def cleanGraphIso {R S : Type*} [CommSemiring R] [CommSemiring S] (e : R ≃+* S) :
    cleanGraph R ≃g cleanGraph S where
  toEquiv := Equiv.prodCongr (ringEquivIdempotentsEquiv e) (Units.mapEquiv e.toMulEquiv).toEquiv
  map_rel_iff' {x y} := by
    have heq :
        ((Equiv.prodCongr (ringEquivIdempotentsEquiv e)
            (Units.mapEquiv e.toMulEquiv).toEquiv) x ≠
          (Equiv.prodCongr (ringEquivIdempotentsEquiv e)
            (Units.mapEquiv e.toMulEquiv).toEquiv) y) ↔
        x ≠ y :=
      (Equiv.prodCongr (ringEquivIdempotentsEquiv e)
        (Units.mapEquiv e.toMulEquiv).toEquiv).injective.ne_iff
    have hmul : (e (x.1 : R) * e (y.1 : R) = 0) ↔ ((x.1 : R) * (y.1 : R) = 0) := by
      rw [← map_mul e, e.map_eq_zero_iff]
    have hunit :
        (Units.mapEquiv e.toMulEquiv x.2 * Units.mapEquiv e.toMulEquiv y.2 = 1) ↔
        (x.2 * y.2 = 1) := by
      rw [← map_mul (Units.mapEquiv e.toMulEquiv)]
      exact (Units.mapEquiv e.toMulEquiv).map_eq_one_iff
    simpa [cleanGraph_adj] using and_congr heq (or_congr hmul hunit)

@[simp] theorem cleanGraphIso_apply {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) (x : idempotents R × Rˣ) :
    cleanGraphIso e x = (ringEquivIdempotentsEquiv e x.1, Units.mapEquiv e.toMulEquiv x.2) := rfl

@[simp] theorem cleanGraphIso_symm_apply {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) (y : idempotents S × Sˣ) :
    (cleanGraphIso e).symm y =
      ((ringEquivIdempotentsEquiv e).symm y.1, (Units.mapEquiv e.toMulEquiv).symm y.2) := rfl

/-- A ring isomorphism `e : R ≃+* S` induces a graph isomorphism
`cleanGraph₂ R ≃g cleanGraph₂ S`. -/
def cleanGraph₂Iso {R S : Type*} [CommSemiring R] [CommSemiring S] (e : R ≃+* S) :
    cleanGraph₂ R ≃g cleanGraph₂ S where
  toEquiv :=
    Equiv.prodCongr (ringEquivNonzeroIdempotentsEquiv e) (Units.mapEquiv e.toMulEquiv).toEquiv
  map_rel_iff' {x y} := by
    have heq :
        ((Equiv.prodCongr (ringEquivNonzeroIdempotentsEquiv e)
            (Units.mapEquiv e.toMulEquiv).toEquiv) x ≠
          (Equiv.prodCongr (ringEquivNonzeroIdempotentsEquiv e)
            (Units.mapEquiv e.toMulEquiv).toEquiv) y) ↔
        x ≠ y :=
      (Equiv.prodCongr (ringEquivNonzeroIdempotentsEquiv e)
        (Units.mapEquiv e.toMulEquiv).toEquiv).injective.ne_iff
    have hmul : (e (x.1 : R) * e (y.1 : R) = 0) ↔ ((x.1 : R) * (y.1 : R) = 0) := by
      rw [← map_mul e, e.map_eq_zero_iff]
    have hunit :
        (Units.mapEquiv e.toMulEquiv x.2 * Units.mapEquiv e.toMulEquiv y.2 = 1) ↔
        (x.2 * y.2 = 1) := by
      rw [← map_mul (Units.mapEquiv e.toMulEquiv)]
      exact (Units.mapEquiv e.toMulEquiv).map_eq_one_iff
    simpa [cleanGraph₂_adj] using and_congr heq (or_congr hmul hunit)

@[simp] theorem cleanGraph₂Iso_apply {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) (x : nonzeroIdempotents R × Rˣ) :
    cleanGraph₂Iso e x =
      (ringEquivNonzeroIdempotentsEquiv e x.1, Units.mapEquiv e.toMulEquiv x.2) := rfl

@[simp] theorem cleanGraph₂Iso_symm_apply {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) (y : nonzeroIdempotents S × Sˣ) :
    (cleanGraph₂Iso e).symm y =
      ((ringEquivNonzeroIdempotentsEquiv e).symm y.1, (Units.mapEquiv e.toMulEquiv).symm y.2) :=
  rfl

/-- Ring isomorphisms preserve the Sombor index of `cleanGraph`. -/
theorem somborIndex_cleanGraph_eq {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] (e : R ≃+* S) :
    (cleanGraph R).somborIndex = (cleanGraph S).somborIndex :=
  (cleanGraphIso e).somborIndex_eq

/-- Ring isomorphisms preserve the Sombor index of `cleanGraph₂`. -/
theorem somborIndex_cleanGraph₂_eq {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] (e : R ≃+* S) :
    (cleanGraph₂ R).somborIndex = (cleanGraph₂ S).somborIndex :=
  (cleanGraph₂Iso e).somborIndex_eq

end CleanGraphDefs

end Papers.arxiv_2505_10090
