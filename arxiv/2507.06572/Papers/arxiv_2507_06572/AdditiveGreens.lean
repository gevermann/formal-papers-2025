module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajlaxmi Mukherjee, Tuhin Manna, Kamalika
   Chakraborty, Sujit Kumar Sardar, "On Union of Regular Near-rings", arXiv:2507.06572,
   https://arxiv.org/abs/2507.06572. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Nearring.Basic
public import PaperLib.GroupTheory.Semigroup.CliffordNormal
public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import PaperLib.GroupTheory.Semigroup.SemilatticeDecomposition
public import Papers.arxiv_2507_06572.Defs

/-!
# Additive Green's Relations, Additive Regularity, and Note 2.2 (`arXiv:2507.06572`)

This module develops the additive semigroup and near-ring foundations for Rajlaxmi Mukherjee,
Tuhin Manna, Kamalika Chakraborty, and Sujit Kumar Sardar, *On Union of Regular Near-rings*
(`arXiv:2507.06572`, Section 2), bridging `Papers.arxiv_2507_06572.Defs` to canonical Mathlib
and `PaperLib` carriers under standard Lean axioms:

- **Additive Green's relations (`Notations 2.3(iii)–(iv)`)**: `equivalence_greensAddH`,
  `greensHClass_eq_iff`, `greensHClass_disjoint_or_eq`, and bridges `greensAddL_iff_greenL`,
  `greensAddR_iff_greenR`, `greensAddH_iff_greenH`, and `greensAddJ_iff_greenJ`.
- **Additive regularity and $\mathcal{H}^+$-class group structure (`Definition 2.1`,
  `Notations 2.3(v)`)**: `greensHClass_group_structure`, `existsUnique_addGroupInverse`,
  `greensHClassZero` ($0_{\mathcal{H}^+_a}$), `greensHClassAddGroup`, and bridges to
  `Semigroup.IsRegular`, `Semigroup.HasUniqueInverses`, `Semigroup.IsUnionOfGroups`,
  `AddInverseSemigroup`, and `AddInverseSemigroup.IsAddCliffordSemigroup`.
- **Note 2.2**: `note_2_2_nearring_additive_properties` and its five components.
-/

public section

namespace Papers.arxiv_2507_06572

section AdditiveGreens

variable {S : Type*} [AddSemigroup S]

/-- Reflexivity of $\mathcal{L}^+$. -/
lemma greensAddL_refl (a : S) : GreensAddL a a := ⟨Or.inl rfl, Or.inl rfl⟩

/-- Symmetry of $\mathcal{L}^+$. -/
lemma GreensAddL.symm {a b : S} (h : GreensAddL a b) : GreensAddL b a := ⟨h.2, h.1⟩

/-- Transitivity of $\mathcal{L}^+$. -/
lemma GreensAddL.trans {a b c : S} (hab : GreensAddL a b) (hbc : GreensAddL b c) :
    GreensAddL a c :=
  ⟨hab.1.elim (fun h ↦ h ▸ hbc.1) fun ⟨x, hx⟩ ↦
      hbc.1.elim (fun h ↦ Or.inr ⟨x, h ▸ hx⟩) fun ⟨y, hy⟩ ↦
        Or.inr ⟨y + x, (add_assoc y x a).trans (hy ▸ congrArg (y + ·) hx)⟩,
   hbc.2.elim (fun h ↦ h ▸ hab.2) fun ⟨y, hy⟩ ↦
      hab.2.elim (fun h ↦ Or.inr ⟨y, h ▸ hy⟩) fun ⟨x, hx⟩ ↦
        Or.inr ⟨x + y, (add_assoc x y c).trans (hx ▸ congrArg (x + ·) hy)⟩⟩

/-- Reflexivity of $\mathcal{R}^+$. -/
lemma greensAddR_refl (a : S) : GreensAddR a a := ⟨Or.inl rfl, Or.inl rfl⟩

/-- Symmetry of $\mathcal{R}^+$. -/
lemma GreensAddR.symm {a b : S} (h : GreensAddR a b) : GreensAddR b a := ⟨h.2, h.1⟩

/-- Transitivity of $\mathcal{R}^+$. -/
lemma GreensAddR.trans {a b c : S} (hab : GreensAddR a b) (hbc : GreensAddR b c) :
    GreensAddR a c :=
  ⟨hab.1.elim (fun h ↦ h ▸ hbc.1) fun ⟨x, hx⟩ ↦
      hbc.1.elim (fun h ↦ Or.inr ⟨x, h ▸ hx⟩) fun ⟨y, hy⟩ ↦
        Or.inr ⟨x + y, (add_assoc a x y).symm.trans (hy ▸ congrArg (· + y) hx)⟩,
   hbc.2.elim (fun h ↦ h ▸ hab.2) fun ⟨y, hy⟩ ↦
      hab.2.elim (fun h ↦ Or.inr ⟨y, h ▸ hy⟩) fun ⟨x, hx⟩ ↦
        Or.inr ⟨y + x, (add_assoc c y x).symm.trans (hx ▸ congrArg (· + x) hy)⟩⟩

/-- Reflexivity of $\mathcal{H}^+$. -/
lemma greensAddH_refl (a : S) : GreensAddH a a := ⟨greensAddL_refl a, greensAddR_refl a⟩

/-- Symmetry of $\mathcal{H}^+$. -/
lemma GreensAddH.symm {a b : S} (h : GreensAddH a b) : GreensAddH b a := ⟨h.1.symm, h.2.symm⟩

/-- Transitivity of $\mathcal{H}^+$. -/
lemma GreensAddH.trans {a b c : S} (hab : GreensAddH a b) (hbc : GreensAddH b c) :
    GreensAddH a c := ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

/-- Equivalence relation instance for $\mathcal{H}^+$. -/
theorem equivalence_greensAddH : Equivalence (GreensAddH (S := S)) where
  refl := greensAddH_refl
  symm h := h.symm
  trans h1 h2 := h1.trans h2

/-- Self-membership of `a` in its $\mathcal{H}^+$-class. -/
lemma mem_greensHClass_self (a : S) : a ∈ greensHClass a := greensAddH_refl a

/-- Two $\mathcal{H}^+$-classes coincide if and only if their representatives are
$\mathcal{H}^+$-related. -/
theorem greensHClass_eq_iff {a b : S} :
    greensHClass a = greensHClass b ↔ GreensAddH a b := by
  refine ⟨fun h ↦ mem_greensHClass_iff.mp (h ▸ mem_greensHClass_self b), fun hab ↦ ?_⟩
  ext x
  rw [mem_greensHClass_iff, mem_greensHClass_iff]
  exact ⟨fun hx ↦ hab.symm.trans hx, fun hx ↦ hab.trans hx⟩

/-- Distinct $\mathcal{H}^+$-classes are disjoint. -/
theorem greensHClass_disjoint_or_eq (a b : S) :
    Disjoint (greensHClass a) (greensHClass b) ∨ greensHClass a = greensHClass b := by
  by_cases h : GreensAddH a b
  · exact Or.inr (greensHClass_eq_iff.mpr h)
  · exact Or.inl (Set.disjoint_left.mpr fun x hxa hxb ↦
      h ((mem_greensHClass_iff.mp hxa).trans (mem_greensHClass_iff.mp hxb).symm))

private lemma greenLLE_ofAdd_iff {a b : S} :
    Semigroup.GreenLLE (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      b = a ∨ ∃ x : S, x + b = a :=
  ⟨fun ⟨u, hu⟩ ↦ WithOne.cases_on u
      (fun h ↦ Or.inl (Multiplicative.ofAdd.injective (WithOne.coe_inj.mp
        ((one_mul _).symm.trans h))))
      (fun x h ↦ Or.inr ⟨x.toAdd, Multiplicative.ofAdd.injective
        (WithOne.coe_inj.mp ((WithOne.coe_mul x _).trans h))⟩) hu,
   fun h ↦ h.elim (fun hEq ↦ hEq ▸ Semigroup.GreenLLE.refl _) fun ⟨x, hx⟩ ↦
      ⟨↑(Multiplicative.ofAdd x), by rw [← WithOne.coe_mul, ← ofAdd_add, hx]⟩⟩

private lemma greenRLE_ofAdd_iff {a b : S} :
    Semigroup.GreenRLE (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      b = a ∨ ∃ x : S, b + x = a :=
  ⟨fun ⟨u, hu⟩ ↦ WithOne.cases_on u
      (fun h ↦ Or.inl (Multiplicative.ofAdd.injective (WithOne.coe_inj.mp
        ((mul_one _).symm.trans h))))
      (fun x h ↦ Or.inr ⟨x.toAdd, Multiplicative.ofAdd.injective
        (WithOne.coe_inj.mp ((WithOne.coe_mul _ x).trans h))⟩) hu,
   fun h ↦ h.elim (fun hEq ↦ hEq ▸ Semigroup.GreenRLE.refl _) fun ⟨x, hx⟩ ↦
      ⟨↑(Multiplicative.ofAdd x), by rw [← WithOne.coe_mul, ← ofAdd_add, hx]⟩⟩

private lemma greenJLE_ofAdd_iff {a b : S} :
    Semigroup.GreenJLE (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      b = a ∨ (∃ x : S, x + b = a) ∨ (∃ y : S, b + y = a) ∨ ∃ x y : S, x + b + y = a := by
  refine ⟨fun ⟨u, v, huv⟩ ↦ WithOne.cases_on u
      (fun h ↦ WithOne.cases_on v
        (fun h1 ↦ Or.inl (Multiplicative.ofAdd.injective (WithOne.coe_inj.mp
          (by simpa only [one_mul, mul_one] using h1))))
        (fun y h1 ↦ Or.inr (Or.inr (Or.inl ⟨y.toAdd, Multiplicative.ofAdd.injective
          (WithOne.coe_inj.mp ((WithOne.coe_mul _ y).trans ((one_mul _).symm.trans h1)))⟩))) h)
      (fun x h ↦ WithOne.cases_on v
        (fun h1 ↦ Or.inr (Or.inl ⟨x.toAdd, Multiplicative.ofAdd.injective
          (WithOne.coe_inj.mp ((WithOne.coe_mul x _).trans ((mul_one _).symm.trans h1)))⟩))
        (fun y h1 ↦ Or.inr (Or.inr (Or.inr ⟨x.toAdd, y.toAdd, Multiplicative.ofAdd.injective
          (WithOne.coe_inj.mp (by rw [← WithOne.coe_mul, ← WithOne.coe_mul] at h1; exact h1))⟩)))
        h) huv, ?_⟩
  rintro (rfl | ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨x, y, rfl⟩)
  · exact Semigroup.GreenJLE.refl _
  · exact ⟨↑(Multiplicative.ofAdd x), 1, by rw [mul_one, ← WithOne.coe_mul, ← ofAdd_add]⟩
  · exact ⟨1, ↑(Multiplicative.ofAdd y), by rw [one_mul, ← WithOne.coe_mul, ← ofAdd_add]⟩
  · exact ⟨↑(Multiplicative.ofAdd x), ↑(Multiplicative.ofAdd y), by
      rw [← WithOne.coe_mul, ← WithOne.coe_mul, ← ofAdd_add, ← ofAdd_add]⟩

/-- Bridge between `GreensAddL` and `Semigroup.GreenL` on `Multiplicative S`. -/
theorem greensAddL_iff_greenL {a b : S} : GreensAddL a b ↔
    Semigroup.GreenL (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) := by
  rw [greensAddL_iff, Semigroup.greenL_iff, greenLLE_ofAdd_iff, greenLLE_ofAdd_iff, and_comm]

/-- Bridge between `GreensAddR` and `Semigroup.GreenR` on `Multiplicative S`. -/
theorem greensAddR_iff_greenR {a b : S} : GreensAddR a b ↔
    Semigroup.GreenR (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) := by
  rw [greensAddR_iff, Semigroup.greenR_iff, greenRLE_ofAdd_iff, greenRLE_ofAdd_iff, and_comm]

/-- Bridge between `GreensAddH` and `Semigroup.GreenH` on `Multiplicative S`. -/
theorem greensAddH_iff_greenH {a b : S} : GreensAddH a b ↔
    Semigroup.GreenH (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) := by
  rw [greensAddH_iff, Semigroup.greenH_iff, greensAddL_iff_greenL, greensAddR_iff_greenR]

/-- Bridge between `GreensAddJ` and `Semigroup.GreenJ` on `Multiplicative S`. -/
theorem greensAddJ_iff_greenJ {a b : S} : GreensAddJ a b ↔
    Semigroup.GreenJ (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) := by
  rw [greensAddJ_iff, Semigroup.greenJ_iff, greenJLE_ofAdd_iff, greenJLE_ofAdd_iff, and_comm]

end AdditiveGreens

section AdditiveRegularity

variable {S : Type*} [AddSemigroup S]

/-- Every additively completely regular semigroup is additively regular. -/
theorem IsAddCompletelyRegular.isAddRegular (h : IsAddCompletelyRegular S) : IsAddRegular S :=
  fun a ↦ let ⟨x, hx, _⟩ := h a; ⟨x, hx⟩

/-- Bridge between `IsAddRegular` and `Semigroup.IsRegular` on `Multiplicative S`. -/
theorem isAddRegular_iff_semigroupIsRegular :
    IsAddRegular S ↔ Semigroup.IsRegular (Multiplicative S) := by
  rw [isAddRegular_iff, Semigroup.isRegular_iff]
  exact ⟨fun h a ↦ let ⟨x, hx⟩ := h a.toAdd
      ⟨Multiplicative.ofAdd x, isInnerInverse_iff.mpr (congrArg Multiplicative.ofAdd hx)⟩,
    fun h a ↦ let ⟨x, hx⟩ := h (Multiplicative.ofAdd a)
      ⟨x.toAdd, congrArg Multiplicative.toAdd hx⟩⟩

/-- Bridge between `IsAddInverse` and `Semigroup.HasUniqueInverses` on `Multiplicative S`. -/
theorem isAddInverse_iff_hasUniqueInverses :
    IsAddInverse S ↔ Semigroup.HasUniqueInverses (Multiplicative S) := by
  rw [isAddInverse_iff, Semigroup.hasUniqueInverses_iff_isRegular_and_comm,
    isAddRegular_iff_semigroupIsRegular]
  exact and_congr_right fun _ ↦
    ⟨fun h e f he hf ↦ congrArg Multiplicative.ofAdd
        (h e.toAdd f.toAdd (congrArg Multiplicative.toAdd he) (congrArg Multiplicative.toAdd hf)),
     fun h e f he hf ↦ congrArg Multiplicative.toAdd
        (h (congrArg Multiplicative.ofAdd he) (congrArg Multiplicative.ofAdd hf))⟩

/-- Bridge between `IsAddClifford` and `IsMulClifford` on `Multiplicative S`. -/
theorem isAddClifford_iff_isMulClifford :
    IsAddClifford S ↔ IsMulClifford (Multiplicative S) :=
  and_congr
    ⟨fun h a ↦ let ⟨x, h1, h2⟩ := h a.toAdd
        ⟨Multiplicative.ofAdd x, congrArg Multiplicative.ofAdd h1,
          congrArg Multiplicative.ofAdd h2⟩,
     fun h a ↦ let ⟨x, h1, h2⟩ := h (Multiplicative.ofAdd a)
        ⟨x.toAdd, congrArg Multiplicative.toAdd h1, congrArg Multiplicative.toAdd h2⟩⟩
    ⟨fun h e f he hf ↦ congrArg Multiplicative.ofAdd
        (h e.toAdd f.toAdd (congrArg Multiplicative.toAdd he) (congrArg Multiplicative.toAdd hf)),
     fun h e f he hf ↦ congrArg Multiplicative.toAdd
        (h (Multiplicative.ofAdd e) (Multiplicative.ofAdd f)
          (congrArg Multiplicative.ofAdd he) (congrArg Multiplicative.ofAdd hf))⟩

/-- Every additively Clifford semigroup is additively inverse. -/
theorem IsAddClifford.isAddInverse (h : IsAddClifford S) : IsAddInverse S :=
  ⟨h.1.isAddRegular, h.2⟩

/-- If $a + x + a = a$ and $a + x = x + a$, then $e = a + x$ is an additive idempotent in
$\mathcal{H}^+_a$ and $e + a = a = a + e$. -/
lemma add_self_inv_properties {a x : S} (h1 : a + x + a = a) (h2 : a + x = x + a) :
    a + x ∈ addIdempotents S ∧ a + x ∈ greensHClass a ∧
    (a + x) + a = a ∧ a + (a + x) = a := by
  have hae : a + (a + x) = a := by rw [h2, ← add_assoc, h1]
  rw [mem_addIdempotents_iff, mem_greensHClass_iff, greensAddH_iff, greensAddL_iff, greensAddR_iff]
  exact ⟨by rw [← add_assoc, h1], ⟨⟨Or.inr ⟨x, h2.symm⟩, Or.inr ⟨a, hae⟩⟩,
    ⟨Or.inr ⟨x, rfl⟩, Or.inr ⟨a, h1⟩⟩⟩, h1, hae⟩

/-- If $a + x + a = a$ and $a + x = x + a$, then $y = x + a + x$ satisfies $a + y + a = a$,
$y + a + y = y$, $a + y = y + a = a + x$, and $y \in \mathcal{H}^+_a$. -/
lemma balanced_add_inv {a x : S} (h1 : a + x + a = a) (h2 : a + x = x + a) :
    let y := x + a + x
    a + y + a = a ∧ y + a + y = y ∧ a + y = y + a ∧ a + y = a + x ∧ y ∈ greensHClass a := by
  dsimp only
  have ay : a + (x + a + x) = a + x := by rw [← add_assoc, ← add_assoc, h1]
  have ya : (x + a + x) + a = a + x := by
    rw [add_assoc, add_assoc, ← add_assoc a x a, h1, h2]
  have hae := (add_self_inv_properties h1 h2).2.2.2
  have yay : (x + a + x) + a + (x + a + x) = x + a + x := by
    calc (x + a + x) + a + (x + a + x) = (a + x) + (x + a) + x := by
          rw [ya, ← add_assoc (a + x) (x + a) x]
      _ = x + (a + (a + x)) + x := by rw [h2, add_assoc x a (x + a), ← h2]
      _ = x + a + x := by rw [hae]
  have hyH : x + a + x ∈ greensHClass a := by
    rw [mem_greensHClass_iff, greensAddH_iff, greensAddL_iff, greensAddR_iff]
    exact ⟨⟨Or.inr ⟨x + x, (add_assoc x x a).trans
          ((congrArg (x + ·) h2.symm).trans (add_assoc x a x).symm)⟩,
        Or.inr ⟨a + a, by rw [add_assoc, ay, hae]⟩⟩,
      ⟨Or.inr ⟨x + x, (add_assoc a x x).symm.trans (congrArg (· + x) h2)⟩,
        Or.inr ⟨a + a, (add_assoc (x + a + x) a a).symm.trans ((congrArg (· + a) ya).trans h1)⟩⟩⟩
  exact ⟨by rw [ay, h1], yay, ay.trans ya.symm, ay, hyH⟩

/-- An additive idempotent $e \in E^+(S)$ acts as a two-sided identity on its
$\mathcal{H}^+$-class. -/
lemma addIdempotent_id_on_greensHClass {e b : S} (he : e + e = e) (hb : b ∈ greensHClass e) :
    e + b = b ∧ b + e = b := by
  rw [mem_greensHClass_iff, greensAddH_iff, greensAddL_iff, greensAddR_iff] at hb
  exact ⟨hb.2.1.elim (fun h ↦ h ▸ he) fun ⟨u, hu⟩ ↦ hu ▸ by rw [← add_assoc, he],
    hb.1.1.elim (fun h ↦ h ▸ he) fun ⟨u, hu⟩ ↦ hu ▸ by rw [add_assoc, he]⟩

/-- An $\mathcal{H}^+$-class contains at most one additive idempotent. -/
theorem unique_addIdempotent_in_greensHClass {a e f : S}
    (heH : e ∈ greensHClass a) (he : e + e = e)
    (hfH : f ∈ greensHClass a) (hf : f + f = f) : e = f := by
  rw [mem_greensHClass_iff] at heH hfH
  exact (addIdempotent_id_on_greensHClass hf (mem_greensHClass_iff.mpr
    (hfH.symm.trans heH))).1.symm.trans (addIdempotent_id_on_greensHClass he
    (mem_greensHClass_iff.mpr (heH.symm.trans hfH))).2

/-- In an additively completely regular semigroup $(S, +)$, every $\mathcal{H}^+$-class
$\mathcal{H}^+_a$ is closed under addition and forms a group with identity $e_a = a + x$
(for any $x$ with $a + x + a = a$ and $a + x = x + a$). -/
theorem greensHClass_group_structure (hcr : IsAddCompletelyRegular S) (a : S) :
    ∃ e ∈ greensHClass a,
      e + e = e ∧
      (∀ b ∈ greensHClass a, ∀ c ∈ greensHClass a, b + c ∈ greensHClass a) ∧
      (∀ b ∈ greensHClass a, e + b = b ∧ b + e = b) ∧
      (∀ b ∈ greensHClass a, ∃ b' ∈ greensHClass a, b + b' = e ∧ b' + b = e) := by
  obtain ⟨x, hx1, hx2⟩ := hcr a
  obtain ⟨hidem, heH, _, _⟩ := add_self_inv_properties hx1 hx2
  rw [mem_addIdempotents_iff] at hidem
  have heH' : GreensAddH a (a + x) := mem_greensHClass_iff.mp heH
  have hid : ∀ b ∈ greensHClass a, (a + x) + b = b ∧ b + (a + x) = b := fun b hb ↦
    addIdempotent_id_on_greensHClass hidem
      (mem_greensHClass_iff.mpr (heH'.symm.trans (mem_greensHClass_iff.mp hb)))
  have hinv : ∀ b ∈ greensHClass a, ∃ b' ∈ greensHClass a, b + b' = a + x ∧ b' + b = a + x := by
    intro b hb
    obtain ⟨y, hy1, hy2⟩ := hcr b
    obtain ⟨hfidem, hfHb, _, _⟩ := add_self_inv_properties hy1 hy2
    rw [mem_addIdempotents_iff] at hfidem
    have hef := unique_addIdempotent_in_greensHClass heH hidem (mem_greensHClass_iff.mpr
      ((mem_greensHClass_iff.mp hb).trans (mem_greensHClass_iff.mp hfHb))) hfidem
    obtain ⟨_, _, hby_comm, hby_eq, hyHb⟩ := balanced_add_inv hy1 hy2
    exact ⟨y + b + y, mem_greensHClass_iff.mpr ((mem_greensHClass_iff.mp hb).trans
      (mem_greensHClass_iff.mp hyHb)), hby_eq.trans hef.symm,
      hby_comm.symm.trans (hby_eq.trans hef.symm)⟩
  refine ⟨a + x, heH, hidem, fun b hb c hc ↦ ?_, hid, hinv⟩
  obtain ⟨b', _, hbb', hb'b⟩ := hinv b hb
  obtain ⟨c', _, hcc', hc'c⟩ := hinv c hc
  exact mem_greensHClass_iff.mpr (heH'.trans (greensAddH_iff.mpr
    ⟨⟨Or.inr ⟨b + c, by rw [add_assoc, (hid c hc).2]⟩,
      Or.inr ⟨c' + b', by rw [add_assoc, ← add_assoc b' b c, hb'b, (hid c hc).1, hc'c]⟩⟩,
     ⟨Or.inr ⟨b + c, by rw [← add_assoc, (hid b hb).1]⟩,
      Or.inr ⟨c' + b', by rw [← add_assoc, add_assoc b c c', hcc', (hid b hb).2, hbb']⟩⟩⟩))

/-- In an additively completely regular semigroup, each $a \in S$ has a unique element
$a^* \in \mathcal{H}^+_a$ satisfying $a + a^* + a = a$ and $a + a^* = a^* + a$. -/
theorem existsUnique_addGroupInverse (hcr : IsAddCompletelyRegular S) (a : S) :
    ∃! x ∈ greensHClass a, a + x + a = a ∧ a + x = x + a := by
  obtain ⟨x0, hx0_1, hx0_2⟩ := hcr a
  obtain ⟨_, _, hy_comm, hy_eq, hyH⟩ := balanced_add_inv hx0_1 hx0_2
  refine ⟨x0 + a + x0, ⟨hyH, by rw [hy_eq, hx0_1], hy_comm⟩, ?_⟩
  rintro z ⟨hzH, hz1, hz2⟩
  obtain ⟨hzidem, hzidH, _, _⟩ := add_self_inv_properties hz1 hz2
  obtain ⟨hyidem, hyidH, _, _⟩ := add_self_inv_properties (by rw [hy_eq, hx0_1]) hy_comm
  rw [mem_addIdempotents_iff] at hzidem hyidem
  have hid_eq := unique_addIdempotent_in_greensHClass hzidH hzidem hyidH hyidem
  have hz_abs := (addIdempotent_id_on_greensHClass hzidem (mem_greensHClass_iff.mpr
    ((mem_greensHClass_iff.mp hzidH).symm.trans (mem_greensHClass_iff.mp hzH)))).2
  have hy_abs := (addIdempotent_id_on_greensHClass hyidem (mem_greensHClass_iff.mpr
    ((mem_greensHClass_iff.mp hyidH).symm.trans (mem_greensHClass_iff.mp hyH)))).1
  calc z = z + (a + z) := hz_abs.symm
    _ = (z + a) + (x0 + a + x0) := by rw [hid_eq, ← add_assoc]
    _ = (a + (x0 + a + x0)) + (x0 + a + x0) := by rw [← hz2, hid_eq]
    _ = x0 + a + x0 := hy_abs

/-- Bridge between `IsAddCompletelyRegular S` and
`Semigroup.IsUnionOfGroups (Multiplicative S)`. -/
theorem isAddCompletelyRegular_iff_isUnionOfGroups :
    IsAddCompletelyRegular S ↔ Semigroup.IsUnionOfGroups (Multiplicative S) := by
  rw [isAddCompletelyRegular_iff, Semigroup.isUnionOfGroups_iff_forall_exists_comm_inverse]
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨x0, hx1, hx2⟩ := h a.toAdd
    obtain ⟨aya, yay, ay_comm, _, _⟩ := balanced_add_inv hx1 hx2
    exact ⟨Multiplicative.ofAdd (x0 + a.toAdd + x0), congrArg Multiplicative.ofAdd aya,
      congrArg Multiplicative.ofAdd yay, congrArg Multiplicative.ofAdd ay_comm⟩
  · obtain ⟨x, haxa, _, hcomm⟩ := h (Multiplicative.ofAdd a)
    exact ⟨x.toAdd, congrArg Multiplicative.toAdd haxa, congrArg Multiplicative.toAdd hcomm⟩

@[reducible] private def addInverseSemigroupWithAdd (instS : AddSemigroup S)
    (inst : AddInverseSemigroup S) (h_eq : inst.toAddSemigroup = instS) :
    AddInverseSemigroup S :=
  { toAddSemigroup := instS, neg := inst.neg, sub := inst.sub,
    sub_eq_add_neg := fun a b ↦ h_eq ▸ inst.sub_eq_add_neg a b, neg_neg := inst.neg_neg,
    neg_add_rev := fun a b ↦ h_eq ▸ inst.neg_add_rev a b,
    add_neg_add_self := fun a ↦ h_eq ▸ inst.add_neg_add_self a,
    add_comm_of_idempotent := fun {_ _} he hf ↦
      h_eq ▸ inst.add_comm_of_idempotent (h_eq ▸ he) (h_eq ▸ hf) }

/-- Bridge between `IsAddInverse S` and the existence of a compatible `AddInverseSemigroup S`
structure extending the given `AddSemigroup S`. -/
theorem isAddInverse_iff_nonempty_addInverseSemigroup :
    IsAddInverse S ↔
      Nonempty { inst : AddInverseSemigroup S // inst.toAddSemigroup = ‹AddSemigroup S› } :=
  ⟨fun h ↦ ⟨⟨@instAddInverseSemigroupAdditive (Multiplicative S)
      (isAddInverse_iff_hasUniqueInverses.mp h).toInverseSemigroup, rfl⟩⟩,
   fun ⟨⟨inst, h_eq⟩⟩ ↦ isAddInverse_iff_hasUniqueInverses.mpr
      (@InverseSemigroup.hasUniqueInverses (Multiplicative S) (@instInverseSemigroupMultiplicative S
        (addInverseSemigroupWithAdd ‹AddSemigroup S› inst h_eq)))⟩

/-- Bridge between `IsAddClifford S` and the existence of a compatible `AddInverseSemigroup S`
satisfying `AddInverseSemigroup.IsAddCliffordSemigroup`. -/
theorem isAddClifford_iff_exists_isAddCliffordSemigroup :
    IsAddClifford S ↔
      ∃ inst : AddInverseSemigroup S,
        inst.toAddSemigroup = ‹AddSemigroup S› ∧
          @AddInverseSemigroup.IsAddCliffordSemigroup S inst := by
  constructor
  · intro hC
    obtain ⟨⟨inst, h_eq⟩⟩ := isAddInverse_iff_nonempty_addInverseSemigroup.mp hC.isAddInverse
    let inst' := addInverseSemigroupWithAdd ‹AddSemigroup S› inst h_eq
    let instMul := @instInverseSemigroupMultiplicative S inst'
    refine ⟨inst', rfl, (@AddInverseSemigroup.isAddCliffordSemigroup_iff_multiplicative S inst').mpr
      (((@Semigroup.isCliffordSemigroup_tfae (Multiplicative S) instMul).out 2 1).mp fun x ↦ ?_)⟩
    obtain ⟨y0, hy1, hy2⟩ := hC.1 x.toAdd
    obtain ⟨aya, yay, ay_comm, _, _⟩ := balanced_add_inv hy1 hy2
    rw [← (@InverseSemigroup.isSemigroupInverse_iff_eq_star (Multiplicative S) instMul
      x (Multiplicative.ofAdd (y0 + x.toAdd + y0))).mp
      ⟨congrArg Multiplicative.ofAdd aya, congrArg Multiplicative.ofAdd yay⟩]
    exact congrArg Multiplicative.ofAdd ay_comm
  · rintro ⟨inst, h_eq, hCl⟩
    let inst' := addInverseSemigroupWithAdd ‹AddSemigroup S› inst h_eq
    have hCl' : @AddInverseSemigroup.IsAddCliffordSemigroup S inst' := by
      cases inst; cases h_eq; exact hCl
    exact ⟨fun a ↦ ⟨@Neg.neg S inst'.toNeg a, @AddInverseSemigroup.add_neg_add_self S inst' a,
      (@AddInverseSemigroup.idem_eq_add_neg S inst' a).symm.trans
        (@AddInverseSemigroup.IsAddCliffordSemigroup.idem_eq_neg_add S inst' hCl' a)⟩,
      (isAddInverse_iff_nonempty_addInverseSemigroup.mpr ⟨⟨inst', rfl⟩⟩).2⟩

/-- The identity element $0_{\mathcal{H}^+_a}$ of the additive group $(\mathcal{H}^+_a, +)$ in an
additively completely regular semigroup (`Notations 2.3(v)`). -/
noncomputable def greensHClassZero (hcr : IsAddCompletelyRegular S) (a : S) : S :=
  a + (existsUnique_addGroupInverse hcr a).choose

/-- `greensHClassZero hcr a` belongs to $\mathcal{H}^+_a$. -/
lemma greensHClassZero_mem (hcr : IsAddCompletelyRegular S) (a : S) :
    greensHClassZero hcr a ∈ greensHClass a :=
  (add_self_inv_properties (existsUnique_addGroupInverse hcr a).choose_spec.1.2.1
    (existsUnique_addGroupInverse hcr a).choose_spec.1.2.2).2.1

/-- `a` and `greensHClassZero hcr a` are $\mathcal{H}^+$-related. -/
@[simp]
lemma greensAddH_greensHClassZero (hcr : IsAddCompletelyRegular S) (a : S) :
    GreensAddH a (greensHClassZero hcr a) :=
  mem_greensHClass_iff.mp (greensHClassZero_mem hcr a)

/-- `greensHClassZero hcr a` is an additive idempotent. -/
@[simp]
lemma greensHClassZero_add_self (hcr : IsAddCompletelyRegular S) (a : S) :
    greensHClassZero hcr a + greensHClassZero hcr a = greensHClassZero hcr a :=
  (add_self_inv_properties (existsUnique_addGroupInverse hcr a).choose_spec.1.2.1
    (existsUnique_addGroupInverse hcr a).choose_spec.1.2.2).1

private lemma greensHClassZero_rel {hcr : IsAddCompletelyRegular S} {a b : S}
    (hb : b ∈ greensHClass a) : b ∈ greensHClass (greensHClassZero hcr a) :=
  mem_greensHClass_iff.mpr ((mem_greensHClass_iff.mp (greensHClassZero_mem hcr a)).symm.trans
    (mem_greensHClass_iff.mp hb))

/-- `greensHClassZero hcr a` acts as a left identity on $\mathcal{H}^+_a$. -/
lemma greensHClassZero_add (hcr : IsAddCompletelyRegular S) {a b : S} (hb : b ∈ greensHClass a) :
    greensHClassZero hcr a + b = b :=
  (addIdempotent_id_on_greensHClass (greensHClassZero_add_self hcr a) (greensHClassZero_rel hb)).1

/-- `greensHClassZero hcr a` acts as a right identity on $\mathcal{H}^+_a$. -/
lemma add_greensHClassZero (hcr : IsAddCompletelyRegular S) {a b : S} (hb : b ∈ greensHClass a) :
    b + greensHClassZero hcr a = b :=
  (addIdempotent_id_on_greensHClass (greensHClassZero_add_self hcr a) (greensHClassZero_rel hb)).2

/-- The additive group structure $(\mathcal{H}^+_a, +)$ on each $\mathcal{H}^+$-class of an
additively completely regular semigroup (`Notations 2.3(v)`). -/
@[instance_reducible]
noncomputable def greensHClassAddGroup (hcr : IsAddCompletelyRegular S) (a : S) :
    AddGroup (greensHClass a) :=
  let add_mem : ∀ {b c : S}, b ∈ greensHClass a → c ∈ greensHClass a → b + c ∈ greensHClass a :=
    fun {b c} hb hc ↦ (greensHClass_group_structure hcr a).choose_spec.2.2.1 b hb c hc
  let invOf : greensHClass a → greensHClass a := fun x ↦
    ⟨(existsUnique_addGroupInverse hcr x.1).choose, mem_greensHClass_iff.mpr
      ((mem_greensHClass_iff.mp x.2).trans
        (mem_greensHClass_iff.mp (existsUnique_addGroupInverse hcr x.1).choose_spec.1.1))⟩
  let instAdd : Add (greensHClass a) := ⟨fun x y ↦ ⟨x.1 + y.1, add_mem x.2 y.2⟩⟩
  let instZero : Zero (greensHClass a) := ⟨⟨greensHClassZero hcr a, greensHClassZero_mem hcr a⟩⟩
  { add := instAdd.add, add_assoc := fun x y z ↦ Subtype.ext (add_assoc x.1 y.1 z.1),
    zero := instZero.zero, zero_add := fun x ↦ Subtype.ext (greensHClassZero_add hcr x.2),
    add_zero := fun x ↦ Subtype.ext (add_greensHClassZero hcr x.2),
    nsmul := @nsmulRec (greensHClass a) instZero instAdd, neg := invOf,
    sub := fun x y ↦ ⟨x.1 + (invOf y).1, add_mem x.2 (invOf y).2⟩,
    zsmul := @zsmulRec (greensHClass a) instZero instAdd ⟨invOf⟩
      (@nsmulRec (greensHClass a) instZero instAdd),
    neg_add_cancel := fun x ↦ Subtype.ext <| by
      have hxspec := (existsUnique_addGroupInverse hcr x.1).choose_spec.1
      exact hxspec.2.2.symm.trans (unique_addIdempotent_in_greensHClass (add_mem x.2 (invOf x).2)
        (add_self_inv_properties hxspec.2.1 hxspec.2.2).1
        (greensHClassZero_mem hcr a) (greensHClassZero_add_self hcr a)) }

/-- Addition in `greensHClassAddGroup hcr a` restricts the addition of `S`. -/
lemma greensHClassAddGroup_add_val (hcr : IsAddCompletelyRegular S) (a : S)
    (x y : greensHClass a) : let _ := greensHClassAddGroup hcr a; (x + y).1 = x.1 + y.1 := by
  unfold greensHClassAddGroup; rfl

/-- The identity of `greensHClassAddGroup hcr a` has underlying value `greensHClassZero hcr a`. -/
lemma greensHClassAddGroup_zero_val (hcr : IsAddCompletelyRegular S) (a : S) :
    let _ := greensHClassAddGroup hcr a; (0 : greensHClass a).1 = greensHClassZero hcr a := by
  unfold greensHClassAddGroup; rfl

/-- Negation in `greensHClassAddGroup hcr a` agrees with `existsUnique_addGroupInverse`. -/
lemma greensHClassAddGroup_neg_val (hcr : IsAddCompletelyRegular S) (a : S)
    (x : greensHClass a) : let _ := greensHClassAddGroup hcr a
    (-x).1 = (existsUnique_addGroupInverse hcr x.1).choose := by
  unfold greensHClassAddGroup; rfl

/-- Subtraction in `greensHClassAddGroup hcr a` agrees with adding the group inverse. -/
lemma greensHClassAddGroup_sub_val (hcr : IsAddCompletelyRegular S) (a : S)
    (x y : greensHClass a) : let _ := greensHClassAddGroup hcr a
    (x - y).1 = x.1 + (existsUnique_addGroupInverse hcr y.1).choose := by
  unfold greensHClassAddGroup; rfl

end AdditiveRegularity

section Note22Nearring

/-- Every canonical near-ring is additively regular (`Note 2.2`). -/
theorem nearring_isAddRegular (N : Type*) [Nearring N] : IsAddRegular N :=
  fun a ↦ ⟨-a, by rw [add_neg_cancel, zero_add]⟩

/-- Every canonical near-ring is additively inverse (`Note 2.2`). -/
theorem nearring_isAddInverse (N : Type*) [Nearring N] : IsAddInverse N :=
  ⟨nearring_isAddRegular N, fun e f he hf ↦ by rw [add_eq_left.mp he, add_eq_left.mp hf]⟩

/-- Every canonical near-ring is additively completely regular (`Note 2.2`). -/
theorem nearring_isAddCompletelyRegular (N : Type*) [Nearring N] : IsAddCompletelyRegular N :=
  fun a ↦ ⟨-a, by rw [add_neg_cancel, zero_add], by rw [add_neg_cancel, neg_add_cancel]⟩

/-- Every canonical near-ring is additively completely simple (`Note 2.2`). -/
theorem nearring_isAddCompletelySimple (N : Type*) [Nearring N] : IsAddCompletelySimple N := by
  rw [isAddCompletelySimple_iff, Semigroup.isCompletelySimple_iff]
  refine ⟨⟨1⟩, fun a b ↦ ⟨⟨(a * b⁻¹ : Multiplicative N), 1, ?_⟩,
    ⟨(b * a⁻¹ : Multiplicative N), 1, ?_⟩⟩, 1, ⟨mul_one (1 : Multiplicative N), fun f hf _ _ ↦
    mul_eq_left.mp hf⟩⟩ <;> rw [mul_one, ← WithOne.coe_mul, inv_mul_cancel_right]

/-- Every canonical near-ring is additively Clifford (`Note 2.2`). -/
theorem nearring_isAddClifford (N : Type*) [Nearring N] : IsAddClifford N :=
  ⟨nearring_isAddCompletelyRegular N, (nearring_isAddInverse N).2⟩

/-- Combined statement of Note 2.2: every canonical near-ring is additively
regular, inverse, completely regular, completely simple, and Clifford. -/
theorem note_2_2_nearring_additive_properties (N : Type*) [Nearring N] :
    IsAddRegular N ∧ IsAddInverse N ∧ IsAddCompletelyRegular N ∧
      IsAddCompletelySimple N ∧ IsAddClifford N :=
  ⟨nearring_isAddRegular N, nearring_isAddInverse N, nearring_isAddCompletelyRegular N,
    nearring_isAddCompletelySimple N, nearring_isAddClifford N⟩

end Note22Nearring

end Papers.arxiv_2507_06572
