module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Bonzio, Gavin St. John, "On the
   structure and theory of McCarthy algebras", arXiv:2503.10816,
   https://arxiv.org/abs/2503.10816v3, DOI: https://doi.org/10.1007/s00233-026-10641-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10816.Structure
public import Papers.arxiv_2503_10816.SugiharaCovers
public import Papers.arxiv_2503_10816.CommutativeCovers

/-!
# Subdirect Irreducibility, Completeness for McCarthy Algebras, and Lower-Level Covers

This module formalizes §5.3 and the lower-level subvariety covering summary in §7 (Figure 10) of
`arXiv:2503.10816` (*On the structure and theory of McCarthy algebras*) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Bottom fiber & map to `M3`**:
  `fiberBotEquivTwo`, `fiber_bot_equiv_two_of_isSubdirectlyIrreducible`,
  `principalBool_equiv_two_of_isSubdirectlyIrreducible`, `mem_fiberSet_bot_iff_eq_zero_or_one`,
  `mapToM3Hom`, `ker_mapToM3Hom_rel`, `ker_mapToM3Hom_eq_conGenSet`,
  `ker_mapToM3Hom_eq_sSup_principal`.
- **Subdirectly irreducibles & completeness**: `isSimpleStructure_two`,
  `isSubdirectlyIrreducible_two`,
  `isSimpleStructure_m3`, `isSubdirectlyIrreducible_m3`,
  `equiv_two_or_m3_of_isSubdirectlyIrreducible`,
  `equiv_two_or_m3_of_isSubdirectlyIrreducible_bundled`, `mkCloseds_eq_mcCloseds`,
  `mkCloseds_eq_iUbandVarGen_m3`, `mcCloseds_eq_modelsFinEquations_mkBasis`, `mcVariety`,
  `mcVariety_eq_mkVariety`, `ofEquations_iUband_union_mkBasis_eq_mcVariety`,
  `toHSPCloseds_iUband_union_mkBasis_eq_mcCloseds`.
- **Covers `BA ⋖ MC`, `BA ⋖ MC^{\mathrm{op}}`, and Fig. 10**:
  `MKAlgebra.subsingleton_of_one_eq_compl_one`, `trivial_of_one_eq_compl_one_in_mcCloseds`,
  `le_baCloseds_of_lt_mcCloseds`, `mem_baCloseds_of_lt_mcCloseds`,
  `eq_baCloseds_of_bot_lt_of_lt_mcCloseds`, `covBy_baCloseds_mcCloseds`, `opFinEquation`,
  `opMkBasisFinEquations`, `equiv_two_or_m3Op_of_isSubdirectlyIrreducible_bundled`,
  `mcOpCloseds_eq_modelsFinEquations_opMkBasis`, `mcOpVariety`,
  `ofEquations_iUband_union_opMkBasis_eq_mcOpVariety`,
  `toHSPCloseds_iUband_union_opMkBasis_eq_mcOpCloseds`, `covBy_baCloseds_mcOpCloseds`,
  `covBy_bot_slCloseds`, `covBy_bot_baCloseds`, `subvarietyLattice_lower_covers`.

## Source correspondence

- Specification: `McCarthy_algebras.tex` (ll. 1702–1813,
  3072–3117; `t:SIbottomfiber`, `t:map2M3`, `t:SIchar`, `t:M3genMK`, `t:MisMK`, `t:subclass`,
  `t:McoversBA`, `t:MopChar`, `fig:subvars`).

## Source notes

None.
-/

public section

namespace Papers.arxiv_2503_10816

universe w

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

/-! ### Section 1: Bottom Fiber of Subdirectly Irreducible MK-Algebras (`t:SIbottomfiber`) -/

private lemma oneAt_eq_one_of_mem_fiberSet_bot {A : Type*} [IUband A] [MKAlgebra A] {a : A}
    (ha : a ∈ fiberSet (⊥ : Skeleton A)) : oneAt a = 1 := by
  simpa only [Skeleton.coe_bot, oneAt_zero, addLE_one_iff] using ha.2

/-- If `A` is a subdirectly irreducible `MKAlgebra`, its bottom Boolean fiber `Fiber ⊥` is
canonically `iUbandLang`-isomorphic to `Two`. -/
noncomputable def fiberBotEquivTwo {A : Type*} [IUband A] [MKAlgebra A]
    (hSI : IsSubdirectlyIrreducible iUbandLang A) :
    Fiber (⊥ : Skeleton A) ≃[iUbandLang] Two := by
  have hnt : Nontrivial A := hSI.nontrivial
  have h10 : (1 : A) ≠ 0 := fun h ↦
    not_subsingleton A (MKAlgebra.subsingleton_iff_one_eq_zero.mpr h)
  have h10_fib : (1 : Fiber (⊥ : Skeleton A)) ≠ 0 := fun h ↦ h10 <| by
    simpa [Fiber.coe_one, Fiber.coe_zero, Skeleton.coe_bot, oneAt_zero] using
      congrArg (fun x : Fiber (⊥ : Skeleton A) ↦ (x : A)) h
  have hchar : ∀ a : Fiber (⊥ : Skeleton A), a = 1 ∨ a = 0 := fun a ↦ by
    have ha1 : oneAt (a : A) = 1 := oneAt_eq_one_of_mem_fiberSet_bot a.mem_fiberSet
    have hmeet : unitPairCong A (a : A) ⊓ unitPairCong A (a : A)ᶜ = ⊥ := by
      ext x y; simp only [Congruence.inf_rel, unitPairCong_rel, Congruence.bot_rel]
      refine ⟨fun ⟨hax, hacx⟩ ↦ ?_, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
      calc x = 1 * x := (one_mul x).symm
        _ = oneAt (a : A) * x := by rw [ha1]
        _ = (a : A) * x + (a : A)ᶜ * x := HasLeftDecomposition.oneAt_mul_eq (a : A) x
        _ = (a : A) * y + (a : A)ᶜ * y := by rw [hax, hacx]
        _ = oneAt (a : A) * y := (HasLeftDecomposition.oneAt_mul_eq (a : A) y).symm
        _ = 1 * y := by rw [ha1]
        _ = y := one_mul y
    rcases (isSubdirectlyIrreducible_iff.mp hSI).infIrred.2 hmeet with ha | hac
    · have hrel : unitPairCong A (a : A) (a : A) 1 :=
        (unitPairCong_rel _ _ _).mpr (by rw [IsBand.mul_self, mul_one])
      rw [ha, Congruence.bot_rel] at hrel
      exact Or.inl <| Fiber.ext (by simp [Fiber.coe_one, Skeleton.coe_bot, oneAt_zero, hrel])
    · have hrel : unitPairCong A (a : A)ᶜ (a : A)ᶜ 1 :=
        (unitPairCong_rel _ _ _).mpr (by rw [IsBand.mul_self, mul_one])
      rw [hac, Congruence.bot_rel] at hrel
      exact Or.inr <| Fiber.ext (by
        simp [Fiber.coe_zero, Skeleton.coe_bot,
          IMonoid.compl_injective (hrel.trans IMonoid.compl_zero.symm)])
  let emb : Two ↪[iUbandLang] Fiber (⊥ : Skeleton A) := Two.embedOfOneNeZero h10_fib
  exact (Language.Equiv.ofBijective emb.toHom ⟨emb.injective, fun a ↦ by
    rcases hchar a with rfl | rfl <;> [exact ⟨1, by simp [emb]⟩; exact ⟨0, by simp [emb]⟩]⟩).symm

/-- Existence form of `fiberBotEquivTwo`: if `A` is a subdirectly irreducible `MKAlgebra`, then
`Fiber (⊥ : Skeleton A)` is `iUbandLang`-isomorphic to `Two`. -/
theorem fiber_bot_equiv_two_of_isSubdirectlyIrreducible {A : Type*} [IUband A] [MKAlgebra A]
    (hSI : IsSubdirectlyIrreducible iUbandLang A) :
    Nonempty (Fiber (⊥ : Skeleton A) ≃[iUbandLang] Two) := ⟨fiberBotEquivTwo hSI⟩

/-- If `A` is a subdirectly irreducible `MKAlgebra`, its principal Boolean component
`PrincipalBool A` is `iUbandLang`-isomorphic to `Two`. -/
theorem principalBool_equiv_two_of_isSubdirectlyIrreducible {A : Type*} [IUband A] [MKAlgebra A]
    (hSI : IsSubdirectlyIrreducible iUbandLang A) :
    Nonempty (PrincipalBool A ≃[iUbandLang] Two) :=
  ⟨(fiberBotEquivTwo hSI).comp fiberBotEquivPrincipalBool.symm⟩

/-- Whenever `Fiber (⊥ : Skeleton A) ≃[iUbandLang] Two`, the bottom fiber set equals `{0, 1}`. -/
theorem mem_fiberSet_bot_iff_eq_zero_or_one {A : Type*} [IUband A] [MKAlgebra A]
    (e : Fiber (⊥ : Skeleton A) ≃[iUbandLang] Two) {x : A} :
    x ∈ fiberSet (⊥ : Skeleton A) ↔ x = 0 ∨ x = 1 := by
  refine ⟨fun hx ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp [zeroAt_def]⟩
  cases h : e ⟨x, hx⟩
  · have h0 : ⟨x, hx⟩ = (0 : Fiber (⊥ : Skeleton A)) :=
      e.injective (by simpa [Two.zero_eq] using h.trans (IMonoid.map_zero e).symm)
    exact Or.inl <| by
      simpa [Fiber.coe_zero, Skeleton.coe_bot] using
        congrArg (fun z : Fiber (⊥ : Skeleton A) ↦ (z : A)) h0
  · have h1 : ⟨x, hx⟩ = (1 : Fiber (⊥ : Skeleton A)) :=
      e.injective (by simpa [Two.one_eq] using h.trans (IMonoid.map_one e).symm)
    exact Or.inr <| by
      simpa [Fiber.coe_one, Skeleton.coe_bot, oneAt_zero] using
        congrArg (fun z : Fiber (⊥ : Skeleton A) ↦ (z : A)) h1

/-! ### Section 2: Canonical Homomorphism to `M3` -/

private lemma compl_mem_fiberSet_bot_iff {A : Type*} [IUband A] [MKAlgebra A] {x : A} :
    xᶜ ∈ fiberSet (⊥ : Skeleton A) ↔ x ∈ fiberSet (⊥ : Skeleton A) :=
  ⟨fun hx ↦ by
    simpa [Fiber.coe_compl, IMonoid.compl_compl] using
      (⟨xᶜ, hx⟩ : Fiber (⊥ : Skeleton A))ᶜ.mem_fiberSet,
   fun hx ↦ (⟨x, hx⟩ : Fiber (⊥ : Skeleton A))ᶜ.mem_fiberSet⟩

/-- Canonical `iUbandLang`-homomorphism `A →[iUbandLang] M3` collapsing the complement of `B_0`
to `M3.eps` whenever `Fiber (⊥ : Skeleton A) ≃[iUbandLang] Two`. -/
noncomputable def mapToM3Hom {A : Type*} [IUband A] [MKAlgebra A]
    (e : Fiber (⊥ : Skeleton A) ≃[iUbandLang] Two) : A →[iUbandLang] M3 :=
  let f : A → M3 := fun x ↦
    @dite _ (x ∈ fiberSet (⊥ : Skeleton A)) (Classical.propDecidable _)
      (fun hx ↦ M3.embedTwo (e ⟨x, hx⟩)) (fun _ ↦ M3.eps)
  have h1 : (1 : A) ∈ fiberSet (⊥ : Skeleton A) := by simp [zeroAt_def]
  have h0 : (0 : A) ∈ fiberSet (⊥ : Skeleton A) := by simp [zeroAt_def]
  have hf1 : f 1 = 1 := by
    dsimp only [f]; rw [dite_eq_left h1]
    have hfib1 : (⟨1, h1⟩ : Fiber (⊥ : Skeleton A)) = 1 :=
      Fiber.ext (by simp [Skeleton.coe_bot, oneAt_zero])
    rw [hfib1, IMonoid.map_one, M3.embedTwo_one]
  have hf0 : f 0 = 0 := by
    dsimp only [f]; rw [dite_eq_left h0]
    have hfib0 : (⟨0, h0⟩ : Fiber (⊥ : Skeleton A)) = 0 := Fiber.ext (by simp [Skeleton.coe_bot])
    rw [hfib0, IMonoid.map_zero, M3.embedTwo_zero]
  IMonoid.mkHom f (fun a b ↦ by
    by_cases ha : a ∈ fiberSet (⊥ : Skeleton A)
    · rcases (mem_fiberSet_bot_iff_eq_zero_or_one e).mp ha with rfl | rfl
      · rw [IsLeftBoundedIUband.zero_mul, hf0, M3.zero_mul]
      · rw [one_mul, hf1, one_mul]
    · have hle0 : AddLE (zeroAt a) (a * b) := by
        rw [zeroAt_def]; exact AddLE.mul (IUband.add_self a) (IMonoid.zero_addLE b)
      have hle1 : AddLE (zeroAt a) (zeroAt (a * b)) := by
        have hm := AddLE.mul hle0 (IUband.add_self (0 : A))
        rwa [← zeroAt_def (zeroAt a), zeroAt_zeroAt, ← zeroAt_def (a * b)] at hm
      have hab : a * b ∉ fiberSet (⊥ : Skeleton A) := fun hm ↦ ha <| by
        rw [mem_fiberSet_iff, Skeleton.coe_bot] at hm ⊢; rwa [hm, addLE_zero_iff] at hle1
      dsimp only [f]; rw [dite_eq_right ha, dite_eq_right hab]
      by_cases hb : b ∈ fiberSet (⊥ : Skeleton A)
      · rw [dite_eq_left hb]; exact (M3.eps_mul _).symm
      · rw [dite_eq_right hb]; exact (M3.eps_mul _).symm)
    hf1 (fun a ↦ by
      by_cases ha : a ∈ fiberSet (⊥ : Skeleton A)
      · have hac : aᶜ ∈ fiberSet (⊥ : Skeleton A) := compl_mem_fiberSet_bot_iff.mpr ha
        have hfc : (⟨aᶜ, hac⟩ : Fiber (⊥ : Skeleton A)) =
            (⟨a, ha⟩ : Fiber (⊥ : Skeleton A))ᶜ := rfl
        dsimp only [f]; rw [dite_eq_left ha, dite_eq_left hac, hfc, IMonoid.map_compl,
          IMonoid.map_compl]
      · have hac : aᶜ ∉ fiberSet (⊥ : Skeleton A) :=
          fun hm ↦ ha (compl_mem_fiberSet_bot_iff.mp hm)
        dsimp only [f]; rw [dite_eq_right ha, dite_eq_right hac, M3.compl_eps])

theorem mapToM3Hom_def {A : Type*} [IUband A] [MKAlgebra A]
    (e : Fiber (⊥ : Skeleton A) ≃[iUbandLang] Two) :
    (mapToM3Hom e : A → M3) = fun x ↦
      @dite _ (x ∈ fiberSet (⊥ : Skeleton A)) (Classical.propDecidable _)
        (fun hx ↦ M3.embedTwo (e ⟨x, hx⟩)) (fun _ ↦ M3.eps) := by rfl

theorem mapToM3Hom_apply {A : Type*} [IUband A] [MKAlgebra A]
    (e : Fiber (⊥ : Skeleton A) ≃[iUbandLang] Two) (x : A) :
    mapToM3Hom e x =
      @dite _ (x ∈ fiberSet (⊥ : Skeleton A)) (Classical.propDecidable _)
        (fun hx ↦ M3.embedTwo (e ⟨x, hx⟩)) (fun _ ↦ M3.eps) := by rfl

@[simp] theorem mapToM3Hom_apply_of_mem {A : Type*} [IUband A] [MKAlgebra A]
    (e : Fiber (⊥ : Skeleton A) ≃[iUbandLang] Two) {x : A}
    (hx : x ∈ fiberSet (⊥ : Skeleton A)) :
    mapToM3Hom e x = M3.embedTwo (e ⟨x, hx⟩) := by rw [mapToM3Hom_apply, dite_eq_left hx]

@[simp] theorem mapToM3Hom_apply_of_notMem {A : Type*} [IUband A] [MKAlgebra A]
    (e : Fiber (⊥ : Skeleton A) ≃[iUbandLang] Two) {x : A}
    (hx : x ∉ fiberSet (⊥ : Skeleton A)) :
    mapToM3Hom e x = M3.eps := by rw [mapToM3Hom_apply, dite_eq_right hx]

private lemma m3_embedTwo_ne_eps (z : Two) : M3.embedTwo z ≠ M3.eps := by cases z <;> decide

/-- Explicit relation characterization of `Congruence.ker (mapToM3Hom e)`: two elements are
kernel-equivalent iff they are equal or both lie in `(fiberSet ⊥)ᶜ`. -/
theorem ker_mapToM3Hom_rel {A : Type*} [IUband A] [MKAlgebra A]
    (e : Fiber (⊥ : Skeleton A) ≃[iUbandLang] Two) (x y : A) :
    Congruence.ker (mapToM3Hom e) x y ↔
      x = y ∨ (x ∉ fiberSet (⊥ : Skeleton A) ∧ y ∉ fiberSet (⊥ : Skeleton A)) := by
  rw [Congruence.ker_rel]
  by_cases hx : x ∈ fiberSet (⊥ : Skeleton A) <;> by_cases hy : y ∈ fiberSet (⊥ : Skeleton A)
  · simp only [mapToM3Hom_apply_of_mem e hx, mapToM3Hom_apply_of_mem e hy, hx, hy,
      not_true_eq_false, and_self, or_false]
    exact ⟨fun h ↦ congrArg (fun z : Fiber (⊥ : Skeleton A) ↦ (z : A))
      (e.injective (M3.embedTwo.injective h)), fun h ↦ by subst h; rfl⟩
  · simp only [mapToM3Hom_apply_of_mem e hx, mapToM3Hom_apply_of_notMem e hy, hx, hy,
      not_true_eq_false, false_and, or_false]
    exact ⟨fun h ↦ absurd h (m3_embedTwo_ne_eps _), fun h ↦ absurd hx (h ▸ hy)⟩
  · simp only [mapToM3Hom_apply_of_notMem e hx, mapToM3Hom_apply_of_mem e hy, hx, hy,
      not_true_eq_false, and_false, or_false]
    exact ⟨fun h ↦ absurd h.symm (m3_embedTwo_ne_eps _), fun h ↦ absurd hy (h ▸ hx)⟩
  · simp [hx, hy]

/-- Set-generated congruence characterization of `Congruence.ker (mapToM3Hom e)` (`t:map2M3`). -/
theorem ker_mapToM3Hom_eq_conGenSet {A : Type*} [IUband A] [MKAlgebra A]
    (e : Fiber (⊥ : Skeleton A) ≃[iUbandLang] Two) :
    Congruence.ker (mapToM3Hom e) =
      Congruence.conGenSet (L := iUbandLang)
        ((fiberSet (A := A) ⊥)ᶜ ×ˢ (fiberSet (A := A) ⊥)ᶜ) := by
  refine le_antisymm (fun x y hxy ↦ ?_) (Congruence.conGenSet_le_iff.mpr fun ⟨x, y⟩ ⟨hx, hy⟩ ↦
    (ker_mapToM3Hom_rel e x y).mpr (Or.inr ⟨hx, hy⟩))
  rcases (ker_mapToM3Hom_rel e x y).mp hxy with rfl | ⟨hx, hy⟩
  · exact Congruence.refl _ x
  · exact Congruence.le_conGenSet_of_mem ⟨hx, hy⟩

/-- Principal-supremum form of `ker_mapToM3Hom_eq_conGenSet`. -/
theorem ker_mapToM3Hom_eq_sSup_principal {A : Type*} [IUband A] [MKAlgebra A]
    (e : Fiber (⊥ : Skeleton A) ≃[iUbandLang] Two) :
    Congruence.ker (mapToM3Hom e) =
      ⨆ p : ↥((fiberSet (A := A) ⊥)ᶜ : Set A) × ↥((fiberSet (A := A) ⊥)ᶜ : Set A),
        Congruence.principal (L := iUbandLang) p.1.1 p.2.1 := by
  refine le_antisymm (fun x y hxy ↦ ?_) (iSup_le fun p ↦ Congruence.principal_le_iff.mpr
    ((ker_mapToM3Hom_rel e p.1.1 p.2.1).mpr (Or.inr ⟨p.1.2, p.2.2⟩)))
  rcases (ker_mapToM3Hom_rel e x y).mp hxy with rfl | ⟨hx, hy⟩
  · exact Congruence.refl _ x
  · exact le_iSup
      (fun p : ↥((fiberSet (A := A) ⊥)ᶜ : Set A) × ↥((fiberSet (A := A) ⊥)ᶜ : Set A) ↦
        Congruence.principal (L := iUbandLang) p.1.1 p.2.1) (⟨x, hx⟩, ⟨y, hy⟩)
      (Congruence.self_principal x y)

/-! ### Section 3: Subdirectly Irreducible MK-Algebras -/

/-- The two-element Boolean i-uband `Two` is a simple `iUbandLang`-structure. -/
theorem isSimpleStructure_two : IsSimpleStructure iUbandLang Two := by
  refine ⟨inferInstance, fun c ↦ ?_⟩
  by_cases h01 : c 0 1
  · exact Or.inr <| le_antisymm le_top fun x y _ ↦ by
      cases x <;> cases y <;> first | exact c.refl _ | exact h01 | exact c.symm h01
  · exact Or.inl <| le_antisymm (fun x y hxy ↦ by
      cases x <;> cases y <;> first
        | exact Congruence.bot_rel.mpr rfl
        | exact absurd hxy h01
        | exact absurd (c.symm hxy) h01) bot_le

/-- The two-element Boolean i-uband `Two` is subdirectly irreducible. -/
theorem isSubdirectlyIrreducible_two : IsSubdirectlyIrreducible iUbandLang Two :=
  isSimpleStructure_two.isSubdirectlyIrreducible

/-- The three-element McCarthy algebra `M3` is a simple `iUbandLang`-structure. -/
theorem isSimpleStructure_m3 : IsSimpleStructure iUbandLang M3 := by
  refine ⟨inferInstance, fun c ↦ ?_⟩
  have h0_1_eps : c 0 M3.eps → c 1 M3.eps := fun h ↦ by
    simpa [IMonoid.compl_zero, M3.compl_eps] using
      c.fun_equiv iUbandComplFunc (x := ![0]) (y := ![M3.eps]) fun i ↦ by fin_cases i; exact h
  have h1_0_eps : c 1 M3.eps → c 0 M3.eps := fun h ↦ by
    simpa [IMonoid.compl_one, M3.compl_eps] using
      c.fun_equiv iUbandComplFunc (x := ![1]) (y := ![M3.eps]) fun i ↦ by fin_cases i; exact h
  by_cases h0e : c 0 M3.eps
  · have h1e : c 1 M3.eps := h0_1_eps h0e
    have h01 : c 0 1 := c.trans h0e (c.symm h1e)
    exact Or.inr <| le_antisymm le_top fun x y _ ↦ by
      cases x <;> cases y <;> first
        | exact c.refl _ | exact h01 | exact c.symm h01
        | exact h0e | exact c.symm h0e | exact h1e | exact c.symm h1e
  · have h1e : ¬ c 1 M3.eps := fun h ↦ h0e (h1_0_eps h)
    have h01 : ¬ c 0 1 := fun h ↦ h0e <| by
      have hm := c.fun_equiv iUbandMulFunc (x := ![0, M3.eps]) (y := ![1, M3.eps]) fun i ↦ by
        fin_cases i <;> [exact h; exact c.refl M3.eps]
      simpa [M3.zero_mul, one_mul] using hm
    exact Or.inl <| le_antisymm (fun x y hxy ↦ by
      cases x <;> cases y <;> first
        | exact Congruence.bot_rel.mpr rfl
        | exact absurd hxy h01 | exact absurd (c.symm hxy) h01
        | exact absurd hxy h0e | exact absurd (c.symm hxy) h0e
        | exact absurd hxy h1e | exact absurd (c.symm hxy) h1e) bot_le

/-- The three-element McCarthy algebra `M3` is subdirectly irreducible. -/
theorem isSubdirectlyIrreducible_m3 : IsSubdirectlyIrreducible iUbandLang M3 :=
  isSimpleStructure_m3.isSubdirectlyIrreducible

/-- Classification of subdirectly irreducible MK-algebras: every subdirectly
irreducible `MKAlgebra` is `iUbandLang`-isomorphic to `Two` or `M3`. -/
theorem equiv_two_or_m3_of_isSubdirectlyIrreducible {A : Type*} [IUband A] [MKAlgebra A]
    (hSI : IsSubdirectlyIrreducible iUbandLang A) :
    Nonempty (A ≃[iUbandLang] Two) ∨ Nonempty (A ≃[iUbandLang] M3) := by
  obtain ⟨e⟩ := fiber_bot_equiv_two_of_isSubdirectlyIrreducible hSI
  let E : Set A := (fiberSet (A := A) ⊥)ᶜ
  by_cases hE : E.Nonempty
  · right
    let S : Set (iUbandLang.Congruence A) := {c | ∃ i : Skeleton A, i ≠ ⊥ ∧ c = kerI i}
    have hθ_ne : sInf S ≠ ⊥ := fun hbot ↦ by
      rcases isCompletelyMeetIrred_iff.mp (isSubdirectlyIrreducible_iff.mp hSI) S hbot with
        ⟨i, hi, hic⟩
      exact hi (kerI_eq_bot_iff.mp hic.symm)
    let f : A →[iUbandLang] M3 := mapToM3Hom e
    have hmeet : sInf S ⊓ Congruence.ker f = ⊥ := by
      refine le_antisymm (fun a b hab ↦ ?_) bot_le
      obtain ⟨hθ, hker⟩ := Congruence.inf_rel.mp hab
      rcases (ker_mapToM3Hom_rel e a b).mp hker with rfl | ⟨ha, hb⟩
      · exact Congruence.bot_rel.mpr rfl
      · have hθE : ∀ {x y z : A}, (sInf S) y z → x ∈ E → oneAt x * y = oneAt x * z :=
          fun {x y z} hyz hx ↦ by
            have hne : zeroAtSkeleton x ≠ ⊥ := fun hz ↦
              hx (mem_fiberSet_iff_zeroAtSkeleton.mpr hz)
            simpa [coe_zeroAtSkeleton, oneAt_zeroAt] using
              (kerI_rel_mul (zeroAtSkeleton x) y z).mp
                (Congruence.sInf_rel.mp hyz _ ⟨zeroAtSkeleton x, hne, rfl⟩)
        have hθ1 : (sInf S) (oneAt a) (oneAt b) := by
          simpa [oneAt_def] using
            (sInf S).fun_equiv iUbandAddFunc (x := ![a, 1]) (y := ![b, 1]) fun i ↦ by
              fin_cases i <;> [exact hθ; exact (sInf S).refl 1]
        have h1a : oneAt a = oneAt a * oneAt b := by simpa [IsBand.mul_self] using hθE hθ1 ha
        have h1b : oneAt b = oneAt b * oneAt a := by
          simpa [IsBand.mul_self] using (hθE hθ1 hb).symm
        have h1eq : oneAt a = oneAt b :=
          h1a.trans ((HasLocalUnitComm.oneAt_mul_comm a b).trans h1b.symm)
        exact Congruence.bot_rel.mpr <| calc a = oneAt a * a := (HasLocalUnits.oneAt_mul a).symm
          _ = oneAt a * b := hθE hθ ha
          _ = oneAt b * b := by rw [h1eq]
          _ = b := HasLocalUnits.oneAt_mul b
    have hker_bot : Congruence.ker f = ⊥ :=
      ((isSubdirectlyIrreducible_iff.mp hSI).infIrred.2 hmeet).resolve_left hθ_ne
    have hinj : Function.Injective f := (Congruence.ker_eq_bot_iff f).mp hker_bot
    have hsurj : Function.Surjective f := fun y ↦ by
      cases y
      · exact ⟨0, IMonoid.map_zero f⟩
      · exact ⟨1, IMonoid.map_one f⟩
      · obtain ⟨a₀, ha₀⟩ := hE; exact ⟨a₀, mapToM3Hom_apply_of_notMem e ha₀⟩
    exact ⟨Language.Equiv.ofBijective f ⟨hinj, hsurj⟩⟩
  · left
    have hall : ∀ x : A, x ∈ fiberSet (⊥ : Skeleton A) := fun x ↦ by_contra fun hx ↦ hE ⟨x, hx⟩
    let ι : Fiber (⊥ : Skeleton A) →[iUbandLang] A :=
      IMonoid.mkHom (fun x ↦ (x : A)) (fun _ _ ↦ rfl)
        (by simp [Fiber.coe_one, Skeleton.coe_bot, oneAt_zero]) (fun _ ↦ rfl)
    exact ⟨e.comp (Language.Equiv.ofBijective ι ⟨Fiber.coe_injective _,
      fun x ↦ ⟨⟨x, hall x⟩, rfl⟩⟩).symm⟩

/-- Bundled version of `equiv_two_or_m3_of_isSubdirectlyIrreducible` for models of `mkCloseds`. -/
theorem equiv_two_or_m3_of_isSubdirectlyIrreducible_bundled
    {B : Bundled.{w} iUbandLang.Structure}
    (hB : B ∈ (mkCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)))
    (hSI : IsSubdirectlyIrreducible iUbandLang B) :
    Nonempty (B ≃[iUbandLang] Two) ∨ Nonempty (B ≃[iUbandLang] M3) := by
  rcases B with ⟨A, str⟩
  have hmem : ∃ inst : IUband A,
      @MKAlgebra A inst ∧ @instStructureIMonoid A inst.toIMonoid = str :=
    (mem_mkCloseds_iff (B := Bundled.mk A str)).mp hB
  obtain ⟨inst, instMK, rfl⟩ := hmem
  exact @equiv_two_or_m3_of_isSubdirectlyIrreducible A inst instMK hSI

/-! ### Section 4: Completeness `MK = MC = V(M3)` -/

private lemma equiv_mem_mcCloseds_of_equiv_two_or_m3 {Q : Bundled.{w} iUbandLang.Structure}
    (hQ : Nonempty (Q ≃[iUbandLang] Two) ∨ Nonempty (Q ≃[iUbandLang] M3)) :
    Q ∈ (mcCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)) := by
  have hmc : iUbandLang.classHSP (mcCloseds.{w} : Set _) = (mcCloseds.{w} : Set _) :=
    mcCloseds.{w}.2
  rcases hQ with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact hmc ▸ mem_classHSP_of_equiv
      (subset_classHSP _ (baCloseds_lt_mcCloseds.le (bundled_ulift_mem_iUbandVarGen Two)))
      (e.symm.comp (Language.Equiv.ulift iUbandLang Two))
  · exact hmc ▸ mem_classHSP_of_equiv
      (subset_classHSP _ (bundled_ulift_mem_iUbandVarGen M3))
      (e.symm.comp (Language.Equiv.ulift iUbandLang M3))

/-- **Completeness Theorem**: the variety `mkCloseds` of
MK-algebras coincides with the McCarthy variety `mcCloseds = V(M3)`. -/
theorem mkCloseds_eq_mcCloseds : mkCloseds.{w} = mcCloseds.{w} := by
  refine le_antisymm ?_ mcCloseds_le_mkCloseds
  intro B hB
  obtain ⟨hH_mk, _, _⟩ :=
    eq_classHSP_iff.mp (mkCloseds.{w}.2 : iUbandLang.classHSP (mkCloseds.{w} : Set _) = _).symm
  obtain ⟨_, hS_mc, hP_mc⟩ :=
    eq_classHSP_iff.mp (mcCloseds.{w}.2 : iUbandLang.classHSP (mcCloseds.{w} : Set _) = _).symm
  have hQ_mem : ∀ i : BirkhoffIdx iUbandLang B,
      Bundled.of (c := iUbandLang.Structure) i.1.Quotient ∈ (mcCloseds.{w} : Set _) := fun i ↦
    equiv_mem_mcCloseds_of_equiv_two_or_m3
      (equiv_two_or_m3_of_isSubdirectlyIrreducible_bundled
        (hH_mk ⟨B, hB, i.1.quotMk, i.1.quotMk_surjective⟩)
        (isSubdirectlyIrreducible_birkhoffQuotient i))
  exact hS_mc
    ⟨Bundled.of (c := iUbandLang.Structure) (∀ i : BirkhoffIdx iUbandLang B, i.1.Quotient),
      hP_mc ⟨BirkhoffIdx iUbandLang B, fun i ↦ Bundled.of (c := iUbandLang.Structure) i.1.Quotient,
        hQ_mem, ⟨Language.Equiv.refl _ _⟩⟩, ⟨birkhoffSubdirectEmbedding iUbandLang B⟩⟩

/-- `mkCloseds` equals `iUbandVarGen M3`. -/
theorem mkCloseds_eq_iUbandVarGen_m3 : mkCloseds.{w} = iUbandVarGen.{0, w} M3 :=
  mkCloseds_eq_mcCloseds.trans mcCloseds_def

/-- Every reduced axiomatization `iUbandFinEquations ∪ mkBasisFinEquations wd wa wc` cuts out the
exact model class `mcCloseds`. -/
theorem mcCloseds_eq_modelsFinEquations_mkBasis (wd : WeakDistAxiom) (wa : WeakAbsAxiom)
    (wc : WeakCommAxiom) :
    (mcCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)) =
      iUbandLang.modelsFinEquations.{0, 0, w}
        (iUbandFinEquations ∪ mkBasisFinEquations wd wa wc) := by
  rw [← mkCloseds_eq_mcCloseds, modelsFinEquations_iUband_union_mkBasis_eq]

private theorem iUbandVarGen_coe_eq_modelsFinEquations.{u} (A : Type u) [iUbandLang.Structure A] :
    (iUbandVarGen.{u, w} A : Set (Bundled.{w} iUbandLang.Structure)) =
      iUbandLang.modelsFinEquations.{0, 0, w} (iUbandLang.finEqTheory A) := rfl

/-- The deductively closed equational variety `MC` generated by `M3`. -/
@[expose] def mcVariety : iUbandLang.Variety := Variety.ofEquations (iUbandLang.finEqTheory M3)
theorem mcVariety_def : mcVariety = Variety.ofEquations (iUbandLang.finEqTheory M3) := rfl

/-- `mcVariety` equals `mkVariety`. -/
theorem mcVariety_eq_mkVariety : mcVariety = mkVariety := by
  rw [mcVariety_def, mkVariety_def, Variety.ofEquations_eq_iff_modelsFinEquations_eq.{0},
    ← iUbandVarGen_coe_eq_modelsFinEquations.{0, 0}, ← mcCloseds_def,
    ← mkCloseds_eq_mcCloseds.{0}, coe_mkCloseds]

/-- Every reduced equational basis `iUbandFinEquations ∪ mkBasisFinEquations wd wa wc` generates
`mcVariety`. -/
theorem ofEquations_iUband_union_mkBasis_eq_mcVariety (wd : WeakDistAxiom) (wa : WeakAbsAxiom)
    (wc : WeakCommAxiom) :
    Variety.ofEquations (iUbandFinEquations ∪ mkBasisFinEquations wd wa wc) = mcVariety := by
  rw [mcVariety_eq_mkVariety, ofEquations_iUband_union_mkBasis_eq_mkVariety]

/-- Every reduced equational basis `iUbandFinEquations ∪ mkBasisFinEquations wd wa wc` induces
`mcCloseds`. -/
theorem toHSPCloseds_iUband_union_mkBasis_eq_mcCloseds (wd : WeakDistAxiom) (wa : WeakAbsAxiom)
    (wc : WeakCommAxiom) :
    Variety.toHSPCloseds.{w}
        (Variety.ofEquations (iUbandFinEquations ∪ mkBasisFinEquations wd wa wc)) =
      mcCloseds.{w} := by
  rw [toHSPCloseds_iUband_union_mkBasis_eq_mkCloseds, mkCloseds_eq_mcCloseds]

/-! ### Section 5: `MC` and `MC^{\mathrm{op}}` Cover `BA` -/

/-- Any `MKAlgebra` satisfying `1 = 1ᶜ` is trivial (`Subsingleton A`, l. 1805). -/
theorem MKAlgebra.subsingleton_of_one_eq_compl_one {A : Type*} [IUband A] [MKAlgebra A]
    (h : (1 : A) = (1 : A)ᶜ) : Subsingleton A :=
  MKAlgebra.subsingleton_iff_one_eq_zero.mpr (h.trans IMonoid.compl_one)

/-- Any McCarthy algebra satisfying `1 ≈ 1ᶜ` is trivial (`Subsingleton B`, l. 1805). -/
theorem trivial_of_one_eq_compl_one_in_mcCloseds {B : Bundled.{w} iUbandLang.Structure}
    (hB : B ∈ (mcCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)))
    (h1c : iUbandLang.SatisfiesEquation B
      (oneTerm : iUbandLang.Term (Fin 0)) (complTerm (oneTerm : iUbandLang.Term (Fin 0)))) :
    Subsingleton B := by
  rcases B with ⟨A, str⟩
  have hmem : ∃ inst : IUband A,
      @MKAlgebra A inst ∧ @instStructureIMonoid A inst.toIMonoid = str :=
    (mem_mkCloseds_iff (B := Bundled.mk A str)).mp (mkCloseds_eq_mcCloseds.symm.le hB)
  obtain ⟨inst, instMK, rfl⟩ := hmem
  have h1 : (1 : A) = (1 : A)ᶜ := by simpa using satisfiesEquation_iff.mp h1c Fin.elim0
  exact @MKAlgebra.subsingleton_of_one_eq_compl_one A inst instMK h1

private lemma le_baCloseds_of_lt_varGen.{u} {A : Type u} [iUbandLang.Structure A]
    {V : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds} (hV : V < iUbandVarGen.{u, w} A)
    (hSI : ∀ Q : Bundled.{w} iUbandLang.Structure,
      Q ∈ (iUbandVarGen.{u, w} A : Set (Bundled.{w} iUbandLang.Structure)) →
      IsSubdirectlyIrreducible iUbandLang Q →
      Nonempty (Q ≃[iUbandLang] Two) ∨ Nonempty (Q ≃[iUbandLang] A)) :
    V ≤ baCloseds.{w} := by
  intro B hBV
  obtain ⟨hH_V, _, _⟩ := eq_classHSP_iff.mp (V.2 : iUbandLang.classHSP (V : Set _) = _).symm
  obtain ⟨_, hS_ba, hP_ba⟩ :=
    eq_classHSP_iff.mp (baCloseds.{w}.2 : iUbandLang.classHSP (baCloseds.{w} : Set _) = _).symm
  have hQ_ba : ∀ i : BirkhoffIdx iUbandLang B,
      Bundled.of (c := iUbandLang.Structure) i.1.Quotient ∈ (baCloseds.{w} : Set _) := fun i ↦ by
    have hQ_V : Bundled.of (c := iUbandLang.Structure) i.1.Quotient ∈ (V : Set _) :=
      hH_V ⟨B, hBV, i.1.quotMk, i.1.quotMk_surjective⟩
    rcases hSI _ (hV.le hQ_V) (isSubdirectlyIrreducible_birkhoffQuotient i) with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · have hTwo : Bundled.of (c := iUbandLang.Structure) (ULift.{w} Two) ∈
          (baCloseds.{w} : Set _) := bundled_ulift_mem_iUbandVarGen Two
      exact (baCloseds.{w}.2 : iUbandLang.classHSP (baCloseds.{w} : Set _) = _) ▸
        mem_classHSP_of_equiv (subset_classHSP _ hTwo)
          (e.symm.comp (Language.Equiv.ulift iUbandLang Two))
    · exact absurd (iUbandVarGen_le_of_embedding_mem hQ_V e.symm.toEmbedding) hV.not_ge
  exact hS_ba
    ⟨Bundled.of (c := iUbandLang.Structure) (∀ i : BirkhoffIdx iUbandLang B, i.1.Quotient),
      hP_ba ⟨BirkhoffIdx iUbandLang B, fun i ↦ Bundled.of (c := iUbandLang.Structure) i.1.Quotient,
        hQ_ba, ⟨Language.Equiv.refl _ _⟩⟩, ⟨birkhoffSubdirectEmbedding iUbandLang B⟩⟩

/-- Every proper subvariety of `mcCloseds` is contained in `baCloseds`. -/
theorem le_baCloseds_of_lt_mcCloseds {V : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds}
    (hV : V < mcCloseds.{w}) : V ≤ baCloseds.{w} :=
  le_baCloseds_of_lt_varGen (mcCloseds_def ▸ hV) fun _ hQ hSI ↦
    equiv_two_or_m3_of_isSubdirectlyIrreducible_bundled
      (mkCloseds_eq_mcCloseds.symm.le (mcCloseds_def ▸ hQ)) hSI

/-- Every algebra in a proper subvariety of `mcCloseds` belongs to `baCloseds` (l. 1805). -/
theorem mem_baCloseds_of_lt_mcCloseds {V : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds}
    (hV : V < mcCloseds.{w}) {B : Bundled.{w} iUbandLang.Structure} (hB : B ∈ (V : Set _)) :
    B ∈ (baCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)) :=
  le_baCloseds_of_lt_mcCloseds hV hB

/-- `baCloseds` is the unique proper nontrivial subvariety of `mcCloseds` (l. 1805). -/
theorem eq_baCloseds_of_bot_lt_of_lt_mcCloseds
    {V : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds}
    (hbot : ⊥ < V) (hmc : V < mcCloseds.{w}) : V = baCloseds.{w} := by
  have hV_iu : V ≤ iUbandCloseds.{w} :=
    hmc.le.trans (mcCloseds_le_mkCloseds.trans mkCloseds_le_iUbandCloseds)
  refine le_antisymm (le_baCloseds_of_lt_mcCloseds hmc) ?_
  rcases (bot_lt_iff_slCloseds_le_or_baCloseds_le hV_iu).mp hbot with hsl | hba
  · exact absurd (hsl.trans hmc.le)
      (isSubclassicalVariety_iff_not_slCloseds_le.mp isSubclassicalVariety_mcCloseds).2
  · exact hba

/-- `mcCloseds` covers `baCloseds` in the subvariety lattice of i-ubands. -/
theorem covBy_baCloseds_mcCloseds : CovBy (baCloseds.{w}) (mcCloseds.{w}) :=
  ⟨baCloseds_lt_mcCloseds, fun _ hlt hgt ↦ hlt.not_ge (le_baCloseds_of_lt_mcCloseds hgt)⟩

/-! #### Mirror Characterization and Cover `BA ⋖ MC^{\mathrm{op}}` -/

@[simp] theorem opTerm_oneAtTerm {α : Type*} (t : iUbandLang.Term α) :
    opTerm (oneAtTerm t) = addTerm oneTerm (opTerm t) := rfl

@[simp] theorem opTerm_zeroAtTerm {α : Type*} (t : iUbandLang.Term α) :
    opTerm (zeroAtTerm t) = mulTerm zeroTerm (opTerm t) := rfl

/-- Syntactic mirror of a finitary `iUbandLang` equation, reversing left/right arguments of `+`
and `*`. -/
@[expose] def opFinEquation (eq : iUbandLang.FinEquation) : iUbandLang.FinEquation :=
  ⟨eq.1, opTerm eq.2.1, opTerm eq.2.2⟩

theorem opFinEquation_def (eq : iUbandLang.FinEquation) :
    opFinEquation eq = ⟨eq.1, opTerm eq.2.1, opTerm eq.2.2⟩ := rfl

@[simp] theorem opFinEquation_opFinEquation (eq : iUbandLang.FinEquation) :
    opFinEquation (opFinEquation eq) = eq := by
  rcases eq with ⟨n, s, t⟩
  simp [opFinEquation_def, opTerm_opTerm]

/-- Mirrored reduced relative equational basis for `MC^{\mathrm{op}}` over `IUband`. -/
@[expose] def opMkBasisFinEquations (wd : WeakDistAxiom) (wa : WeakAbsAxiom)
    (wc : WeakCommAxiom) : Set iUbandLang.FinEquation :=
  opFinEquation '' mkBasisFinEquations wd wa wc

theorem opMkBasisFinEquations_def (wd : WeakDistAxiom) (wa : WeakAbsAxiom)
    (wc : WeakCommAxiom) :
    opMkBasisFinEquations wd wa wc = opFinEquation '' mkBasisFinEquations wd wa wc := rfl

@[simp, grind =] theorem mem_opMkBasisFinEquations_iff {wd : WeakDistAxiom} {wa : WeakAbsAxiom}
    {wc : WeakCommAxiom} {eq : iUbandLang.FinEquation} :
    eq ∈ opMkBasisFinEquations wd wa wc ↔ opFinEquation eq ∈ mkBasisFinEquations wd wa wc := by
  rw [opMkBasisFinEquations_def]
  exact ⟨fun ⟨e, he, hEq⟩ ↦ by subst hEq; simpa using he,
    fun h ↦ ⟨opFinEquation eq, h, opFinEquation_opFinEquation eq⟩⟩

private lemma finEqTheory_m3Op_iff {eq : iUbandLang.FinEquation} :
    eq ∈ iUbandLang.finEqTheory M3Op ↔ opFinEquation eq ∈ iUbandLang.finEqTheory M3 := by
  rw [mem_finEqTheory_iff, mem_finEqTheory_iff, opFinEquation_def,
    ← satisfiesEquation_mulOpposite_iff]
  exact M3Op.equivMulOpposite.satisfiesEquation_iff.symm

/-- An `IUband M` belongs to `MC^{\mathrm{op}}` if and only if its opposite algebra `Mᵐᵒᵖ` belongs
to `MC`. -/
theorem bundled_mem_mcOpCloseds_iff_mulOpposite_mem_mcCloseds (M : Type w) [IUband M] :
    Bundled.of (c := iUbandLang.Structure) M ∈
        (mcOpCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)) ↔
      Bundled.of (c := iUbandLang.Structure) Mᵐᵒᵖ ∈
        (mcCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)) := by
  rw [mcOpCloseds_def, mcCloseds_def, bundled_mem_iUbandVarGen_iff, bundled_mem_iUbandVarGen_iff]
  refine ⟨fun h eq heq ↦ ?_, fun h eq heq ↦ ?_⟩
  · have h' := h (opFinEquation eq) (finEqTheory_m3Op_iff.mpr (by simpa using heq))
    exact (satisfiesEquation_mulOpposite_iff eq.2.1 eq.2.2).mpr h'
  · have h' := h (opFinEquation eq) (finEqTheory_m3Op_iff.mp heq)
    have hm := (satisfiesEquation_mulOpposite_iff (opTerm eq.2.1) (opTerm eq.2.2)).mp h'
    rwa [opTerm_opTerm, opTerm_opTerm] at hm

private def equivMulOppositeInvol (M : Type*) [IMonoid M] : Mᵐᵒᵖᵐᵒᵖ ≃[iUbandLang] M :=
  IMonoid.mkEquiv
    { toFun := fun x ↦ x.unop.unop, invFun := fun x ↦ MulOpposite.op (MulOpposite.op x),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    (fun _ _ ↦ rfl) rfl (fun _ ↦ rfl)

/-- An `IUband M` belongs to `MC` if and only if its opposite algebra `Mᵐᵒᵖ` belongs to
`MC^{\mathrm{op}}`. -/
theorem bundled_mem_mcCloseds_iff_mulOpposite_mem_mcOpCloseds (M : Type w) [IUband M] :
    Bundled.of (c := iUbandLang.Structure) M ∈
        (mcCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)) ↔
      Bundled.of (c := iUbandLang.Structure) Mᵐᵒᵖ ∈
        (mcOpCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)) := by
  rw [bundled_mem_mcOpCloseds_iff_mulOpposite_mem_mcCloseds Mᵐᵒᵖ, mcCloseds_def,
    bundled_mem_iUbandVarGen_iff, bundled_mem_iUbandVarGen_iff]
  exact forall₂_congr fun _ _ ↦ (equivMulOppositeInvol M).satisfiesEquation_iff.symm

private def flipCong {A B : Type*} [IMonoid A] [IMonoid B] (φ : B → A)
    (hc : ∀ x, φ xᶜ = (φ x)ᶜ) (ha : ∀ x y, φ (x + y) = φ y + φ x)
    (hm : ∀ x y, φ (x * y) = φ y * φ x) (c : iUbandLang.Congruence A) :
    iUbandLang.Congruence B where
  toSetoid :=
    { r := fun x y ↦ c (φ x) (φ y),
      iseqv := ⟨fun x ↦ c.refl (φ x), fun h ↦ c.symm h, fun h₁ h₂ ↦ c.trans h₁ h₂⟩ }
  fun_equiv' := fun {_} f x y h ↦ by
    cases f
    · exact c.refl _
    · exact c.refl _
    · simp only [CompatibleIMonoidStructure.funMap_compl, hc]
      exact c.fun_equiv iUbandComplFunc (x := ![φ (x 0)]) (y := ![φ (y 0)]) fun i ↦ by
        fin_cases i; exact h 0
    · simp only [CompatibleIMonoidStructure.funMap_add, ha]
      exact c.fun_equiv iUbandAddFunc (x := ![φ (x 1), φ (x 0)]) (y := ![φ (y 1), φ (y 0)])
        fun i ↦ by fin_cases i <;> [exact h 1; exact h 0]
    · simp only [CompatibleIMonoidStructure.funMap_mul, hm]
      exact c.fun_equiv iUbandMulFunc (x := ![φ (x 1), φ (x 0)]) (y := ![φ (y 1), φ (y 0)])
        fun i ↦ by fin_cases i <;> [exact h 1; exact h 0]

private def mulOppositeCongIso (M : Type w) [IMonoid M] :
    iUbandLang.Congruence M ≃o iUbandLang.Congruence Mᵐᵒᵖ where
  toFun := flipCong MulOpposite.unop (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  invFun := flipCong MulOpposite.op (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  left_inv _ := Congruence.ext fun _ _ ↦ Iff.rfl
  right_inv _ := Congruence.ext fun _ _ ↦ Iff.rfl
  map_rel_iff' := ⟨fun h _ _ hxy ↦ h hxy, fun h _ _ hxy ↦ h hxy⟩

private lemma isSubdirectlyIrreducible_mulOpposite {M : Type w} [IMonoid M]
    (hSI : IsSubdirectlyIrreducible iUbandLang M) :
    IsSubdirectlyIrreducible iUbandLang Mᵐᵒᵖ := by
  have hbot : mulOppositeCongIso M ⊥ = ⊥ := Congruence.ext fun x y ↦ by
    change ((⊥ : iUbandLang.Congruence M) x.unop y.unop) ↔
      ((⊥ : iUbandLang.Congruence Mᵐᵒᵖ) x y)
    simp [Congruence.bot_rel, MulOpposite.unop_inj]
  rw [isSubdirectlyIrreducible_iff, ← hbot]
  exact (mulOppositeCongIso M).isCompletelyMeetIrred_iff.mpr (isSubdirectlyIrreducible_iff.mp hSI)

private def mulOppositeEquiv {M N : Type*} [IMonoid M] [IMonoid N] (e : M ≃[iUbandLang] N) :
    Mᵐᵒᵖ ≃[iUbandLang] Nᵐᵒᵖ :=
  IMonoid.mkEquiv
    { toFun := fun x ↦ MulOpposite.op (e x.unop), invFun := fun y ↦ MulOpposite.op (e.symm y.unop),
      left_inv := fun x ↦ MulOpposite.unop_injective (e.symm_apply_apply x.unop),
      right_inv := fun y ↦ MulOpposite.unop_injective (e.apply_symm_apply y.unop) }
    (fun x y ↦ MulOpposite.unop_injective (IMonoid.map_mul e y.unop x.unop))
    (MulOpposite.unop_injective (IMonoid.map_one e))
    (fun x ↦ MulOpposite.unop_injective (IMonoid.map_compl e x.unop))

private def twoEquivMulOpposite : Twoᵐᵒᵖ ≃[iUbandLang] Two :=
  IMonoid.mkEquiv
    { toFun := fun x ↦ x.unop, invFun := MulOpposite.op,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    (fun x y ↦ mul_comm y.unop x.unop) rfl (fun _ ↦ rfl)

/-- Every subdirectly irreducible member of `mcOpCloseds` is isomorphic over `iUbandLang` to
`Two` or `M3Op`. -/
theorem equiv_two_or_m3Op_of_isSubdirectlyIrreducible_bundled
    {B : Bundled.{w} iUbandLang.Structure}
    (hB : B ∈ (mcOpCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)))
    (hSI : IsSubdirectlyIrreducible iUbandLang B) :
    Nonempty (B ≃[iUbandLang] Two) ∨ Nonempty (B ≃[iUbandLang] M3Op) := by
  rcases B with ⟨M, str⟩
  have hiu : Bundled.mk M str ∈ iUbandVariety.{w} :=
    iUbandVarGen_le_iUbandCloseds M3Op (mcOpCloseds_def ▸ hB)
  obtain ⟨inst, rfl⟩ := mem_iUbandVariety_mk hiu
  let _ : IUband M := inst
  have hMop_mc : Bundled.of (c := iUbandLang.Structure) Mᵐᵒᵖ ∈ (mcCloseds.{w} : Set _) :=
    (bundled_mem_mcOpCloseds_iff_mulOpposite_mem_mcCloseds M).mp hB
  rcases equiv_two_or_m3_of_isSubdirectlyIrreducible_bundled
      (mkCloseds_eq_mcCloseds.symm.le hMop_mc)
      (isSubdirectlyIrreducible_mulOpposite hSI) with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact Or.inl ⟨(twoEquivMulOpposite.comp (mulOppositeEquiv (M := Mᵐᵒᵖ) e)).comp
      (equivMulOppositeInvol M).symm⟩
  · exact Or.inr ⟨(M3Op.equivMulOpposite.comp (mulOppositeEquiv (M := Mᵐᵒᵖ) e)).comp
      (equivMulOppositeInvol M).symm⟩

/-- Every mirrored reduced basis `iUbandFinEquations ∪ opMkBasisFinEquations wd wa wc` cuts out
the exact model class `mcOpCloseds`. -/
theorem mcOpCloseds_eq_modelsFinEquations_opMkBasis (wd : WeakDistAxiom) (wa : WeakAbsAxiom)
    (wc : WeakCommAxiom) :
    (mcOpCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)) =
      iUbandLang.modelsFinEquations.{0, 0, w}
        (iUbandFinEquations ∪ opMkBasisFinEquations wd wa wc) := by
  ext ⟨M, str⟩
  refine ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩
  · rw [mcOpCloseds_def, iUbandVarGen_def] at hB
    refine modelsFinEquations_anti ?_ hB
    rintro eq (hi | ho)
    · exact mem_finEqTheory_iff.mpr
        (mem_modelsFinEquations_iff.mp (bundled_mem_iUbandVariety M3Op) eq hi)
    · rw [mem_opMkBasisFinEquations_iff] at ho
      have hm3 : iUbandLang.SatisfiesEquation M3 (opTerm eq.2.1) (opTerm eq.2.2) :=
        (satisfies_mkBasisFinEquations_iff_mkAlgebra wd wa wc).mpr inferInstance _ ho
      exact mem_finEqTheory_iff.mpr
        (M3Op.equivMulOpposite.satisfiesEquation_iff.mp
          ((satisfiesEquation_mulOpposite_iff eq.2.1 eq.2.2).mpr hm3))
  · have hiu : Bundled.mk M str ∈ iUbandVariety.{w} :=
      modelsFinEquations_anti Set.subset_union_left hB
    obtain ⟨inst, rfl⟩ := mem_iUbandVariety_mk hiu
    let _ : IUband M := inst
    have hmk_op : MKAlgebra Mᵐᵒᵖ :=
      (satisfies_mkBasisFinEquations_iff_mkAlgebra wd wa wc).mp fun eq heq ↦
        (satisfiesEquation_mulOpposite_iff eq.2.1 eq.2.2).mpr
          ((mem_modelsFinEquations_iff.mp hB) (opFinEquation eq)
            (Or.inr (mem_opMkBasisFinEquations_iff.mpr (by simpa using heq))))
    exact (bundled_mem_mcOpCloseds_iff_mulOpposite_mem_mcCloseds M).mpr
      (mkCloseds_eq_mcCloseds.le ((bundled_mem_mkCloseds_iff Mᵐᵒᵖ).mpr hmk_op))

/-- The deductively closed equational variety `MC^{\mathrm{op}}` generated by `M3Op`. -/
@[expose] def mcOpVariety : iUbandLang.Variety :=
  Variety.ofEquations (iUbandLang.finEqTheory M3Op)
theorem mcOpVariety_def : mcOpVariety = Variety.ofEquations (iUbandLang.finEqTheory M3Op) := rfl

/-- Every mirrored reduced basis `iUbandFinEquations ∪ opMkBasisFinEquations wd wa wc` generates
`mcOpVariety`. -/
theorem ofEquations_iUband_union_opMkBasis_eq_mcOpVariety (wd : WeakDistAxiom) (wa : WeakAbsAxiom)
    (wc : WeakCommAxiom) :
    Variety.ofEquations (iUbandFinEquations ∪ opMkBasisFinEquations wd wa wc) = mcOpVariety := by
  rw [mcOpVariety_def, Variety.ofEquations_eq_iff_modelsFinEquations_eq,
    ← mcOpCloseds_eq_modelsFinEquations_opMkBasis.{0} wd wa wc, mcOpCloseds_def,
    iUbandVarGen_coe_eq_modelsFinEquations]

/-- Every mirrored reduced basis `iUbandFinEquations ∪ opMkBasisFinEquations wd wa wc` induces
`mcOpCloseds`. -/
theorem toHSPCloseds_iUband_union_opMkBasis_eq_mcOpCloseds (wd : WeakDistAxiom) (wa : WeakAbsAxiom)
    (wc : WeakCommAxiom) :
    Variety.toHSPCloseds.{w}
        (Variety.ofEquations (iUbandFinEquations ∪ opMkBasisFinEquations wd wa wc)) =
      mcOpCloseds.{w} := by
  ext B; simp only [ofEquations_iUband_union_opMkBasis_eq_mcOpVariety, mcOpVariety_def,
    Variety.toHSPCloseds_def, Variety.modelsFinEquations_ofEquations,
    ← iUbandVarGen_coe_eq_modelsFinEquations, ← mcOpCloseds_def]

/-- Every proper subvariety of `mcOpCloseds` is contained in `baCloseds`. -/
theorem le_baCloseds_of_lt_mcOpCloseds {V : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds}
    (hV : V < mcOpCloseds.{w}) : V ≤ baCloseds.{w} :=
  le_baCloseds_of_lt_varGen (mcOpCloseds_def ▸ hV) fun _ hQ hSI ↦
    equiv_two_or_m3Op_of_isSubdirectlyIrreducible_bundled (mcOpCloseds_def ▸ hQ) hSI

/-- `mcOpCloseds` covers `baCloseds` in the subvariety lattice of i-ubands. -/
theorem covBy_baCloseds_mcOpCloseds : CovBy (baCloseds.{w}) (mcOpCloseds.{w}) :=
  ⟨baCloseds_lt_mcOpCloseds, fun _ hlt hgt ↦ hlt.not_ge (le_baCloseds_of_lt_mcOpCloseds hgt)⟩

/-! ### Section 6: Lower-Level Covering Snapshot (Figure 10) -/

/-- `slCloseds` covers `⊥` in the subvariety lattice of i-ubands. -/
theorem covBy_bot_slCloseds :
    CovBy (⊥ : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds) (slCloseds.{w}) :=
  bot_covBy_iff.mpr isAtom_slCloseds

/-- `baCloseds` covers `⊥` in the subvariety lattice of i-ubands. -/
theorem covBy_bot_baCloseds :
    CovBy (⊥ : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds) (baCloseds.{w}) :=
  bot_covBy_iff.mpr isAtom_baCloseds

/-- Complete lower-level covering snapshot for the lattice of subvarieties of i-ubands from
Figure 10: all 12 covering edges among `⊥`, `SL`, `BA`, `LB`, `RB`,
`C3s`, `WK` (`IBSL`), `SK` (`KA`), `MC`, `MC^{\mathrm{op}}`, `L3s`, and `R3s`. -/
theorem subvarietyLattice_lower_covers :
    (CovBy (⊥ : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds) (slCloseds.{w}) ∧
      CovBy (⊥ : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds) (baCloseds.{w})) ∧
    (CovBy (slCloseds.{w}) (lbCloseds.{w}) ∧ CovBy (slCloseds.{w}) (rbCloseds.{w}) ∧
      CovBy (slCloseds.{w}) (c3sCloseds.{w}) ∧ CovBy (slCloseds.{w}) (ibslCloseds.{w})) ∧
    (CovBy (baCloseds.{w}) (ibslCloseds.{w}) ∧ CovBy (baCloseds.{w}) (kaCloseds.{w}) ∧
      CovBy (baCloseds.{w}) (mcCloseds.{w}) ∧ CovBy (baCloseds.{w}) (mcOpCloseds.{w})) ∧
    (CovBy (lbCloseds.{w}) (l3sCloseds.{w}) ∧ CovBy (rbCloseds.{w}) (r3sCloseds.{w})) :=
  ⟨⟨covBy_bot_slCloseds, covBy_bot_baCloseds⟩,
   ⟨covBy_slCloseds_lbCloseds, covBy_slCloseds_rbCloseds, covBy_slCloseds_c3sCloseds,
    covBy_slCloseds_ibslCloseds⟩,
   ⟨covBy_baCloseds_ibslCloseds, covBy_baCloseds_kaCloseds, covBy_baCloseds_mcCloseds,
    covBy_baCloseds_mcOpCloseds⟩,
   ⟨covBy_lbCloseds_l3sCloseds, covBy_rbCloseds_r3sCloseds⟩⟩

end Papers.arxiv_2503_10816
