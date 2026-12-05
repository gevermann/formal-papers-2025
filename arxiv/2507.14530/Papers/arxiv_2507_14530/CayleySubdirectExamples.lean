module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanga Bavuma, Francesco G. Russo, Stefano
   Spessato, "On the subdirect product of graph bundles", arXiv:2507.14530,
   https://arxiv.org/abs/2507.14530, DOI: https://doi.org/10.1007/s10986-026-09716-3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14530.CayleyBundles
public import Papers.arxiv_2507_14530.BundleTriviality

/-!
# Concrete Cayley Bundle Examples, Figure 5, and Formalization Note Witnesses

Formalization of the concrete Cayley bundle examples from Section 5.2 (lines 1391–1404 and
1437–1496: Examples 5.7, 5.8, and 5.10, and Figure 5) of Yanga Bavuma, Francesco G. Russo, and
Stefano Spessato, *On the subdirect product of graph bundles* (`arXiv:2507.14530`), inside
`namespace Papers.arxiv_2507_14530`.

## Main declarations

- **Concrete Cayley bundles (Examples 5.7, 5.8, and 5.10)**:
  `zmod3SymmGenSet`, `mulCayleyZMod3IsoCycle3`, `exemUnoBundleIso`, `bundleEquiv_exemUno`,
  `isTrivialBundle_exemUno`, `exemDueBundleIso`, `bundleEquiv_exemDue`,
  `not_isTrivialBundle_exemDue`, `exemLastBundleIso`, `bundleEquiv_exemLast`.
- **Figure 5 (`(K₂ □ C₃) ⊞ M₃`)**: `finalFigGraph`, `finalFigProj`,
  `bundleIsoSubdirectExemLastFinalFig`, `exemLastFinalFigBundleIso`,
  `bundleEquiv_exemLast_finalFig`.
- **Formalization note verification lemmas**: `not_isSymmGenSet_singleton_ofAdd_one_zmod3`,
  `not_isSymmGenSet_zero_one_three_zmod6`, `card_fiberedProduct_zmod3_prod_zmod3_ne_twelve`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.14530`), Section 5.2:
- Example 5.7 (, 1394–1396): `exemUnoBundleIso`, `bundleEquiv_exemUno`,
  `isTrivialBundle_exemUno`.
- Example 5.8 (, 1401–1403): `exemDueBundleIso`, `bundleEquiv_exemDue`,
  `not_isTrivialBundle_exemDue`.
- Example 5.10 & Figure 5 (, 1437–1495): `exemLastBundleIso`,
  `finalFigGraph`, `finalFigProj`, `bundleIsoSubdirectExemLastFinalFig`,
  `exemLastFinalFigBundleIso`.

## Formalization notes

In `main.tex` (`arXiv:2507.14530`):
- Examples 5.7 (1395), 5.8 (1402), and 5.10 (1494) write `S_1 = \{1\}` for `\mathbb{Z}(3)` (and
  single-element lifts `\{(0, 1)\}`, `\{1\}`, `\{(0, 1, 1)\}`), omitting `-1 \equiv 2 \pmod{3}`
  (`not_isSymmGenSet_singleton_ofAdd_one_zmod3`). Symmetrizing to `S_1 = \{1, 2\}` and
  `\{(0, 1), (0, 2)\}`, `\{1, 5\}`, `\{(0, 1, 1), (0, 2, 5)\}` yields the stated bundles over `C_3`.
- Example 5.8 (1402) writes `S_{\phi_2} = \{0, 1, 3\} \subseteq \mathbb{Z}(6)`, containing `0` and
  omitting `5 = -1` (`not_isSymmGenSet_zero_one_three_zmod6`), and writes `\phi_1` for `\phi_2` in
  the bundle triple; `S_0 \cup \widetilde{S}_1 = \{1, 3, 5\}` yields `(M_3, q, C_3)`
  (`exemDueBundleIso`).
- Example 5.10 (1491–1492) writes `\mathbb{Z}(3) \times \mathbb{Z}(3)` in place of
  `\mathbb{Z}(2) \times \mathbb{Z}(3)` from Example 5.7; the former fibered product has cardinality
  `18 \ne 12` (`card_fiberedProduct_zmod3_prod_zmod3_ne_twelve`), whereas
  `(\mathbb{Z}(2) \times \mathbb{Z}(3)) \times_{\mathbb{Z}(3)} \mathbb{Z}(6)` yields
  `(K_2 \square C_3) \boxplus M_3` (`exemLastBundleIso`, `exemLastFinalFigBundleIso`).
-/

@[expose] public section

namespace Papers.arxiv_2507_14530

open SimpleGraph

section ConcreteExamples

private theorem isAdmissibleGenSet_of_commGroup {G : Type*} [CommGroup G] (S : Set G) :
    IsAdmissibleGenSet G S := by
  rw [isAdmissibleGenSet_iff]; intro a h hh; simpa [mul_comm, mul_left_comm] using hh

private theorem isTransversalSection_pair {A B : Type*} [Group A] [Group B] (φ : A →* B)
    {a₁ a₂ : A} {b₁ b₂ : B} (ha₁ : a₁ ≠ 1) (ha₂ : a₂ ≠ 1) (hinv₁ : a₁⁻¹ = a₂) (hinv₂ : a₂⁻¹ = a₁)
    (hbne : b₁ ≠ b₂) (hmap₁ : φ a₁ = b₁) (hmap₂ : φ a₂ = b₂) :
    IsTransversalSection φ {b₁, b₂} {a₁, a₂} := by
  rw [isTransversalSection_iff, isSymmGenSet_iff]
  refine ⟨⟨by rintro (h | h) <;> [exact ha₁ h.symm; exact ha₂ h.symm], ?_⟩, ?_, ?_, ?_⟩
  · rintro _ (rfl | rfl) <;> [exact Or.inr hinv₁; exact Or.inl hinv₂]
  · rintro _ (rfl | rfl) <;> [exact Or.inl hmap₁; exact Or.inr hmap₂]
  · rintro _ (rfl | rfl) _ (rfl | rfl) heq
    · rfl
    · exact absurd (hmap₁.symm.trans (heq.trans hmap₂)) hbne
    · exact absurd (hmap₂.symm.trans (heq.trans hmap₁)) hbne.symm
    · rfl
  · rintro _ (rfl | rfl) <;> [exact ⟨a₁, Or.inl rfl, hmap₁⟩; exact ⟨a₂, Or.inr rfl, hmap₂⟩]

/-- Symmetric generating set `{1, 2}` of `Multiplicative (ZMod 3)`. -/
def zmod3SymmGenSet : Set (Multiplicative (ZMod 3)) :=
  {Multiplicative.ofAdd 1, Multiplicative.ofAdd 2}

theorem zmod3SymmGenSet_def :
    zmod3SymmGenSet = {Multiplicative.ofAdd (1 : ZMod 3), Multiplicative.ofAdd 2} := rfl

@[simp, grind =]
theorem mem_zmod3SymmGenSet_iff {x : Multiplicative (ZMod 3)} :
    x ∈ zmod3SymmGenSet ↔ x = Multiplicative.ofAdd 1 ∨ x = Multiplicative.ofAdd 2 := Iff.rfl

/-- `zmod3SymmGenSet` is a symmetric generating set in `Multiplicative (ZMod 3)`. -/
theorem isSymmGenSet_zmod3SymmGenSet : IsSymmGenSet zmod3SymmGenSet := by
  rw [isSymmGenSet_iff]
  refine ⟨by rintro (h | h) <;> exact absurd (congrArg Multiplicative.toAdd h) (by decide), ?_⟩
  rintro _ (rfl | rfl) <;>
    [exact Or.inr (congrArg Multiplicative.ofAdd (by decide));
     exact Or.inl (congrArg Multiplicative.ofAdd (by decide))]

/-- Explicit graph isomorphism between `mulCayley zmod3SymmGenSet` and `cycleGraph 3`. -/
def mulCayleyZMod3IsoCycle3 : mulCayley zmod3SymmGenSet ≃g cycleGraph 3 where
  toEquiv := Multiplicative.toAdd.trans (ZMod.finEquiv 3).symm.toEquiv
  map_rel_iff' {a b} := by
    rw [mulCayley_adj_iff_inv_mul_mem isSymmGenSet_zmod3SymmGenSet, mem_zmod3SymmGenSet_iff,
      ← Multiplicative.toAdd.injective.eq_iff, ← Multiplicative.toAdd.injective.eq_iff]
    change (cycleGraph 3).Adj ((ZMod.finEquiv 3).symm a.toAdd) ((ZMod.finEquiv 3).symm b.toAdd) ↔
      -a.toAdd + b.toAdd = 1 ∨ -a.toAdd + b.toAdd = 2
    generalize a.toAdd = x; generalize b.toAdd = y; revert x y; decide

@[simp]
theorem mulCayleyZMod3IsoCycle3_apply (x : Multiplicative (ZMod 3)) :
    mulCayleyZMod3IsoCycle3 x = (ZMod.finEquiv 3).symm x.toAdd := rfl

@[simp]
theorem mulCayleyZMod3IsoCycle3_symm_apply (i : Fin 3) :
    mulCayleyZMod3IsoCycle3.symm i = Multiplicative.ofAdd (ZMod.finEquiv 3 i) := rfl

/-! ### 1. Example 5.7: `ZMod 2 × ZMod 3 → ZMod 3` and `(cycleGraph 3 □ K₂)` -/

/-- Second-factor group projection `Multiplicative (ZMod 2 × ZMod 3) →* Multiplicative (ZMod 3)`. -/
def exemUnoHom : Multiplicative (ZMod 2 × ZMod 3) →* Multiplicative (ZMod 3) :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.snd (ZMod 2) (ZMod 3))

theorem exemUnoHom_def :
    exemUnoHom = AddMonoidHom.toMultiplicative (AddMonoidHom.snd (ZMod 2) (ZMod 3)) := rfl

@[simp, grind =]
theorem exemUnoHom_apply (x : Multiplicative (ZMod 2 × ZMod 3)) :
    exemUnoHom x = Multiplicative.ofAdd x.toAdd.2 := rfl

/-- `exemUnoHom` is surjective. -/
theorem surjective_exemUnoHom : Function.Surjective exemUnoHom := fun y ↦
  ⟨Multiplicative.ofAdd (0, y.toAdd), rfl⟩

/-- Kernel generating set `{(1, 0)}` of `exemUnoHom`. -/
def exemUnoKerGenSet : Set (Multiplicative (ZMod 2 × ZMod 3)) := {Multiplicative.ofAdd (1, 0)}

theorem exemUnoKerGenSet_def :
    exemUnoKerGenSet = {Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 3))} := rfl

@[simp, grind =]
theorem mem_exemUnoKerGenSet_iff {x : Multiplicative (ZMod 2 × ZMod 3)} :
    x ∈ exemUnoKerGenSet ↔ x = Multiplicative.ofAdd (1, 0) := Iff.rfl

/-- `exemUnoKerGenSet` is a symmetric generating set in `Multiplicative (ZMod 2 × ZMod 3)`. -/
theorem isSymmGenSet_exemUnoKerGenSet : IsSymmGenSet exemUnoKerGenSet :=
  (isSymmGenSet_iff _).mpr ⟨fun h ↦ absurd (congrArg Multiplicative.toAdd h) (by decide),
    by rintro _ rfl; exact congrArg Multiplicative.ofAdd (by decide)⟩

/-- `exemUnoKerGenSet` is contained in `exemUnoHom.ker`. -/
theorem exemUnoKerGenSet_subset_ker : exemUnoKerGenSet ⊆ exemUnoHom.ker := by rintro _ rfl; rfl

/-- `exemUnoKerGenSet` is admissible in `Multiplicative (ZMod 2 × ZMod 3)`. -/
theorem isAdmissibleGenSet_exemUnoKerGenSet :
    IsAdmissibleGenSet (Multiplicative (ZMod 2 × ZMod 3)) exemUnoKerGenSet :=
  isAdmissibleGenSet_of_commGroup exemUnoKerGenSet

/-- Symmetric `zmod3SymmGenSet`-transversal section `{(0, 1), (0, 2)}` of `exemUnoHom`. -/
def exemUnoTransversal : Set (Multiplicative (ZMod 2 × ZMod 3)) :=
  {Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (0, 2)}

theorem exemUnoTransversal_def :
    exemUnoTransversal =
      {Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 3)), Multiplicative.ofAdd (0, 2)} := rfl

@[simp, grind =]
theorem mem_exemUnoTransversal_iff {x : Multiplicative (ZMod 2 × ZMod 3)} :
    x ∈ exemUnoTransversal ↔
      x = Multiplicative.ofAdd (0, 1) ∨ x = Multiplicative.ofAdd (0, 2) := Iff.rfl

/-- `exemUnoTransversal` is a `zmod3SymmGenSet`-transversal section of `exemUnoHom`. -/
theorem isTransversalSection_exemUnoTransversal :
    IsTransversalSection exemUnoHom zmod3SymmGenSet exemUnoTransversal :=
  isTransversalSection_pair exemUnoHom
    (fun h ↦ absurd (congrArg Multiplicative.toAdd h) (by decide))
    (fun h ↦ absurd (congrArg Multiplicative.toAdd h) (by decide))
    (congrArg Multiplicative.ofAdd (by decide)) (congrArg Multiplicative.ofAdd (by decide))
    (fun h ↦ absurd (congrArg Multiplicative.toAdd h) (by decide)) rfl rfl

/-- Bundle projection onto `cycleGraph 3` for the Cayley bundle of `ZMod 2 × ZMod 3`. -/
def exemUnoProj :
    WeakHom (mulCayley (inducedGenSet exemUnoKerGenSet exemUnoTransversal)) (cycleGraph 3) :=
  (WeakHom.ofIso mulCayleyZMod3IsoCycle3).comp
    (cayleyBundleProj exemUnoHom exemUnoKerGenSet_subset_ker
      isTransversalSection_exemUnoTransversal)

theorem exemUnoProj_def (x : Multiplicative (ZMod 2 × ZMod 3)) :
    exemUnoProj x = (ZMod.finEquiv 3).symm x.toAdd.2 := rfl

@[simp, grind =]
theorem exemUnoProj_apply (x : Multiplicative (ZMod 2 × ZMod 3)) :
    exemUnoProj x = (ZMod.finEquiv 3).symm x.toAdd.2 := rfl

/-- Explicit bundle isomorphism over `cycleGraph 3` identifying the Cayley bundle of
`ZMod 2 × ZMod 3 → ZMod 3` with `(cycleGraph 3 □ completeGraph (Fin 2), trivProj _ _)`. -/
def exemUnoBundleIso :
    BundleIso
      (mulCayley (inducedGenSet exemUnoKerGenSet exemUnoTransversal)) exemUnoProj
      (cycleGraph 3 □ completeGraph (Fin 2)) (trivProj (cycleGraph 3) (completeGraph (Fin 2))) where
  toIso :=
    { toFun := fun a ↦ ((ZMod.finEquiv 3).symm a.toAdd.2, (ZMod.finEquiv 2).symm a.toAdd.1)
      invFun := fun ij ↦ Multiplicative.ofAdd (ZMod.finEquiv 2 ij.2, ZMod.finEquiv 3 ij.1)
      left_inv := fun a ↦ Multiplicative.toAdd.injective
        (Prod.ext ((ZMod.finEquiv 2).apply_symm_apply a.toAdd.1)
          ((ZMod.finEquiv 3).apply_symm_apply a.toAdd.2))
      right_inv := fun ij ↦ Prod.ext ((ZMod.finEquiv 3).symm_apply_apply ij.1)
        ((ZMod.finEquiv 2).symm_apply_apply ij.2)
      map_rel_iff' := fun {a b} ↦ by
        rw [mulCayley_adj_iff_inv_mul_mem (isSymmGenSet_inducedGenSet
            isSymmGenSet_exemUnoKerGenSet isTransversalSection_exemUnoTransversal),
          mem_inducedGenSet_iff, mem_exemUnoKerGenSet_iff, mem_exemUnoTransversal_iff]
        simp only [← Multiplicative.toAdd.injective.eq_iff]
        change (cycleGraph 3 □ completeGraph (Fin 2)).Adj
            ((ZMod.finEquiv 3).symm a.toAdd.2, (ZMod.finEquiv 2).symm a.toAdd.1)
            ((ZMod.finEquiv 3).symm b.toAdd.2, (ZMod.finEquiv 2).symm b.toAdd.1) ↔
          -a.toAdd + b.toAdd = (1, 0) ∨ -a.toAdd + b.toAdd = (0, 1) ∨ -a.toAdd + b.toAdd = (0, 2)
        generalize a.toAdd = p; generalize b.toAdd = q; revert p q; decide }
  proj_comp _ := rfl

@[simp]
theorem exemUnoBundleIso_apply (a : Multiplicative (ZMod 2 × ZMod 3)) :
    exemUnoBundleIso a =
      ((ZMod.finEquiv 3).symm a.toAdd.2, (ZMod.finEquiv 2).symm a.toAdd.1) := rfl

/-- The Cayley bundle of `ZMod 2 × ZMod 3 → ZMod 3` is bundle-equivalent over `cycleGraph 3` to
`(cycleGraph 3 □ completeGraph (Fin 2), trivProj _ _)`. -/
theorem bundleEquiv_exemUno :
    BundleEquiv
      (mulCayley (inducedGenSet exemUnoKerGenSet exemUnoTransversal)) exemUnoProj
      (cycleGraph 3 □ completeGraph (Fin 2)) (trivProj (cycleGraph 3) (completeGraph (Fin 2))) :=
  exemUnoBundleIso.toBundleEquiv

/-- The Cayley bundle of `ZMod 2 × ZMod 3 → ZMod 3` is a trivial `K₂`-bundle over `cycleGraph 3`. -/
theorem isTrivialBundle_exemUno :
    IsTrivialBundle (completeGraph (Fin 2))
      (mulCayley (inducedGenSet exemUnoKerGenSet exemUnoTransversal))
      (cycleGraph 3) exemUnoProj := bundleEquiv_exemUno

/-! ### 2. Example 5.8: `ZMod 6 → ZMod 3` and `moebiusLadder3` -/

/-- Canonical reduction group homomorphism `Multiplicative (ZMod 6) →* Multiplicative (ZMod 3)`. -/
def exemDueHom : Multiplicative (ZMod 6) →* Multiplicative (ZMod 3) :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)).toAddMonoidHom

theorem exemDueHom_def :
    exemDueHom =
      AddMonoidHom.toMultiplicative (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)).toAddMonoidHom :=
  rfl

@[simp, grind =]
theorem exemDueHom_apply (x : Multiplicative (ZMod 6)) :
    exemDueHom x = Multiplicative.ofAdd (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) x.toAdd) := rfl

/-- `exemDueHom` is surjective. -/
theorem surjective_exemDueHom : Function.Surjective exemDueHom := fun y ↦ by
  obtain ⟨x, hx⟩ := ZMod.castHom_surjective (by decide : 3 ∣ 6) y.toAdd
  exact ⟨Multiplicative.ofAdd x, by simpa using congrArg Multiplicative.ofAdd hx⟩

/-- Kernel generating set `{3}` of `exemDueHom`. -/
def exemDueKerGenSet : Set (Multiplicative (ZMod 6)) := {Multiplicative.ofAdd 3}

theorem exemDueKerGenSet_def : exemDueKerGenSet = {Multiplicative.ofAdd (3 : ZMod 6)} := rfl

@[simp, grind =]
theorem mem_exemDueKerGenSet_iff {x : Multiplicative (ZMod 6)} :
    x ∈ exemDueKerGenSet ↔ x = Multiplicative.ofAdd 3 := Iff.rfl

/-- `exemDueKerGenSet` is a symmetric generating set in `Multiplicative (ZMod 6)`. -/
theorem isSymmGenSet_exemDueKerGenSet : IsSymmGenSet exemDueKerGenSet :=
  (isSymmGenSet_iff _).mpr ⟨fun h ↦ absurd (congrArg Multiplicative.toAdd h) (by decide),
    by rintro _ rfl; exact congrArg Multiplicative.ofAdd (by decide)⟩

/-- `exemDueKerGenSet` is contained in `exemDueHom.ker`. -/
theorem exemDueKerGenSet_subset_ker : exemDueKerGenSet ⊆ exemDueHom.ker := by
  rintro _ rfl
  exact SetLike.mem_coe.mpr (MonoidHom.mem_ker.mpr (congrArg Multiplicative.ofAdd (by decide)))

/-- `exemDueKerGenSet` is admissible in `Multiplicative (ZMod 6)`. -/
theorem isAdmissibleGenSet_exemDueKerGenSet :
    IsAdmissibleGenSet (Multiplicative (ZMod 6)) exemDueKerGenSet :=
  isAdmissibleGenSet_of_commGroup exemDueKerGenSet

/-- Symmetric `zmod3SymmGenSet`-transversal section `{1, 5}` of `exemDueHom`. -/
def exemDueTransversal : Set (Multiplicative (ZMod 6)) :=
  {Multiplicative.ofAdd 1, Multiplicative.ofAdd 5}

theorem exemDueTransversal_def :
    exemDueTransversal = {Multiplicative.ofAdd (1 : ZMod 6), Multiplicative.ofAdd 5} := rfl

@[simp, grind =]
theorem mem_exemDueTransversal_iff {x : Multiplicative (ZMod 6)} :
    x ∈ exemDueTransversal ↔ x = Multiplicative.ofAdd 1 ∨ x = Multiplicative.ofAdd 5 := Iff.rfl

/-- `exemDueTransversal` is a `zmod3SymmGenSet`-transversal section of `exemDueHom`. -/
theorem isTransversalSection_exemDueTransversal :
    IsTransversalSection exemDueHom zmod3SymmGenSet exemDueTransversal :=
  isTransversalSection_pair exemDueHom
    (fun h ↦ absurd (congrArg Multiplicative.toAdd h) (by decide))
    (fun h ↦ absurd (congrArg Multiplicative.toAdd h) (by decide))
    (congrArg Multiplicative.ofAdd (by decide)) (congrArg Multiplicative.ofAdd (by decide))
    (fun h ↦ absurd (congrArg Multiplicative.toAdd h) (by decide))
    (congrArg Multiplicative.ofAdd (by decide)) (congrArg Multiplicative.ofAdd (by decide))

/-- Bundle projection onto `cycleGraph 3` for the Cayley bundle of `ZMod 6`. -/
def exemDueProj :
    WeakHom (mulCayley (inducedGenSet exemDueKerGenSet exemDueTransversal)) (cycleGraph 3) :=
  (WeakHom.ofIso mulCayleyZMod3IsoCycle3).comp
    (cayleyBundleProj exemDueHom exemDueKerGenSet_subset_ker
      isTransversalSection_exemDueTransversal)

theorem exemDueProj_def (x : Multiplicative (ZMod 6)) :
    exemDueProj x = (ZMod.finEquiv 3).symm (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) x.toAdd) :=
  rfl

@[simp, grind =]
theorem exemDueProj_apply (x : Multiplicative (ZMod 6)) :
    exemDueProj x = (ZMod.finEquiv 3).symm (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) x.toAdd) :=
  rfl

/-- Explicit bundle isomorphism over `cycleGraph 3` identifying the Cayley bundle of
`ZMod 6 → ZMod 3` (with `S₀ = {3}`, `S₁ = {1, 2}`, `S₁_tilde = {1, 5}`) with
`(moebiusLadder3, moebiusLadder3Proj)`. -/
def exemDueBundleIso :
    BundleIso
      (mulCayley (inducedGenSet exemDueKerGenSet exemDueTransversal)) exemDueProj
      moebiusLadder3 moebiusLadder3Proj where
  toIso :=
    { toEquiv := Multiplicative.toAdd.trans ((ZMod.finEquiv 6).symm.toEquiv.trans
        { toFun := fun k ↦ (⟨k.val % 3, Nat.mod_lt _ (by decide)⟩, ⟨k.val / 3, by omega⟩)
          invFun := fun ij ↦ ⟨3 * ij.2.val + ij.1.val, by omega⟩
          left_inv := by decide, right_inv := by decide })
      map_rel_iff' := fun {a b} ↦ by
        rw [mulCayley_adj_iff_inv_mul_mem (isSymmGenSet_inducedGenSet
            isSymmGenSet_exemDueKerGenSet isTransversalSection_exemDueTransversal),
          mem_inducedGenSet_iff, mem_exemDueKerGenSet_iff, mem_exemDueTransversal_iff]
        simp only [← Multiplicative.toAdd.injective.eq_iff]
        let f : ZMod 6 → Fin 3 × Fin 2 := fun x ↦
          let k := (ZMod.finEquiv 6).symm x
          (⟨k.val % 3, Nat.mod_lt _ (by decide)⟩, ⟨k.val / 3, by omega⟩)
        change moebiusLadder3.Adj (f a.toAdd) (f b.toAdd) ↔
          -a.toAdd + b.toAdd = 3 ∨ -a.toAdd + b.toAdd = 1 ∨ -a.toAdd + b.toAdd = 5
        generalize a.toAdd = x; generalize b.toAdd = y; revert x y; decide }
  proj_comp a := by
    let k : ZMod 6 → Fin 6 := (ZMod.finEquiv 6).symm
    change (⟨(k a.toAdd).val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
      (ZMod.finEquiv 3).symm (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) a.toAdd)
    generalize a.toAdd = x; revert x; decide

/-- The Cayley bundle of `ZMod 6 → ZMod 3` is bundle-equivalent over `cycleGraph 3` to
`(moebiusLadder3, moebiusLadder3Proj)`. -/
theorem bundleEquiv_exemDue :
    BundleEquiv
      (mulCayley (inducedGenSet exemDueKerGenSet exemDueTransversal)) exemDueProj
      moebiusLadder3 moebiusLadder3Proj := exemDueBundleIso.toBundleEquiv

/-- The Cayley bundle of `ZMod 6 → ZMod 3` is not a trivial `K₂`-bundle over `cycleGraph 3`. -/
theorem not_isTrivialBundle_exemDue :
    ¬ IsTrivialBundle (completeGraph (Fin 2))
      (mulCayley (inducedGenSet exemDueKerGenSet exemDueTransversal))
      (cycleGraph 3) exemDueProj := fun htriv ↦
  not_isTrivialBundle_moebiusLadder3 (htriv.of_bundleEquiv bundleEquiv_exemDue.symm)

/-! ### 3. Example 5.10 and Figure 5 -/

/-- Bundle projection onto `cycleGraph 3` for the Cayley bundle of
`fiberedProduct exemUnoHom exemDueHom`. -/
def exemLastProj :
    WeakHom
      (mulCayley (inducedGenSet
        (fiberedKernelGenSet (φ₁ := exemUnoHom) (φ₂ := exemDueHom)
          exemUnoKerGenSet exemDueKerGenSet)
        (fiberedTransversalSection exemUnoHom exemDueHom exemUnoTransversal exemDueTransversal)))
      (cycleGraph 3) :=
  (WeakHom.ofIso mulCayleyZMod3IsoCycle3).comp
    (cayleyBundleProj (fiberedProductProj exemUnoHom exemDueHom)
      (fiberedKernelGenSet_subset_ker exemUnoKerGenSet exemDueKerGenSet)
      (isTransversalSection_fiberedTransversalSection
        isTransversalSection_exemUnoTransversal isTransversalSection_exemDueTransversal))

theorem exemLastProj_def (u : fiberedProduct exemUnoHom exemDueHom) :
    exemLastProj u = exemUnoProj u.1.1 := rfl

@[simp, grind =]
theorem exemLastProj_apply (u : fiberedProduct exemUnoHom exemDueHom) :
    exemLastProj u = (ZMod.finEquiv 3).symm u.1.1.toAdd.2 := rfl

/-- Explicit bundle isomorphism over `cycleGraph 3` identifying the Cayley bundle of
`fiberedProduct exemUnoHom exemDueHom` with `(C₃ □ K₂) ⊞ M₃`. -/
def exemLastBundleIso :
    BundleIso
      (mulCayley (inducedGenSet
        (fiberedKernelGenSet (φ₁ := exemUnoHom) (φ₂ := exemDueHom)
          exemUnoKerGenSet exemDueKerGenSet)
        (fiberedTransversalSection exemUnoHom exemDueHom exemUnoTransversal exemDueTransversal)))
      exemLastProj
      (subdirectGraph
        (cycleGraph 3 □ completeGraph (Fin 2)) (trivProj (cycleGraph 3) (completeGraph (Fin 2)))
        moebiusLadder3 moebiusLadder3Proj)
      (subdirectProj (trivProj (cycleGraph 3) (completeGraph (Fin 2))) moebiusLadder3Proj) :=
  let X₁ := mulCayley (inducedGenSet exemUnoKerGenSet exemUnoTransversal)
  let p₁ := cayleyBundleProj exemUnoHom exemUnoKerGenSet_subset_ker
    isTransversalSection_exemUnoTransversal
  let X₂ := mulCayley (inducedGenSet exemDueKerGenSet exemDueTransversal)
  let p₂ := cayleyBundleProj exemDueHom exemDueKerGenSet_subset_ker
    isTransversalSection_exemDueTransversal
  BundleIso.trans
    { toIso :=
        { toFun := fun u ↦ ⟨u.1, congrArg mulCayleyZMod3IsoCycle3 u.2⟩
          invFun := fun v ↦ ⟨v.1, mulCayleyZMod3IsoCycle3.injective v.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_rel_iff' := fun {a b} ↦ by
            let a' : {xy : Multiplicative (ZMod 2 × ZMod 3) × Multiplicative (ZMod 6) //
              p₁ xy.1 = p₂ xy.2} := ⟨a.1, a.2⟩
            let b' : {xy : Multiplicative (ZMod 2 × ZMod 3) × Multiplicative (ZMod 6) //
              p₁ xy.1 = p₂ xy.2} := ⟨b.1, b.2⟩
            let a'' : {xy : Multiplicative (ZMod 2 × ZMod 3) × Multiplicative (ZMod 6) //
              exemUnoProj xy.1 = exemDueProj xy.2} :=
              ⟨a.1, congrArg mulCayleyZMod3IsoCycle3 a.2⟩
            let b'' : {xy : Multiplicative (ZMod 2 × ZMod 3) × Multiplicative (ZMod 6) //
              exemUnoProj xy.1 = exemDueProj xy.2} :=
              ⟨b.1, congrArg mulCayleyZMod3IsoCycle3 b.2⟩
            have hsub := mulCayley_fiberedProduct_eq_subdirectGraph isSymmGenSet_zmod3SymmGenSet
              isTransversalSection_exemUnoTransversal isTransversalSection_exemDueTransversal
              isSymmGenSet_exemUnoKerGenSet exemUnoKerGenSet_subset_ker
              isSymmGenSet_exemDueKerGenSet exemDueKerGenSet_subset_ker
            have h1 := subdirectGraph_adj_iff_cases X₁ exemUnoProj X₂ exemDueProj a'' b''
            have h2 := subdirectGraph_adj_iff_cases X₁ p₁ X₂ p₂ a' b'
            have h3 : (mulCayley _).Adj a b ↔ (subdirectGraph X₁ p₁ X₂ p₂).Adj a' b' :=
              Iff.of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj hsub) a) b)
            have hadj : (cycleGraph 3).Adj (exemUnoProj a.1.1) (exemUnoProj b.1.1) ↔
                (mulCayley zmod3SymmGenSet).Adj (p₁ a.1.1) (p₁ b.1.1) :=
              mulCayleyZMod3IsoCycle3.map_adj_iff
            exact h1.trans ((or_congr_right (or_congr_right
              (and_congr_right fun _ ↦ and_congr_right fun _ ↦ hadj))).trans
              (h2.symm.trans h3.symm)) }
      proj_comp := fun _ ↦ rfl }
    (exemUnoBundleIso.subdirectProd exemDueBundleIso)

/-- Coordinate evaluation of `exemLastBundleIso`. -/
theorem exemLastBundleIso_apply_coe (u : fiberedProduct exemUnoHom exemDueHom) :
    (exemLastBundleIso u).1 = (exemUnoBundleIso u.1.1, exemDueBundleIso u.1.2) := rfl

/-- Bundle equivalence over `cycleGraph 3` between the Cayley bundle of
`(ZMod 2 × ZMod 3) ×_{ZMod 3} ZMod 6` and `(C₃ □ K₂) ⊞ M₃`. -/
theorem bundleEquiv_exemLast :
    BundleEquiv
      (mulCayley (inducedGenSet
        (fiberedKernelGenSet (φ₁ := exemUnoHom) (φ₂ := exemDueHom)
          exemUnoKerGenSet exemDueKerGenSet)
        (fiberedTransversalSection exemUnoHom exemDueHom exemUnoTransversal exemDueTransversal)))
      exemLastProj
      (subdirectGraph
        (cycleGraph 3 □ completeGraph (Fin 2)) (trivProj (cycleGraph 3) (completeGraph (Fin 2)))
        moebiusLadder3 moebiusLadder3Proj)
      (subdirectProj (trivProj (cycleGraph 3) (completeGraph (Fin 2))) moebiusLadder3Proj) :=
  exemLastBundleIso.toBundleEquiv

/-- Directed edges of `finalFigGraph` matching Figure 5 (`main.tex` lines 1454–1483),
where vertices `0..3` are `1a..1d`, `4..7` are `2a..2d`, and `8..11` are `3a..3d`. -/
def finalFigDirectedEdge (u v : Fin 12) : Bool :=
  (u.val, v.val) ∈
    [ (0, 1), (1, 2), (2, 3), (3, 0),
      (4, 5), (5, 6), (6, 7), (7, 4),
      (8, 9), (9, 10), (10, 11), (11, 8),
      (0, 4), (1, 5), (2, 6), (3, 7),
      (8, 4), (9, 5), (10, 6), (11, 7),
      (0, 11), (1, 10), (2, 9), (3, 8) ]

/-- The `12`-vertex graph depicted in Figure 5 (`main.tex` lines 1437–1485). -/
def finalFigGraph : SimpleGraph (Fin 12) where
  Adj u v := finalFigDirectedEdge u v || finalFigDirectedEdge v u
  symm.symm _ _ h := Bool.or_comm _ _ ▸ h
  loopless.irrefl := by decide

/-- Definitional expansion of adjacency in `finalFigGraph`. -/
theorem finalFigGraph_adj (u v : Fin 12) :
    finalFigGraph.Adj u v ↔ (finalFigDirectedEdge u v || finalFigDirectedEdge v u) = true :=
  Iff.rfl

instance instDecidableRelFinalFigGraphAdj : DecidableRel finalFigGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((finalFigDirectedEdge u v || finalFigDirectedEdge v u) = true))

/-- Projection `finalFigProj : WeakHom finalFigGraph (cycleGraph 3)` sending vertex `i` to its
square index `i / 4 : Fin 3` (`1* ↦ 0`, `2* ↦ 1`, `3* ↦ 2`). -/
def finalFigProj : WeakHom finalFigGraph (cycleGraph 3) where
  toFun i := ⟨i.val / 4, by omega⟩
  map_adj_or_eq' {u v} h :=
    (by decide : ∀ a b : Fin 12, finalFigGraph.Adj a b →
      (⟨a.val / 4, by omega⟩ : Fin 3) = ⟨b.val / 4, by omega⟩ ∨
      (cycleGraph 3).Adj ⟨a.val / 4, by omega⟩ ⟨b.val / 4, by omega⟩) u v h

@[simp, grind =]
theorem finalFigProj_apply (i : Fin 12) : (finalFigProj i).val = i.val / 4 := rfl

/-- Explicit bundle isomorphism over `cycleGraph 3` identifying `(C₃ □ K₂) ⊞ M₃` with the
`12`-vertex graph `(finalFigGraph, finalFigProj)` depicted in Figure 5. -/
def bundleIsoSubdirectExemLastFinalFig :
    BundleIso
      (subdirectGraph
        (cycleGraph 3 □ completeGraph (Fin 2)) (trivProj (cycleGraph 3) (completeGraph (Fin 2)))
        moebiusLadder3 moebiusLadder3Proj)
      (subdirectProj (trivProj (cycleGraph 3) (completeGraph (Fin 2))) moebiusLadder3Proj)
      finalFigGraph finalFigProj :=
  let toF : {xy : (Fin 3 × Fin 2) × (Fin 3 × Fin 2) //
      trivProj (cycleGraph 3) (completeGraph (Fin 2)) xy.1 = moebiusLadder3Proj xy.2} → Fin 12 :=
    fun u ↦
      let s : ℕ := if u.1.2.2 = 0 then u.1.1.2.val else 3 - u.1.1.2.val
      ⟨4 * u.1.1.1.val + s, by
        have hk := u.1.1.1.isLt; have hb := u.1.1.2.isLt
        dsimp only [s]; split_ifs <;> omega⟩
  let invF : Fin 12 → {xy : (Fin 3 × Fin 2) × (Fin 3 × Fin 2) //
      trivProj (cycleGraph 3) (completeGraph (Fin 2)) xy.1 = moebiusLadder3Proj xy.2} := fun i ↦
    let k : Fin 3 := ⟨i.val / 4, by omega⟩
    let s := i.val % 4
    have hs : s < 4 := Nat.mod_lt _ (by decide)
    let b₁ : Fin 2 := ⟨if s < 2 then s else 3 - s, by split_ifs <;> omega⟩
    let b₂ : Fin 2 := ⟨if s < 2 then 0 else 1, by split_ifs <;> omega⟩
    ⟨((k, b₁), (k, b₂)), rfl⟩
  have hleft : Function.LeftInverse invF toF := fun u ↦ by
    rcases u with ⟨⟨⟨k, b₁⟩, ⟨k', b₂⟩⟩, h⟩
    have hk : k = k' := h; subst hk; revert k b₁ b₂; decide
  have hright : Function.RightInverse invF toF := by decide
  have hrel_inv : ∀ i j : Fin 12,
      (subdirectGraph
          (cycleGraph 3 □ completeGraph (Fin 2)) (trivProj (cycleGraph 3) (completeGraph (Fin 2)))
          moebiusLadder3 moebiusLadder3Proj).Adj (invF i) (invF j) ↔
        finalFigGraph.Adj i j := by decide
  have hrel : ∀ u v, finalFigGraph.Adj (toF u) (toF v) ↔
      (subdirectGraph
          (cycleGraph 3 □ completeGraph (Fin 2)) (trivProj (cycleGraph 3) (completeGraph (Fin 2)))
          moebiusLadder3 moebiusLadder3Proj).Adj u v := fun u v ↦ by
    have h := (hrel_inv (toF u) (toF v)).symm; rw [hleft u, hleft v] at h; exact h
  { toIso := ⟨⟨toF, invF, hleft, hright⟩, hrel _ _⟩
    proj_comp := fun u ↦ Fin.ext <| by
      dsimp only [toF]
      change (4 * u.1.1.1.val +
        (if u.1.2.2 = 0 then u.1.1.2.val else 3 - u.1.1.2.val)) / 4 = u.1.1.1.val
      have hb := u.1.1.2.isLt; split_ifs <;> omega }

/-- Explicit bundle isomorphism over `cycleGraph 3` between the Cayley bundle of
`(ZMod 2 × ZMod 3) ×_{ZMod 3} ZMod 6` and `(finalFigGraph, finalFigProj)` of Figure 5.
-/
def exemLastFinalFigBundleIso :
    BundleIso
      (mulCayley (inducedGenSet
        (fiberedKernelGenSet (φ₁ := exemUnoHom) (φ₂ := exemDueHom)
          exemUnoKerGenSet exemDueKerGenSet)
        (fiberedTransversalSection exemUnoHom exemDueHom exemUnoTransversal exemDueTransversal)))
      exemLastProj
      finalFigGraph finalFigProj :=
  exemLastBundleIso.trans bundleIsoSubdirectExemLastFinalFig

/-- Bundle equivalence over `cycleGraph 3` between the Cayley bundle of
`(ZMod 2 × ZMod 3) ×_{ZMod 3} ZMod 6` and `(finalFigGraph, finalFigProj)`. -/
theorem bundleEquiv_exemLast_finalFig :
    BundleEquiv
      (mulCayley (inducedGenSet
        (fiberedKernelGenSet (φ₁ := exemUnoHom) (φ₂ := exemDueHom)
          exemUnoKerGenSet exemDueKerGenSet)
        (fiberedTransversalSection exemUnoHom exemDueHom exemUnoTransversal exemDueTransversal)))
      exemLastProj
      finalFigGraph finalFigProj :=
  exemLastFinalFigBundleIso.toBundleEquiv

/-! ### 4. Formalization Notes Verification Lemmas -/

/-- `{1}` in `Multiplicative (ZMod 3)` is not a symmetric generating set because its inverse `2`
is omitted. -/
theorem not_isSymmGenSet_singleton_ofAdd_one_zmod3 :
    ¬ IsSymmGenSet ({Multiplicative.ofAdd (1 : ZMod 3)} : Set (Multiplicative (ZMod 3))) := by
  rw [isSymmGenSet_iff]; rintro ⟨_, hsymm⟩
  have hmem := hsymm (Multiplicative.ofAdd 1) (Set.mem_singleton _)
  rw [Set.mem_singleton_iff] at hmem
  exact absurd (congrArg Multiplicative.toAdd hmem) (by decide)

/-- `{0, 1, 3}` in `Multiplicative (ZMod 6)` is not a symmetric generating set because it contains
the identity `0` (and omits `-1 = 5`). -/
theorem not_isSymmGenSet_zero_one_three_zmod6 :
    ¬ IsSymmGenSet
      ({Multiplicative.ofAdd (0 : ZMod 6), Multiplicative.ofAdd 1, Multiplicative.ofAdd 3} :
        Set (Multiplicative (ZMod 6))) := by
  rw [isSymmGenSet_iff]; exact fun ⟨h1, _⟩ ↦ h1 (Or.inl rfl)

private theorem natCard_fiberedProduct_eq {G₁ G₂ H : Type*} [Group G₁] [Group G₂] [Group H]
    [Fintype G₁] [Fintype G₂] [DecidableEq H] (f₁ : G₁ →* H) (f₂ : G₂ →* H) :
    Nat.card (fiberedProduct f₁ f₂) =
      Fintype.card {xy : G₁ × G₂ // decide (f₁ xy.1 = f₂ xy.2) = true} := by
  rw [← Nat.card_eq_fintype_card]; exact Nat.card_congr
    { toFun := fun u ↦ ⟨u.1, decide_eq_true (mem_fiberedProduct_iff.mp u.2)⟩
      invFun := fun u ↦ ⟨u.1, mem_fiberedProduct_iff.mpr (of_decide_eq_true u.2)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Replacing `ZMod 2 × ZMod 3` by `ZMod 3 × ZMod 3` yields a fibered product with `ZMod 6` over
`ZMod 3` of cardinality `18 ≠ 12`, confirming `(ZMod 2 × ZMod 3) ×_{ZMod 3} ZMod 6` (`12` elements)
as the intended group for `(K₂ □ C₃) ⊞ M₃`. -/
theorem card_fiberedProduct_zmod3_prod_zmod3_ne_twelve :
    Nat.card (fiberedProduct exemUnoHom exemDueHom) = 12 ∧
      Nat.card (fiberedProduct
        (AddMonoidHom.toMultiplicative (AddMonoidHom.snd (ZMod 3) (ZMod 3))) exemDueHom) = 18 := by
  rw [natCard_fiberedProduct_eq, natCard_fiberedProduct_eq]
  exact ⟨by decide, by decide⟩

end ConcreteExamples

end Papers.arxiv_2507_14530
