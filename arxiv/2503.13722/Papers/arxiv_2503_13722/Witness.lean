module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanja Rukavina, Vladimir D. Tonchev,
   "Symmetric 2-(35,17,8) designs with an automorphism of order 2", arXiv:2503.13722,
   https://arxiv.org/abs/2503.13722. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.DifferenceSet
public import PaperLib.Combinatorics.BlockDesign.HadamardExtension

/-!
# Explicit Witness Constructions for Symmetric `2-(35, 17, 8)` Designs and Order-2 Involutions

Explicit constructions of symmetric `2-(35, 17, 8)` designs admitting nontrivial order-`2`
automorphisms for every admissible fixed-point count `f ∈ {3, 5, 7, 9, 11, 15}`, together with
corresponding `3-(36, 18, 8)` Hadamard `3`-design extensions:

1. **The `S₈`-invariant design `D₃₅` (`f ∈ {3, 7, 11, 15}`)**: realized on `3`-subsets of `Fin 7`
   (identified with `4`-subsets of `Fin 8` containing `0`), with blocks
   `{T | #(T ∩ S) ≠ 1}`, realizing `f = 15, 7, 3` via `Fin 7` involutions `(0 1)`,
   `(0 1)(2 3)`, `(0 1)(2 3)(4 5)`, and `f = 11` via the fixed-point-free `Fin 8` involution
   `(0 1)(2 3)(4 5)(6 7)` modulo complementation.
2. **The Latin-6 Hadamard design (`f = 5`)**: realized from the `(36, 15, 6)`-difference set
   `{d ≠ 0 | d₁ = 0 ∨ d₂ = 0 ∨ d₁ + d₂ = 0}` in `ZMod 6 × ZMod 6`, normalized to a `36 × 36`
   Hadamard matrix whose coordinate-swap involution fixes `5` points.
3. **A `ℤ₆ × ℤ₃`-invariant design (`f = 9`)**: explicit `4`-orbit symmetric `2-(35, 17, 8)` design
   on `Fin 35` whose central involution `s₆³` fixes `9` points.
4. **Canonical `Fin 35` realizability and `3-(36, 18, 8)` Hadamard extensions**: combined theorem
   covering all `f ∈ {3, 5, 7, 9, 11, 15}` on `Fin 35`, plus explicit `3-(36, 18, 8)` extensions.

## Main declarations

- `Papers.«arxiv-2503.13722».D35Point`, `Papers.«arxiv-2503.13722».d35Blocks`,
  `Papers.«arxiv-2503.13722».isSymmetricBIBD_d35Blocks`: the `S₈`-symmetric `2-(35, 17, 8)` design
  and involutions realizing `f = 15, 11, 7, 3`.
- `Papers.«arxiv-2503.13722».latin6DiffSet`,
  `Papers.«arxiv-2503.13722».isDifferenceSet_latin6DiffSet`,
  `Papers.«arxiv-2503.13722».latin6Design`,
  `Papers.«arxiv-2503.13722».isSymmetricBIBD_latin6Design`: the Latin-6 Hadamard
  `2-(35, 17, 8)` design realizing `f = 5`.
- `Papers.«arxiv-2503.13722».designF9`, `Papers.«arxiv-2503.13722».isSymmetricBIBD_designF9`:
  the `ℤ₆ × ℤ₃`-invariant `2-(35, 17, 8)` design realizing `f = 9`.
- `Papers.«arxiv-2503.13722».exists_isSymmetricBIBD_35_17_8_with_involution`: full realizability
  of every `f ∈ {3, 5, 7, 9, 11, 15}` on `Fin 35`.
- `Papers.«arxiv-2503.13722».d35HadamardExtend`, `Papers.«arxiv-2503.13722».latin6HadamardExtend`,
  `Papers.«arxiv-2503.13722».designF9HadamardExtend`: explicit `3-(36, 18, 8)` Hadamard
  `3`-design extensions.

## Source correspondence

- `main.tex`:
  - Section 2 (`\label{d35}`): existence witnesses on `Fin 35` for all six admissible fixed-point
    counts `f ∈ {3, 5, 7, 9, 11, 15}` in the order-2 involution classification.
  - Section 3 (`\label{3des}`): explicit `3-(36, 18, 8)` Hadamard `3`-design extensions.
-/

public section

namespace Papers.arxiv_2503_13722

open scoped Finset

/-! ### 1. The `S₈`-Symmetric Design `D₃₅` (`f ∈ {3, 7, 11, 15}`) -/

section D35Construction

/-- Point carrier for `D₃₅`: the `35` three-element subsets of `Fin 7`. -/
abbrev D35Point : Type := ((Finset.univ : Finset (Fin 7)).powersetCard 3)

private lemma card_d35Point : Fintype.card D35Point = 35 := by
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

/-- The block of `D₃₅` indexed by `S : D35Point`, consisting of all `T` with `#(T ∩ S) ≠ 1`. -/
@[expose] def d35Block (S : D35Point) : Finset D35Point :=
  Finset.univ.filter fun T ↦ #(T.1 ∩ S.1) ≠ 1

/-- Definitional unfolding of `d35Block`. -/
lemma d35Block_def (S : D35Point) :
    d35Block S = Finset.univ.filter fun T ↦ #(T.1 ∩ S.1) ≠ 1 := rfl

/-- Membership characterization for `d35Block`. -/
@[simp, grind =]
lemma mem_d35Block_iff {S T : D35Point} : T ∈ d35Block S ↔ #(T.1 ∩ S.1) ≠ 1 := by
  simp [d35Block]

/-- The symmetric `2-(35, 17, 8)` block family `D₃₅`. -/
@[expose] def d35Blocks : Finset (Finset D35Point) := Finset.univ.image d35Block

/-- Definitional unfolding of `d35Blocks`. -/
lemma d35Blocks_def : d35Blocks = Finset.univ.image d35Block := rfl

/-- Action of `Equiv.Perm (Fin 7)` on `D35Point`. -/
def d35PermOfFin7 (g : Equiv.Perm (Fin 7)) : Equiv.Perm D35Point where
  toFun S := ⟨S.1.map g.toEmbedding,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_map, (Finset.mem_powersetCard.mp S.2).2]⟩⟩
  invFun S := ⟨S.1.map g⁻¹.toEmbedding,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_map, (Finset.mem_powersetCard.mp S.2).2]⟩⟩
  left_inv S := Subtype.ext (by ext x; simp [Finset.mem_map_equiv, Equiv.Perm.inv_def])
  right_inv S := Subtype.ext (by ext x; simp [Finset.mem_map_equiv, Equiv.Perm.inv_def])

@[simp]
private lemma d35PermOfFin7_val (g : Equiv.Perm (Fin 7)) (S : D35Point) :
    (d35PermOfFin7 g S).1 = S.1.map g.toEmbedding := rfl

private lemma d35PermOfFin7_mul (g₁ g₂ : Equiv.Perm (Fin 7)) :
    d35PermOfFin7 (g₁ * g₂) = d35PermOfFin7 g₁ * d35PermOfFin7 g₂ := by
  ext S x
  simp only [Equiv.Perm.mul_apply, d35PermOfFin7_val, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨g₂ y, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩

private lemma d35PermOfFin7_pow (g : Equiv.Perm (Fin 7)) (n : ℕ) :
    d35PermOfFin7 (g ^ n) = d35PermOfFin7 g ^ n := by
  induction n with
  | zero =>
    ext S x
    simp [d35PermOfFin7_val]
    rfl
  | succ n ih => rw [pow_succ, pow_succ, d35PermOfFin7_mul, ih]

private lemma d35PermOfFin7_ne_one {g : Equiv.Perm (Fin 7)} (hg : g ≠ 1) :
    d35PermOfFin7 g ≠ 1 := by
  intro h1
  apply hg
  refine Equiv.ext fun x ↦ ?_
  by_contra hgx
  have hne : g x ≠ x := by simpa using hgx
  have hcard : 2 ≤ #((Finset.univ : Finset (Fin 7)) \ {x, g x}) := by
    have hsub : {x, g x} ⊆ (Finset.univ : Finset (Fin 7)) := Finset.subset_univ _
    have hcs := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 7)) {x, g x}
    rw [Finset.inter_eq_right.mpr hsub, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hne.symm] at hcs
    omega
  obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hcard
  have hxP : x ∉ P := fun hx ↦ (Finset.mem_sdiff.mp (hPsub hx)).2 (Finset.mem_insert_self _ _)
  have hgxP : g x ∉ P := fun h ↦
    (Finset.mem_sdiff.mp (hPsub h)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let S : D35Point := ⟨insert x P, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
    by rw [Finset.card_insert_of_notMem hxP, hPcard]⟩⟩
  have hfix : (d35PermOfFin7 g S).1 = S.1 := congrArg Subtype.val (Equiv.Perm.ext_iff.mp h1 S)
  have hmem : g x ∈ (d35PermOfFin7 g S).1 := by
    rw [d35PermOfFin7_val, Finset.mem_map]
    exact ⟨x, Finset.mem_insert_self _ _, rfl⟩
  rw [hfix] at hmem
  rcases Finset.mem_insert.mp hmem with h | h
  · exact hne h
  · exact hgxP h

private lemma d35Block_map_permOfFin7 (g : Equiv.Perm (Fin 7)) (S : D35Point) :
    (d35Block S).map (d35PermOfFin7 g).toEmbedding = d35Block (d35PermOfFin7 g S) := by
  ext T
  simp only [Finset.mem_map_equiv, mem_d35Block_iff, d35PermOfFin7_val]
  have hinter : (((d35PermOfFin7 g).symm T).1 ∩ S.1).map g.toEmbedding =
      T.1 ∩ S.1.map g.toEmbedding := by
    change (T.1.map g⁻¹.toEmbedding ∩ S.1).map g.toEmbedding = T.1 ∩ S.1.map g.toEmbedding
    ext x
    simp only [Finset.mem_map, Finset.mem_inter, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨w, ⟨⟨z, hz, hw⟩, hyS⟩, rfl⟩
      have hgz : g w = z := by simpa [Equiv.Perm.inv_def] using congrArg g hw.symm
      exact ⟨hgz ▸ hz, ⟨w, hyS, rfl⟩⟩
    · rintro ⟨hxT, ⟨w, hyS, rfl⟩⟩
      exact ⟨w, ⟨⟨g w, hxT, by simp [Equiv.Perm.inv_def]⟩, hyS⟩, rfl⟩
  have hcard : #(((d35PermOfFin7 g).symm T).1 ∩ S.1) = #(T.1 ∩ S.1.map g.toEmbedding) := by
    rw [← Finset.card_map g.toEmbedding, hinter]
  rw [hcard]

private lemma d35Blocks_invariant_permOfFin7 (g : Equiv.Perm (Fin 7)) :
    ∀ β ∈ d35Blocks, β.map (d35PermOfFin7 g).toEmbedding ∈ d35Blocks := by
  intro β hβ
  rcases Finset.mem_image.mp hβ with ⟨S, -, rfl⟩
  rw [d35Block_map_permOfFin7]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

private def combineFin7Perm (U : Finset (Fin 7))
    (h₁ : Equiv.Perm {x : Fin 7 // x ∈ U}) (h₂ : Equiv.Perm {x : Fin 7 // x ∉ U}) :
    Equiv.Perm (Fin 7) where
  toFun x := if hx : x ∈ U then (h₁ ⟨x, hx⟩).1 else (h₂ ⟨x, hx⟩).1
  invFun x := if hx : x ∈ U then (h₁⁻¹ ⟨x, hx⟩).1 else (h₂⁻¹ ⟨x, hx⟩).1
  left_inv x := by
    dsimp only
    split_ifs with hx hmem hmem
    · exact congrArg Subtype.val (h₁.symm_apply_apply ⟨x, hx⟩)
    · exact absurd (h₁ ⟨x, hx⟩).2 hmem
    · exact absurd hmem (h₂ ⟨x, hx⟩).2
    · exact congrArg Subtype.val (h₂.symm_apply_apply ⟨x, hx⟩)
  right_inv x := by
    dsimp only
    split_ifs with hx hmem hmem
    · exact congrArg Subtype.val (h₁.apply_symm_apply ⟨x, hx⟩)
    · exact absurd (h₁⁻¹ ⟨x, hx⟩).2 hmem
    · exact absurd hmem (h₂⁻¹ ⟨x, hx⟩).2
    · exact congrArg Subtype.val (h₂.apply_symm_apply ⟨x, hx⟩)

private lemma card_subtype_eq_of_subset {α : Type*} (p : α → Prop) [DecidablePred p]
    {s : Finset α} (hs : ∀ x ∈ s, p x) : #(s.subtype p) = #s :=
  Finset.card_bij (fun x _ ↦ x.1) (fun _ hx ↦ (Finset.mem_subtype.mp hx))
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, hs x hx⟩, Finset.mem_subtype.mpr hx, rfl⟩)

private lemma exists_permOfFin7_pair_eq {S₁ S₂ T₁ T₂ : D35Point}
    (hinter : #(S₁.1 ∩ S₂.1) = #(T₁.1 ∩ T₂.1)) :
    ∃ g : Equiv.Perm (Fin 7), d35PermOfFin7 g S₁ = T₁ ∧ d35PermOfFin7 g S₂ = T₂ := by
  have hS₁ : #S₁.1 = 3 := (Finset.mem_powersetCard.mp S₁.2).2
  have hT₁ : #T₁.1 = 3 := (Finset.mem_powersetCard.mp T₁.2).2
  have hS₂ : #S₂.1 = 3 := (Finset.mem_powersetCard.mp S₂.2).2
  have hT₂ : #T₂.1 = 3 := (Finset.mem_powersetCard.mp T₂.2).2
  obtain ⟨g₁, hg₁⟩ := Finset.exists_perm_image_smul_eq (hS₁.trans hT₁.symm)
  have hg₁_map : S₁.1.map g₁.toEmbedding = T₁.1 := by simpa [Finset.map_eq_image] using hg₁
  let S₂' : D35Point := d35PermOfFin7 g₁ S₂
  have hinter' : #(T₁.1 ∩ S₂'.1) = #(T₁.1 ∩ T₂.1) := by
    have hmap : (S₁.1 ∩ S₂.1).map g₁.toEmbedding = T₁.1 ∩ S₂'.1 := by
      ext x
      simp only [Finset.mem_map, Finset.mem_inter, Equiv.toEmbedding_apply, S₂', d35PermOfFin7_val]
      constructor
      · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
        exact ⟨hg₁_map ▸ Finset.mem_map_of_mem _ hy1, ⟨y, hy2, rfl⟩⟩
      · rintro ⟨hx1, ⟨y₂, hy₂, h2⟩⟩
        have hx1' : x ∈ S₁.1.map g₁.toEmbedding := hg₁_map ▸ hx1
        obtain ⟨y₁, hy₁, h1⟩ := Finset.mem_map.mp hx1'
        have hy : y₁ = y₂ := g₁.injective (h1.trans h2.symm)
        subst hy
        exact ⟨y₁, ⟨hy₁, hy₂⟩, h1⟩
    rw [← hinter, ← hmap, Finset.card_map]
  let A : Finset {x : Fin 7 // x ∈ T₁.1} := (T₁.1 ∩ S₂'.1).subtype (· ∈ T₁.1)
  let B : Finset {x : Fin 7 // x ∈ T₁.1} := (T₁.1 ∩ T₂.1).subtype (· ∈ T₁.1)
  have hAcard : #A = #(T₁.1 ∩ S₂'.1) :=
    card_subtype_eq_of_subset _ (fun _ hx ↦ (Finset.mem_inter.mp hx).1)
  have hBcard : #B = #(T₁.1 ∩ T₂.1) :=
    card_subtype_eq_of_subset _ (fun _ hx ↦ (Finset.mem_inter.mp hx).1)
  obtain ⟨h₁, hh₁⟩ := Finset.exists_perm_image_smul_eq (hAcard.trans (hinter'.trans hBcard.symm))
  let C : Finset {x : Fin 7 // x ∉ T₁.1} := (S₂'.1 \ T₁.1).subtype (· ∉ T₁.1)
  let D : Finset {x : Fin 7 // x ∉ T₁.1} := (T₂.1 \ T₁.1).subtype (· ∉ T₁.1)
  have hCcard : #C = #(S₂'.1 \ T₁.1) :=
    card_subtype_eq_of_subset _ (fun _ hx ↦ (Finset.mem_sdiff.mp hx).2)
  have hDcard : #D = #(T₂.1 \ T₁.1) :=
    card_subtype_eq_of_subset _ (fun _ hx ↦ (Finset.mem_sdiff.mp hx).2)
  have hdiff_card : #(S₂'.1 \ T₁.1) = #(T₂.1 \ T₁.1) := by
    have h1 := Finset.card_sdiff_add_card_inter S₂'.1 T₁.1
    have h2 := Finset.card_sdiff_add_card_inter T₂.1 T₁.1
    have hS₂' : #S₂'.1 = 3 := (Finset.mem_powersetCard.mp S₂'.2).2
    rw [Finset.inter_comm] at h1 h2
    omega
  obtain ⟨h₂, hh₂⟩ := Finset.exists_perm_image_smul_eq (hCcard.trans (hdiff_card.trans hDcard.symm))
  let h : Equiv.Perm (Fin 7) := combineFin7Perm T₁.1 h₁ h₂
  refine ⟨h * g₁, Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [d35PermOfFin7_mul, Equiv.Perm.mul_apply, d35PermOfFin7_val,
      show (d35PermOfFin7 g₁ S₁).1 = T₁.1 from hg₁_map]
    ext x
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, h, combineFin7Perm]
    constructor
    · rintro ⟨y, hy, rfl⟩; simp [hy]
    · intro hx
      refine ⟨(h₁⁻¹ ⟨x, hx⟩).1, (h₁⁻¹ ⟨x, hx⟩).2, ?_⟩
      simp
  · rw [d35PermOfFin7_mul, Equiv.Perm.mul_apply, d35PermOfFin7_val]
    change S₂'.1.map h.toEmbedding = T₂.1
    ext x
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    by_cases hx : x ∈ T₁.1
    · have hxB : (⟨x, hx⟩ : {y : Fin 7 // y ∈ T₁.1}) ∈ B ↔ x ∈ T₂.1 := by simp [B, hx]
      rw [← hxB, ← hh₁, Finset.mem_image]
      constructor
      · rintro ⟨y, hy, hyx⟩
        by_cases hyU : y ∈ T₁.1
        · refine ⟨⟨y, hyU⟩, ?_, Subtype.ext ?_⟩
          · simp [A, hyU, hy]
          · simpa [h, combineFin7Perm, hyU] using hyx
        · exfalso
          have hmem : h y ∉ T₁.1 := by
            change (if hy' : y ∈ T₁.1 then (h₁ ⟨y, hy'⟩).1 else (h₂ ⟨y, hy'⟩).1) ∉ T₁.1
            split_ifs
            exact (h₂ ⟨y, hyU⟩).2
          exact hmem (hyx ▸ hx)
      · rintro ⟨⟨y, hyU⟩, hyA, hyx⟩
        have hyS : y ∈ S₂'.1 := (Finset.mem_inter.mp (by simpa [A] using hyA)).2
        refine ⟨y, hyS, ?_⟩
        simpa [h, combineFin7Perm, hyU] using congrArg Subtype.val hyx
    · have hxD : (⟨x, hx⟩ : {y : Fin 7 // y ∉ T₁.1}) ∈ D ↔ x ∈ T₂.1 := by simp [D, hx]
      rw [← hxD, ← hh₂, Finset.mem_image]
      constructor
      · rintro ⟨y, hy, hyx⟩
        by_cases hyU : y ∈ T₁.1
        · exfalso
          have hmem : h y ∈ T₁.1 := by
            change (if hy' : y ∈ T₁.1 then (h₁ ⟨y, hy'⟩).1 else (h₂ ⟨y, hy'⟩).1) ∈ T₁.1
            split_ifs
            exact (h₁ ⟨y, hyU⟩).2
          exact hx (hyx ▸ hmem)
        · refine ⟨⟨y, hyU⟩, ?_, Subtype.ext ?_⟩
          · simp [C, hyU, hy]
          · simpa [h, combineFin7Perm, hyU] using hyx
      · rintro ⟨⟨y, hyU⟩, hyC, hyx⟩
        have hyS : y ∈ S₂'.1 := (Finset.mem_sdiff.mp (by simpa [C] using hyC)).1
        refine ⟨y, hyS, ?_⟩
        simpa [h, combineFin7Perm, hyU] using congrArg Subtype.val hyx

private def d35Pt (a b c : Fin 7) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : D35Point :=
  ⟨{a, b, c}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]⟩⟩

private def d35Base0 : D35Point := d35Pt 0 1 2 (by decide) (by decide) (by decide)
private def d35Base1 : D35Point := d35Pt 3 4 5 (by decide) (by decide) (by decide)
private def d35Base2 : D35Point := d35Pt 0 3 4 (by decide) (by decide) (by decide)
private def d35Base3 : D35Point := d35Pt 0 1 3 (by decide) (by decide) (by decide)

private lemma card_d35Block_base0 : #(d35Block d35Base0) = 17 := by decide
private lemma card_inter_d35Block_base0_base1 : #(d35Block d35Base0 ∩ d35Block d35Base1) = 8 := by
  decide
private lemma card_inter_d35Block_base0_base2 : #(d35Block d35Base0 ∩ d35Block d35Base2) = 8 := by
  decide
private lemma card_inter_d35Block_base0_base3 : #(d35Block d35Base0 ∩ d35Block d35Base3) = 8 := by
  decide

private lemma card_d35Block_eq (S : D35Point) : #(d35Block S) = 17 := by
  obtain ⟨g, _, rfl⟩ := exists_permOfFin7_pair_eq (S₁ := d35Base0) (S₂ := d35Base0)
    (T₁ := S) (T₂ := S) (by
      rw [Finset.inter_self, Finset.inter_self,
        (Finset.mem_powersetCard.mp d35Base0.2).2, (Finset.mem_powersetCard.mp S.2).2])
  rw [← d35Block_map_permOfFin7, Finset.card_map, card_d35Block_base0]

private lemma card_inter_d35Block_eq {S₁ S₂ : D35Point} (hne : S₁ ≠ S₂) :
    #(d35Block S₁ ∩ d35Block S₂) = 8 := by
  have hinter_lt : #(S₁.1 ∩ S₂.1) < 3 := by
    have hle : #(S₁.1 ∩ S₂.1) ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (Finset.mem_powersetCard.mp S₁.2).2.le
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hcardS₁ : #S₁.1 = 3 := (Finset.mem_powersetCard.mp S₁.2).2
      have hcardS₂ : #S₂.1 = 3 := (Finset.mem_powersetCard.mp S₂.2).2
      have hinter_eq : S₁.1 ∩ S₂.1 = S₁.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [heq, hcardS₁])
      have hsub : S₁.1 ⊆ S₂.1 := hinter_eq ▸ Finset.inter_subset_right
      exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [hcardS₁, hcardS₂])))
  have hcases : #(S₁.1 ∩ S₂.1) = 0 ∨ #(S₁.1 ∩ S₂.1) = 1 ∨ #(S₁.1 ∩ S₂.1) = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · obtain ⟨g, rfl, rfl⟩ := exists_permOfFin7_pair_eq (S₁ := d35Base0) (S₂ := d35Base1)
      (T₁ := S₁) (T₂ := S₂) (by simpa [d35Base0, d35Base1, d35Pt] using h0.symm)
    rw [← d35Block_map_permOfFin7, ← d35Block_map_permOfFin7,
      ← Finset.map_inter, Finset.card_map, card_inter_d35Block_base0_base1]
  · obtain ⟨g, rfl, rfl⟩ := exists_permOfFin7_pair_eq (S₁ := d35Base0) (S₂ := d35Base2)
      (T₁ := S₁) (T₂ := S₂) (by simpa [d35Base0, d35Base2, d35Pt] using h1.symm)
    rw [← d35Block_map_permOfFin7, ← d35Block_map_permOfFin7,
      ← Finset.map_inter, Finset.card_map, card_inter_d35Block_base0_base2]
  · obtain ⟨g, rfl, rfl⟩ := exists_permOfFin7_pair_eq (S₁ := d35Base0) (S₂ := d35Base3)
      (T₁ := S₁) (T₂ := S₂) (by simpa [d35Base0, d35Base3, d35Pt] using h2.symm)
    rw [← d35Block_map_permOfFin7, ← d35Block_map_permOfFin7,
      ← Finset.map_inter, Finset.card_map, card_inter_d35Block_base0_base3]

private lemma injective_d35Block : Function.Injective d35Block := by
  intro S₁ S₂ heq
  by_contra hne
  have hinter := card_inter_d35Block_eq hne
  rw [heq, Finset.inter_self, card_d35Block_eq] at hinter
  omega

/-- `d35Blocks` is a symmetric `(35, 17, 8)`-BIBD on `D35Point`. -/
theorem isSymmetricBIBD_d35Blocks : d35Blocks.IsSymmetricBIBD 35 17 8 := by
  rw [Finset.isSymmetricBIBD_iff, Finset.isBIBD_iff]
  refine ⟨⟨card_d35Point, by decide, fun β hβ ↦ ?_, fun T hT ↦ ?_⟩, ?_⟩
  · rcases Finset.mem_image.mp hβ with ⟨S, -, rfl⟩
    exact card_d35Block_eq S
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT
    have hbij : d35Blocks.filter ({x, y} ⊆ ·) =
        (d35Block x ∩ d35Block y).image d35Block := by
      ext β
      simp only [d35Blocks_def, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_inter, Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_d35Block_iff]
      constructor
      · rintro ⟨⟨S, rfl⟩, hxS, hyS⟩
        refine ⟨S, ⟨?_, ?_⟩, rfl⟩
        · simpa [Finset.inter_comm] using hxS
        · simpa [Finset.inter_comm] using hyS
      · rintro ⟨S, ⟨hxS, hyS⟩, rfl⟩
        refine ⟨⟨S, rfl⟩, ?_, ?_⟩
        · simpa [Finset.inter_comm] using hxS
        · simpa [Finset.inter_comm] using hyS
    rw [hbij, Finset.card_image_of_injective _ injective_d35Block]
    exact card_inter_d35Block_eq hxy
  · rw [d35Blocks_def, Finset.card_image_of_injective _ injective_d35Block, Finset.card_univ,
      card_d35Point]

/-- Order-2 automorphism `(0 1)` of `D₃₅` fixing `15` points. -/
def d35Perm15 : Equiv.Perm D35Point := d35PermOfFin7 (Equiv.swap 0 1)

/-- Order-2 automorphism `(0 1)(2 3)` of `D₃₅` fixing `7` points. -/
def d35Perm7 : Equiv.Perm D35Point := d35PermOfFin7 (Equiv.swap 0 1 * Equiv.swap 2 3)

/-- Order-2 automorphism `(0 1)(2 3)(4 5)` of `D₃₅` fixing `3` points. -/
def d35Perm3 : Equiv.Perm D35Point :=
  d35PermOfFin7 (Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5)

private lemma d35PermOfFin7_props (g : Equiv.Perm (Fin 7)) {f : ℕ}
    (hsq : g ^ 2 = 1) (hne : g ≠ 1)
    (hfix : Fintype.card {p : D35Point // d35PermOfFin7 g p = p} = f) :
    (∀ β ∈ d35Blocks, β.map (d35PermOfFin7 g).toEmbedding ∈ d35Blocks) ∧
      d35PermOfFin7 g ^ 2 = 1 ∧ d35PermOfFin7 g ≠ 1 ∧
      Fintype.card {p : D35Point // d35PermOfFin7 g p = p} = f :=
  ⟨d35Blocks_invariant_permOfFin7 g, by
    rw [← d35PermOfFin7_pow, hsq]; ext S x; simp [d35PermOfFin7_val]; rfl,
    d35PermOfFin7_ne_one hne, hfix⟩

/-- `d35Perm15` is an order-2 automorphism of `d35Blocks` fixing `15` points. -/
theorem d35Perm15_props :
    (∀ β ∈ d35Blocks, β.map d35Perm15.toEmbedding ∈ d35Blocks) ∧
      d35Perm15 ^ 2 = 1 ∧ d35Perm15 ≠ 1 ∧
      Fintype.card {p : D35Point // d35Perm15 p = p} = 15 :=
  d35PermOfFin7_props _ (by ext x; fin_cases x <;> decide)
    (fun h ↦ by have h0 := Equiv.Perm.ext_iff.mp h 0; revert h0; decide)
    (by rw [Fintype.card_subtype]; decide)

/-- `d35Perm7` is an order-2 automorphism of `d35Blocks` fixing `7` points. -/
theorem d35Perm7_props :
    (∀ β ∈ d35Blocks, β.map d35Perm7.toEmbedding ∈ d35Blocks) ∧
      d35Perm7 ^ 2 = 1 ∧ d35Perm7 ≠ 1 ∧
      Fintype.card {p : D35Point // d35Perm7 p = p} = 7 :=
  d35PermOfFin7_props _ (by ext x; fin_cases x <;> decide)
    (fun h ↦ by have h0 := Equiv.Perm.ext_iff.mp h 0; revert h0; decide)
    (by rw [Fintype.card_subtype]; decide)

/-- `d35Perm3` is an order-2 automorphism of `d35Blocks` fixing `3` points. -/
theorem d35Perm3_props :
    (∀ β ∈ d35Blocks, β.map d35Perm3.toEmbedding ∈ d35Blocks) ∧
      d35Perm3 ^ 2 = 1 ∧ d35Perm3 ≠ 1 ∧
      Fintype.card {p : D35Point // d35Perm3 p = p} = 3 :=
  d35PermOfFin7_props _ (by ext x; fin_cases x <;> decide)
    (fun h ↦ by have h0 := Equiv.Perm.ext_iff.mp h 0; revert h0; decide)
    (by rw [Fintype.card_subtype]; decide)

private def fin8SwapAll : Equiv.Perm (Fin 8) where
  toFun i := ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1,
    by have hi := i.isLt; split_ifs <;> omega⟩
  invFun i := ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1,
    by have hi := i.isLt; split_ifs <;> omega⟩
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

private lemma fin8SwapAll_sq : fin8SwapAll ^ 2 = 1 := by
  ext i; fin_cases i <;> decide

private lemma fin8SwapAll_zero : fin8SwapAll 0 = 1 := by decide
private lemma fin8SwapAll_one : fin8SwapAll 1 = 0 := by decide

private def lift0 (T : Finset (Fin 7)) : Finset (Fin 8) :=
  insert 0 (T.map (Fin.succEmb 7))

private def unlift0 (A : Finset (Fin 8)) : Finset (Fin 7) :=
  Finset.univ.filter fun x ↦ x.succ ∈ A

private lemma zero_mem_lift0 (T : Finset (Fin 7)) : (0 : Fin 8) ∈ lift0 T :=
  Finset.mem_insert_self _ _

private lemma mem_lift0_succ {T : Finset (Fin 7)} {x : Fin 7} :
    x.succ ∈ lift0 T ↔ x ∈ T := by
  simp [lift0]

private lemma card_lift0 (T : Finset (Fin 7)) : #(lift0 T) = #T + 1 := by
  have hnot : (0 : Fin 8) ∉ T.map (Fin.succEmb 7) := by simp
  rw [lift0, Finset.card_insert_of_notMem hnot, Finset.card_map]

private lemma card_inter_lift0 (T S : Finset (Fin 7)) :
    #(lift0 T ∩ lift0 S) = #(T ∩ S) + 1 := by
  have heq : lift0 T ∩ lift0 S = lift0 (T ∩ S) := by
    ext y
    rcases y with ⟨_ | k, hk⟩
    · have hy0 : (⟨0, hk⟩ : Fin 8) = 0 := rfl
      simp [hy0, zero_mem_lift0]
    · let x : Fin 7 := ⟨k, by omega⟩
      have hyx : (⟨k + 1, hk⟩ : Fin 8) = x.succ := rfl
      simp [hyx, mem_lift0_succ]
  rw [heq, card_lift0]

private lemma lift0_unlift0 {A : Finset (Fin 8)} (h0 : (0 : Fin 8) ∈ A) :
    lift0 (unlift0 A) = A := by
  ext y
  rcases y with ⟨_ | k, hk⟩
  · have hy0 : (⟨0, hk⟩ : Fin 8) = 0 := rfl
    simp [hy0, h0, zero_mem_lift0]
  · let x : Fin 7 := ⟨k, by omega⟩
    have hyx : (⟨k + 1, hk⟩ : Fin 8) = x.succ := rfl
    simp [hyx, mem_lift0_succ, unlift0]

private lemma unlift0_lift0 (T : Finset (Fin 7)) : unlift0 (lift0 T) = T := by
  ext x
  simp [unlift0, mem_lift0_succ]

private lemma card_unlift0 {A : Finset (Fin 8)} (h0 : (0 : Fin 8) ∈ A) :
    #(unlift0 A) = #A - 1 := by
  have hbij : #(unlift0 A) = #(A.erase 0) :=
    Finset.card_bij (fun x _ ↦ x.succ)
      (fun x hx ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero x, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
      (fun y hy ↦ by
        rcases Finset.mem_erase.mp hy with ⟨hy0, hyA⟩
        rcases y with ⟨_ | k, hk⟩
        · exact absurd rfl hy0
        · exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyA⟩, rfl⟩)
  rw [hbij, Finset.card_erase_of_mem h0]

private def act8 (T : Finset (Fin 7)) : Finset (Fin 7) :=
  let A := (lift0 T).map fin8SwapAll.toEmbedding
  unlift0 (if 0 ∈ A then A else Finset.univ \ A)

private lemma lift0_act8 (T : Finset (Fin 7)) :
    lift0 (act8 T) =
      if 0 ∈ (lift0 T).map fin8SwapAll.toEmbedding then
        (lift0 T).map fin8SwapAll.toEmbedding
      else Finset.univ \ (lift0 T).map fin8SwapAll.toEmbedding := by
  dsimp [act8]
  apply lift0_unlift0
  split_ifs with h0
  · exact h0
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0⟩

private lemma card_act8 {T : Finset (Fin 7)} (hT : #T = 3) : #(act8 T) = 3 := by
  dsimp [act8]
  have hA4 : #((lift0 T).map fin8SwapAll.toEmbedding) = 4 := by
    rw [Finset.card_map, card_lift0, hT]
  split_ifs with h0
  · rw [card_unlift0 h0, hA4]
  · have hmem : (0 : Fin 8) ∈ Finset.univ \ (lift0 T).map fin8SwapAll.toEmbedding :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0⟩
    rw [card_unlift0 hmem, Finset.card_sdiff]
    have hsub : (lift0 T).map fin8SwapAll.toEmbedding ⊆ (Finset.univ : Finset (Fin 8)) :=
      Finset.subset_univ _
    rw [Finset.inter_eq_left.mpr hsub, Finset.card_univ, Fintype.card_fin, hA4]

private lemma map_fin8SwapAll_sdiff_univ (A : Finset (Fin 8)) :
    (Finset.univ \ A).map fin8SwapAll.toEmbedding =
      Finset.univ \ A.map fin8SwapAll.toEmbedding := by
  ext y
  simp only [Finset.mem_map_equiv, Finset.mem_sdiff, Finset.mem_univ, true_and]

private lemma map_fin8SwapAll_involutive (A : Finset (Fin 8)) :
    (A.map fin8SwapAll.toEmbedding).map fin8SwapAll.toEmbedding = A := by
  ext y
  simp only [Finset.mem_map_equiv]
  have hsymm : fin8SwapAll.symm = fin8SwapAll := rfl
  have hinv : fin8SwapAll (fin8SwapAll y) = y := fin8SwapAll.left_inv y
  rw [hsymm, hinv]

private lemma act8_involutive (T : Finset (Fin 7)) : act8 (act8 T) = T := by
  let A := (lift0 T).map fin8SwapAll.toEmbedding
  have h1A : (1 : Fin 8) ∈ A := by
    rw [Finset.mem_map]
    exact ⟨0, zero_mem_lift0 T, fin8SwapAll_zero⟩
  have h0_iff : ∀ B : Finset (Fin 8),
      (0 : Fin 8) ∈ B.map fin8SwapAll.toEmbedding ↔ (1 : Fin 8) ∈ B := fun B ↦ by
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x, hx, hfx⟩
      have heq : x = 1 := fin8SwapAll.injective (hfx.trans fin8SwapAll_one.symm)
      exact heq ▸ hx
    · intro h1
      exact ⟨1, h1, fin8SwapAll_one⟩
  have hleft : act8 (act8 T) =
      unlift0 (if 0 ∈ (lift0 (act8 T)).map fin8SwapAll.toEmbedding then
        (lift0 (act8 T)).map fin8SwapAll.toEmbedding
      else Finset.univ \ (lift0 (act8 T)).map fin8SwapAll.toEmbedding) := rfl
  rw [hleft, lift0_act8 T]
  change unlift0 (if 0 ∈ (if 0 ∈ A then A else Finset.univ \ A).map fin8SwapAll.toEmbedding then
    (if 0 ∈ A then A else Finset.univ \ A).map fin8SwapAll.toEmbedding
    else Finset.univ \ (if 0 ∈ A then A else Finset.univ \ A).map fin8SwapAll.toEmbedding) = T
  by_cases h0 : 0 ∈ A
  · have h0' : (0 : Fin 8) ∈ A.map fin8SwapAll.toEmbedding := (h0_iff A).mpr h1A
    split_ifs
    · rw [map_fin8SwapAll_involutive, unlift0_lift0]
  · have h1not : (1 : Fin 8) ∉ Finset.univ \ A := by simp [h1A]
    have h0' : (0 : Fin 8) ∉ (Finset.univ \ A).map fin8SwapAll.toEmbedding := by
      rwa [h0_iff]
    split_ifs
    · rw [map_fin8SwapAll_sdiff_univ, map_fin8SwapAll_involutive,
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ _), unlift0_lift0]

/-- Order-2 automorphism of `D₃₅` induced by `(0 1)(2 3)(4 5)(6 7)` on `Fin 8` modulo
complementation, fixing `11` points. -/
def d35Perm11 : Equiv.Perm D35Point where
  toFun S := ⟨act8 S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
    card_act8 (Finset.mem_powersetCard.mp S.2).2⟩⟩
  invFun S := ⟨act8 S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
    card_act8 (Finset.mem_powersetCard.mp S.2).2⟩⟩
  left_inv S := Subtype.ext (act8_involutive S.1)
  right_inv S := Subtype.ext (act8_involutive S.1)

private lemma d35Perm11_val (S : D35Point) : (d35Perm11 S).1 = act8 S.1 := rfl

private lemma card_inter_sdiff_univ_left {A B : Finset (Fin 8)} (hB : #B = 4) :
    #((Finset.univ \ A) ∩ B) = 4 - #(A ∩ B) := by
  have heq : (Finset.univ \ A) ∩ B = B \ (A ∩ B) := by
    ext x; simp [and_comm]
  rw [heq]
  have hcs := Finset.card_sdiff_add_card_inter B (A ∩ B)
  rw [Finset.inter_eq_right.mpr Finset.inter_subset_right, hB] at hcs
  omega

private lemma card_inter_sdiff_univ_both {A B : Finset (Fin 8)} (hA : #A = 4) (hB : #B = 4) :
    #((Finset.univ \ A) ∩ (Finset.univ \ B)) = #(A ∩ B) := by
  have heq : (Finset.univ \ A) ∩ (Finset.univ \ B) = Finset.univ \ (A ∪ B) := by
    ext x; simp [not_or]
  rw [heq]
  have hcs := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 8)) (A ∪ B)
  rw [Finset.inter_eq_right.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at hcs
  have hun := Finset.card_union_add_card_inter A B
  rw [hA, hB] at hun
  omega

private lemma d35Blocks_invariant_d35Perm11 :
    ∀ β ∈ d35Blocks, β.map d35Perm11.toEmbedding ∈ d35Blocks := by
  intro β hβ
  rcases Finset.mem_image.mp hβ with ⟨S, -, rfl⟩
  suffices h : (d35Block S).map d35Perm11.toEmbedding = d35Block (d35Perm11 S) by
    rw [h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  ext T
  simp only [Finset.mem_map_equiv, mem_d35Block_iff]
  have hsymm : d35Perm11.symm T = d35Perm11 T := rfl
  rw [hsymm]
  have h_act_pair : ∀ (X Y : D35Point),
      #(lift0 (d35Perm11 X).1 ∩ lift0 (d35Perm11 Y).1) ≠ 2 ↔ #(lift0 X.1 ∩ lift0 Y.1) ≠ 2 := by
    intro X Y
    let UX := (lift0 X.1).map fin8SwapAll.toEmbedding
    let VY := (lift0 Y.1).map fin8SwapAll.toEmbedding
    have hUX : #UX = 4 := by rw [Finset.card_map, card_lift0, (Finset.mem_powersetCard.mp X.2).2]
    have hVY : #VY = 4 := by rw [Finset.card_map, card_lift0, (Finset.mem_powersetCard.mp Y.2).2]
    have hUXVY : #(UX ∩ VY) = #(lift0 X.1 ∩ lift0 Y.1) := by
      have hm : (lift0 X.1 ∩ lift0 Y.1).map fin8SwapAll.toEmbedding = UX ∩ VY := by
        ext x; simp [UX, VY, Finset.mem_map_equiv]
      rw [← hm, Finset.card_map]
    rw [d35Perm11_val, d35Perm11_val, lift0_act8 X.1, lift0_act8 Y.1, ← hUXVY]
    have hle : #(UX ∩ VY) ≤ 4 := (Finset.card_le_card Finset.inter_subset_left).trans hUX.le
    change #((if 0 ∈ UX then UX else Finset.univ \ UX) ∩
        (if 0 ∈ VY then VY else Finset.univ \ VY)) ≠ 2 ↔ #(UX ∩ VY) ≠ 2
    split_ifs with h1 h2
    · rfl
    · rw [Finset.inter_comm, card_inter_sdiff_univ_left hUX, Finset.inter_comm]; omega
    · rw [card_inter_sdiff_univ_left hVY]; omega
    · rw [card_inter_sdiff_univ_both hUX hVY]
  have hs : d35Perm11 (d35Perm11 S) = S := d35Perm11.apply_symm_apply S
  have hfin := h_act_pair T (d35Perm11 S)
  rw [hs] at hfin
  have h1 : #((d35Perm11 T).1 ∩ S.1) ≠ 1 ↔ #(lift0 (d35Perm11 T).1 ∩ lift0 S.1) ≠ 2 := by
    rw [card_inter_lift0]; omega
  have h2 : #(T.1 ∩ (d35Perm11 S).1) ≠ 1 ↔ #(lift0 T.1 ∩ lift0 (d35Perm11 S).1) ≠ 2 := by
    rw [card_inter_lift0]; omega
  exact h1.trans (hfin.trans h2.symm)

/-- `d35Perm11` is an order-2 automorphism of `d35Blocks` fixing `11` points. -/
theorem d35Perm11_props :
    (∀ β ∈ d35Blocks, β.map d35Perm11.toEmbedding ∈ d35Blocks) ∧
      d35Perm11 ^ 2 = 1 ∧ d35Perm11 ≠ 1 ∧
      Fintype.card {p : D35Point // d35Perm11 p = p} = 11 := by
  refine ⟨d35Blocks_invariant_d35Perm11, ?_, ?_, ?_⟩
  · refine Equiv.ext fun S ↦ ?_
    rw [sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    exact Subtype.ext (act8_involutive S.1)
  · intro h1
    have h0 := congrArg Subtype.val (Equiv.Perm.ext_iff.mp h1 d35Base3)
    revert h0; decide
  · rw [Fintype.card_subtype]; decide

end D35Construction

/-! ### 2. The Latin-6 Hadamard Design (`f = 5`) -/

section Latin6Construction

/-- The `(36, 15, 6)`-difference set in `ZMod 6 × ZMod 6` formed by the three coordinate/diagonal
lines minus `(0, 0)`. -/
@[expose] def latin6DiffSet : Finset (ZMod 6 × ZMod 6) :=
  Finset.univ.filter fun d ↦ d ≠ 0 ∧ (d.1 = 0 ∨ d.2 = 0 ∨ d.1 + d.2 = 0)

/-- Definitional unfolding of `latin6DiffSet`. -/
lemma latin6DiffSet_def :
    latin6DiffSet =
      Finset.univ.filter fun d : ZMod 6 × ZMod 6 ↦ d ≠ 0 ∧ (d.1 = 0 ∨ d.2 = 0 ∨ d.1 + d.2 = 0) :=
  rfl

/-- Membership characterization for `latin6DiffSet`. -/
@[simp, grind =]
lemma mem_latin6DiffSet {d : ZMod 6 × ZMod 6} :
    d ∈ latin6DiffSet ↔ d ≠ 0 ∧ (d.1 = 0 ∨ d.2 = 0 ∨ d.1 + d.2 = 0) := by
  simp [latin6DiffSet]

private lemma card_latin6DiffSet : #latin6DiffSet = 15 := by decide

private lemma card_filter_sub_latin6DiffSet (d : ZMod 6 × ZMod 6) (hd : d ≠ 0) :
    #(latin6DiffSet.filter fun x ↦ x - d ∈ latin6DiffSet) = 6 := by
  rcases d with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hd | decide

/-- `latin6DiffSet` is a `(36, 15, 6)`-difference set in `ZMod 6 × ZMod 6`. -/
theorem isDifferenceSet_latin6DiffSet : latin6DiffSet.IsDifferenceSet 36 15 6 := by
  rw [Finset.isDifferenceSet_iff]
  refine ⟨by rw [Fintype.card_prod, ZMod.card], card_latin6DiffSet, fun d hd ↦ ?_⟩
  refine Eq.trans ?_ (card_filter_sub_latin6DiffSet d hd)
  refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact Finset.mem_filter.mpr ⟨hp.1.1, by rw [← hp.2, sub_sub_cancel]; exact hp.1.2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_filter] at hp₁ hp₂
    have hsub1 : p₁.1 - p₁.2 = d := hp₁.2
    have hsub2 : p₁.1 - p₂.2 = d := heq ▸ hp₂.2
    exact Prod.ext heq (sub_right_inj.mp (hsub1.trans hsub2.symm))
  · intro x hx
    rw [Finset.mem_filter] at hx
    exact ⟨(x, x - d), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx.1, hx.2⟩,
      sub_sub_cancel x d⟩, rfl⟩

/-- Explicit coordinate bijection `Fin 36 ≃ ZMod 6 × ZMod 6` sending `0` to `(0, 0)`. -/
@[expose] def latin6CoordEquiv : Fin 36 ≃ ZMod 6 × ZMod 6 where
  toFun i := ((i.val / 6 : ℕ), (i.val % 6 : ℕ))
  invFun p := ⟨p.1.val * 6 + p.2.val, by have h1 := p.1.val_lt; have h2 := p.2.val_lt; omega⟩
  left_inv i := by fin_cases i <;> decide
  right_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

private lemma latin6CoordEquiv_zero : latin6CoordEquiv 0 = (0, 0) := by decide

/-- Unnormalized `36 × 36` Hadamard matrix derived from `latin6DiffSet`. -/
@[expose] def latin6RawHadamard : Matrix (Fin 36) (Fin 36) ℤ :=
  Matrix.of fun i j ↦ if latin6CoordEquiv j - latin6CoordEquiv i ∈ latin6DiffSet then -1 else 1

private lemma isHadamard_latin6RawHadamard : latin6RawHadamard.IsHadamard := by
  refine Matrix.IsHadamard.of_mul_conjTranspose (fun i j ↦ ?_) ?_
    (by simpa using (isRegular_iff_ne_zero.mpr (by decide : (36 : ℤ) ≠ 0)))
  · rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
    dsimp [latin6RawHadamard]
    split_ifs <;> simp
  · ext i₁ i₂
    rw [Matrix.mul_apply]
    by_cases h : i₁ = i₂
    · subst h
      have hsq : ∀ j, latin6RawHadamard i₁ j * latin6RawHadamard i₁ j = 1 := fun j ↦ by
        simp only [latin6RawHadamard, Matrix.of_apply]
        split_ifs <;> ring
      simp [hsq]
    · simp only [Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero, Matrix.conjTranspose_apply,
        star_trivial]
      let d : ZMod 6 × ZMod 6 := latin6CoordEquiv i₂ - latin6CoordEquiv i₁
      have hd : d ≠ 0 := sub_ne_zero.mpr (fun heq ↦ h (latin6CoordEquiv.injective heq.symm))
      have hbij : ∑ j : Fin 36, latin6RawHadamard i₁ j * latin6RawHadamard i₂ j =
          ∑ x : ZMod 6 × ZMod 6,
            (if x ∈ latin6DiffSet then (-1 : ℤ) else 1) *
              (if x - d ∈ latin6DiffSet then (-1 : ℤ) else 1) := by
        have hshift := (Equiv.subRight (latin6CoordEquiv i₁)).sum_comp (fun x : ZMod 6 × ZMod 6 ↦
          (if x ∈ latin6DiffSet then (-1 : ℤ) else 1) *
            (if x - d ∈ latin6DiffSet then (-1 : ℤ) else 1))
        rw [← hshift, ← latin6CoordEquiv.sum_comp]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [latin6RawHadamard, d]
        simp only [Equiv.subRight_apply]
        have hsub : latin6CoordEquiv j - latin6CoordEquiv i₁ -
            (latin6CoordEquiv i₂ - latin6CoordEquiv i₁) =
            latin6CoordEquiv j - latin6CoordEquiv i₂ := by ring
        rw [hsub]
      rw [hbij]
      simp_rw [show ∀ x : ZMod 6 × ZMod 6,
          (if x ∈ latin6DiffSet then (-1 : ℤ) else 1) *
            (if x - d ∈ latin6DiffSet then (-1 : ℤ) else 1) =
          1 - 2 * (if x ∈ latin6DiffSet then (1 : ℤ) else 0) -
            2 * (if x - d ∈ latin6DiffSet then (1 : ℤ) else 0) +
            4 * (if x ∈ latin6DiffSet ∧ x - d ∈ latin6DiffSet then (1 : ℤ) else 0) from
        fun x ↦ by by_cases h1 : x ∈ latin6DiffSet <;> by_cases h2 : x - d ∈ latin6DiffSet <;>
          simp [h1, h2]]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
        Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, mul_one]
      have h1 : (Finset.univ.filter fun x : ZMod 6 × ZMod 6 ↦ x ∈ latin6DiffSet) =
          latin6DiffSet := by ext x; simp
      have h2 : #(Finset.univ.filter fun x : ZMod 6 × ZMod 6 ↦ x - d ∈ latin6DiffSet) = 15 := by
        rw [← card_latin6DiffSet]
        exact Finset.card_bij (fun x _ ↦ x - d) (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
          (fun _ _ _ _ heq ↦ sub_left_inj.mp heq)
          (fun y hy ↦ ⟨y + d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa only [add_sub_cancel_right] using hy⟩, add_sub_cancel_right y d⟩)
      have h3 : (Finset.univ.filter fun x : ZMod 6 × ZMod 6 ↦
          x ∈ latin6DiffSet ∧ x - d ∈ latin6DiffSet) =
          latin6DiffSet.filter fun x ↦ x - d ∈ latin6DiffSet := by
        ext x; simp
      rw [h1, h2, h3, card_latin6DiffSet, card_filter_sub_latin6DiffSet d hd]
      norm_num

/-- Normalized `36 × 36` Hadamard matrix derived from `latin6DiffSet`. -/
@[expose] def latin6Hadamard : Matrix (Fin 36) (Fin 36) ℤ :=
  Matrix.normalizeHadamard (by decide : 0 < 36) latin6RawHadamard

/-- Symmetric `2-(35, 17, 8)` Latin-6 Hadamard design on `Fin 35`. -/
@[expose] def latin6Design : Finset (Finset (Fin 35)) :=
  Matrix.hadamardDesignFinset (m := 9) latin6Hadamard

/-- Definitional unfolding of `latin6Design`. -/
lemma latin6Design_def :
    latin6Design = Matrix.hadamardDesignFinset (m := 9) latin6Hadamard := rfl

/-- `latin6Design` is a symmetric `(35, 17, 8)`-BIBD on `Fin 35`. -/
theorem isSymmetricBIBD_latin6Design : latin6Design.IsSymmetricBIBD 35 17 8 :=
  (isHadamard_latin6RawHadamard.isNormalizedHadamard_normalizeHadamard
    (by decide)).isSymmetricBIBD_hadamardDesignFinset (m := 9) (by decide)

/-- Coordinate swap `(a, b) ↦ (b, a)` on `ZMod 6 × ZMod 6`. -/
@[expose] def latin6Swap (u : ZMod 6 × ZMod 6) : ZMod 6 × ZMod 6 := (u.2, u.1)

/-- Action of `latin6Swap` on nonzero coordinates `Fin 35`. -/
@[expose] def latin6Perm5Fun (i : Fin 35) : Fin 35 :=
  let j : Fin 36 := latin6CoordEquiv.symm (latin6Swap (latin6CoordEquiv ⟨i.val + 1, by omega⟩))
  ⟨j.val - 1, by
    have hj : j.val ≠ 0 := by
      intro h0
      have hj0 : j = 0 := Fin.ext h0
      have hsw : latin6Swap (latin6CoordEquiv ⟨i.val + 1, by omega⟩) = (0, 0) := by
        calc latin6Swap (latin6CoordEquiv ⟨i.val + 1, by omega⟩) =
            latin6CoordEquiv j := (latin6CoordEquiv.apply_symm_apply _).symm
          _ = latin6CoordEquiv 0 := by rw [hj0]
          _ = (0, 0) := latin6CoordEquiv_zero
      have hzero : latin6CoordEquiv ⟨i.val + 1, by omega⟩ = (0, 0) := by
        rcases hsw' : latin6CoordEquiv ⟨i.val + 1, by omega⟩ with ⟨a, b⟩
        rw [hsw'] at hsw
        simp only [latin6Swap, Prod.mk.injEq] at hsw
        simp [hsw.1, hsw.2]
      have hfin0 : (⟨i.val + 1, by omega⟩ : Fin 36) = 0 :=
        latin6CoordEquiv.injective (hzero.trans latin6CoordEquiv_zero.symm)
      exact absurd (congrArg Fin.val hfin0) (Nat.succ_ne_zero _)
    omega⟩

/-- Order-2 coordinate-swap automorphism of `latin6Design` fixing `5` points. -/
@[expose] def latin6Perm5 : Equiv.Perm (Fin 35) where
  toFun := latin6Perm5Fun
  invFun := latin6Perm5Fun
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

private lemma latin6Perm5_apply_succ (i : Fin 35) :
    (⟨(latin6Perm5 i).val + 1, by omega⟩ : Fin 36) =
      latin6CoordEquiv.symm (latin6Swap (latin6CoordEquiv ⟨i.val + 1, by omega⟩)) := by
  apply Fin.ext
  dsimp [latin6Perm5, latin6Perm5Fun]
  have hj : (latin6CoordEquiv.symm (latin6Swap (latin6CoordEquiv ⟨i.val + 1, by omega⟩))).val ≠
      0 := by
    intro h0
    have hfin : latin6CoordEquiv.symm (latin6Swap (latin6CoordEquiv ⟨i.val + 1, by omega⟩)) = 0 :=
      Fin.ext h0
    have hsw : latin6Swap (latin6CoordEquiv ⟨i.val + 1, by omega⟩) = (0, 0) := by
      calc latin6Swap (latin6CoordEquiv ⟨i.val + 1, by omega⟩) =
          latin6CoordEquiv (latin6CoordEquiv.symm
            (latin6Swap (latin6CoordEquiv ⟨i.val + 1, by omega⟩))) :=
          (latin6CoordEquiv.apply_symm_apply _).symm
        _ = (0, 0) := by rw [hfin, latin6CoordEquiv_zero]
    have heq : latin6CoordEquiv ⟨i.val + 1, by omega⟩ = (0, 0) := by
      rcases h : latin6CoordEquiv ⟨i.val + 1, by omega⟩ with ⟨a, b⟩
      rw [h] at hsw
      simp only [latin6Swap, Prod.mk.injEq] at hsw
      simp [hsw.1, hsw.2]
    exact absurd (congrArg Fin.val (latin6CoordEquiv.injective
      (heq.trans latin6CoordEquiv_zero.symm))) (Nat.succ_ne_zero _)
  omega

private lemma latin6DiffSet_swap_iff (u : ZMod 6 × ZMod 6) :
    latin6Swap u ∈ latin6DiffSet ↔ u ∈ latin6DiffSet := by
  rcases u with ⟨a, b⟩
  simp only [latin6Swap, mem_latin6DiffSet, ne_eq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
    add_comm]
  tauto

private lemma latin6RawHadamard_swap (i j : Fin 36) :
    latin6RawHadamard (latin6CoordEquiv.symm (latin6Swap (latin6CoordEquiv i)))
        (latin6CoordEquiv.symm (latin6Swap (latin6CoordEquiv j))) =
      latin6RawHadamard i j := by
  dsimp [latin6RawHadamard]
  rw [latin6CoordEquiv.apply_symm_apply, latin6CoordEquiv.apply_symm_apply]
  have hsub : latin6Swap (latin6CoordEquiv j) - latin6Swap (latin6CoordEquiv i) =
      latin6Swap (latin6CoordEquiv j - latin6CoordEquiv i) := by
    rcases latin6CoordEquiv j with ⟨a, b⟩; rcases latin6CoordEquiv i with ⟨c, d⟩; rfl
  simp only [hsub, latin6DiffSet_swap_iff]

private lemma latin6Hadamard_perm5 (i j : Fin 35) :
    latin6Hadamard ⟨(latin6Perm5 i).val + 1, by omega⟩ ⟨(latin6Perm5 j).val + 1, by omega⟩ =
      latin6Hadamard ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ := by
  rw [latin6Perm5_apply_succ, latin6Perm5_apply_succ]
  change Matrix.normalizeHadamard (by decide : 0 < 36) latin6RawHadamard _ _ =
    Matrix.normalizeHadamard (by decide : 0 < 36) latin6RawHadamard _ _
  rw [Matrix.normalizeHadamard_apply, Matrix.normalizeHadamard_apply]
  let i' : Fin 36 := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  let j' : Fin 36 := ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
  let z0 : Fin 36 := ⟨0, by decide⟩
  have h0 : z0 = latin6CoordEquiv.symm (latin6Swap (latin6CoordEquiv z0)) := by
    apply latin6CoordEquiv.injective
    rw [latin6CoordEquiv.apply_symm_apply]
    change latin6CoordEquiv 0 = latin6Swap (latin6CoordEquiv 0)
    rw [latin6CoordEquiv_zero]
    rfl
  have hcol : latin6RawHadamard
        (latin6CoordEquiv.symm (latin6Swap (latin6CoordEquiv i'))) z0 =
      latin6RawHadamard i' z0 := by
    conv_lhs => arg 2; rw [h0]
    exact latin6RawHadamard_swap i' z0
  have hrow : latin6RawHadamard z0
        (latin6CoordEquiv.symm (latin6Swap (latin6CoordEquiv j'))) =
      latin6RawHadamard z0 j' := by
    rw [show latin6RawHadamard z0
          (latin6CoordEquiv.symm (latin6Swap (latin6CoordEquiv j'))) =
        latin6RawHadamard (latin6CoordEquiv.symm (latin6Swap (latin6CoordEquiv z0)))
          (latin6CoordEquiv.symm (latin6Swap (latin6CoordEquiv j'))) by
        rw [← h0]]
    exact latin6RawHadamard_swap z0 j'
  change latin6RawHadamard z0 z0 *
      latin6RawHadamard (latin6CoordEquiv.symm (latin6Swap (latin6CoordEquiv i'))) z0 *
      latin6RawHadamard z0 (latin6CoordEquiv.symm (latin6Swap (latin6CoordEquiv j'))) *
      latin6RawHadamard (latin6CoordEquiv.symm (latin6Swap (latin6CoordEquiv i')))
        (latin6CoordEquiv.symm (latin6Swap (latin6CoordEquiv j'))) =
    latin6RawHadamard z0 z0 * latin6RawHadamard i' z0 * latin6RawHadamard z0 j' *
      latin6RawHadamard i' j'
  rw [hcol, hrow, latin6RawHadamard_swap]

/-- `latin6Perm5` is an order-2 automorphism of `latin6Design` fixing `5` points. -/
theorem latin6Perm5_props :
    (∀ β ∈ latin6Design, β.map latin6Perm5.toEmbedding ∈ latin6Design) ∧
      latin6Perm5 ^ 2 = 1 ∧ latin6Perm5 ≠ 1 ∧
      Fintype.card {p : Fin 35 // latin6Perm5 p = p} = 5 := by
  refine ⟨fun β hβ ↦ ?_, ?_, ?_, ?_⟩
  · rw [latin6Design_def, Matrix.hadamardDesignFinset_def] at hβ ⊢
    rcases Finset.mem_image.mp hβ with ⟨i, -, rfl⟩
    suffices h : (Matrix.hadamardCoreBlock (m := 9) latin6Hadamard i).map
        latin6Perm5.toEmbedding =
        Matrix.hadamardCoreBlock (m := 9) latin6Hadamard (latin6Perm5 i) by
      rw [h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    ext j
    simp only [Finset.mem_map_equiv]
    have hsymm : latin6Perm5.symm = latin6Perm5 := rfl
    rw [hsymm, Matrix.mem_hadamardCoreBlock_iff, Matrix.mem_hadamardCoreBlock_iff]
    have hsymm_eq := latin6Hadamard_perm5 i (latin6Perm5 j)
    have hjj : latin6Perm5 (latin6Perm5 j) = j := latin6Perm5.left_inv j
    simp only [hjj] at hsymm_eq
    rw [hsymm_eq]
  · refine Equiv.ext fun i ↦ ?_
    rw [sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    exact latin6Perm5.left_inv i
  · intro h1; have h0 := Equiv.Perm.ext_iff.mp h1 1; revert h0; decide
  · rw [Fintype.card_subtype]; decide

end Latin6Construction

/-! ### 3. The `ℤ₆ × ℤ₃`-Invariant Symmetric `2-(35, 17, 8)` Design (`f = 9`) -/

section DesignF9Construction

/-- Forward map of the order-`6` generator `f9Gen6` on `Fin 35`. -/
@[expose] def f9Gen6Fun (i : Fin 35) : Fin 35 :=
  ⟨if i.val < 2 then 1 - i.val
   else if i.val < 11 then 2 + ((i.val - 2) / 3) * 3 + (i.val - 2 + 1) % 3
   else if i.val < 29 then 11 + ((i.val - 11) / 6) * 6 + (i.val - 11 + 1) % 6
   else 29 + (i.val - 29 + 1) % 6, by have hi := i.isLt; split_ifs <;> omega⟩

/-- Inverse map of the order-`6` generator `f9Gen6` on `Fin 35`. -/
@[expose] def f9Gen6InvFun (i : Fin 35) : Fin 35 :=
  ⟨if i.val < 2 then 1 - i.val
   else if i.val < 11 then 2 + ((i.val - 2) / 3) * 3 + (i.val - 2 + 2) % 3
   else if i.val < 29 then 11 + ((i.val - 11) / 6) * 6 + (i.val - 11 + 5) % 6
   else 29 + (i.val - 29 + 5) % 6, by have hi := i.isLt; split_ifs <;> omega⟩

/-- Order-`6` generator of the `ℤ₆ × ℤ₃` symmetry group on `Fin 35`. -/
@[expose] def f9Gen6 : Equiv.Perm (Fin 35) where
  toFun := f9Gen6Fun
  invFun := f9Gen6InvFun
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Forward map of the order-`3` generator `f9Gen3` on `Fin 35`. -/
@[expose] def f9Gen3Fun (i : Fin 35) : Fin 35 :=
  ⟨if i.val < 2 then i.val
   else if i.val < 11 then 2 + (i.val - 2 + 3) % 9
   else if i.val < 29 then 11 + (i.val - 11 + 6) % 18
   else i.val, by have hi := i.isLt; split_ifs <;> omega⟩

/-- Inverse map of the order-`3` generator `f9Gen3` on `Fin 35`. -/
@[expose] def f9Gen3InvFun (i : Fin 35) : Fin 35 :=
  ⟨if i.val < 2 then i.val
   else if i.val < 11 then 2 + (i.val - 2 + 6) % 9
   else if i.val < 29 then 11 + (i.val - 11 + 12) % 18
   else i.val, by have hi := i.isLt; split_ifs <;> omega⟩

/-- Order-`3` generator of the `ℤ₆ × ℤ₃` symmetry group on `Fin 35`. -/
@[expose] def f9Gen3 : Equiv.Perm (Fin 35) where
  toFun := f9Gen3Fun
  invFun := f9Gen3InvFun
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Group action of `Fin 6 × Fin 3` on `Fin 35` generated by `f9Gen6` and `f9Gen3`. -/
@[expose] def f9Act (a : Fin 6) (b : Fin 3) : Equiv.Perm (Fin 35) :=
  f9Gen6 ^ a.val * f9Gen3 ^ b.val

private lemma f9Gen6_comm_f9Gen3 : f9Gen6 * f9Gen3 = f9Gen3 * f9Gen6 := by
  ext i; fin_cases i <;> decide

private lemma f9Gen6_pow_6 : f9Gen6 ^ 6 = 1 := by ext i; fin_cases i <;> decide

private lemma f9Gen3_pow_3 : f9Gen3 ^ 3 = 1 := by ext i; fin_cases i <;> decide

private lemma f9Gen6_pow_mod (n : ℕ) : f9Gen6 ^ (n % 6) = f9Gen6 ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul, f9Gen6_pow_6, one_pow, one_mul]

private lemma f9Gen3_pow_mod (n : ℕ) : f9Gen3 ^ (n % 3) = f9Gen3 ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, f9Gen3_pow_3, one_pow, one_mul]

private lemma f9Act_add (a₁ a₂ : Fin 6) (b₁ b₂ : Fin 3) :
    f9Act (a₁ + a₂) (b₁ + b₂) = f9Act a₁ b₁ * f9Act a₂ b₂ := by
  dsimp [f9Act]
  rw [Fin.val_add, Fin.val_add, f9Gen6_pow_mod, f9Gen3_pow_mod, pow_add, pow_add]
  have hc : Commute (f9Gen3 ^ b₁.val) (f9Gen6 ^ a₂.val) :=
    ((Commute.symm f9Gen6_comm_f9Gen3).pow_left _).pow_right _
  calc f9Gen6 ^ a₁.val * f9Gen6 ^ a₂.val * (f9Gen3 ^ b₁.val * f9Gen3 ^ b₂.val) =
      f9Gen6 ^ a₁.val * (f9Gen6 ^ a₂.val * f9Gen3 ^ b₁.val) * f9Gen3 ^ b₂.val := by
        simp only [mul_assoc]
    _ = f9Gen6 ^ a₁.val * (f9Gen3 ^ b₁.val * f9Gen6 ^ a₂.val) * f9Gen3 ^ b₂.val := by
        rw [hc.eq]
    _ = f9Gen6 ^ a₁.val * f9Gen3 ^ b₁.val * (f9Gen6 ^ a₂.val * f9Gen3 ^ b₂.val) := by
        simp only [mul_assoc]

private lemma f9Act_zero : f9Act 0 0 = 1 := by simp [f9Act]

private lemma f9Act_inv (a : Fin 6) (b : Fin 3) : (f9Act a b)⁻¹ = f9Act (-a) (-b) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← f9Act_add, add_neg_cancel, add_neg_cancel, f9Act_zero]

/-- Orbit-`0` base block (orbit size `2`) of `designF9`. -/
@[expose] def f9Base0 : Finset (Fin 35) :=
  {0, 1, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 30, 31, 32, 33, 34}

/-- Orbit-`1` base block (orbit size `9`) of `designF9`. -/
@[expose] def f9Base1 : Finset (Fin 35) :=
  {2, 3, 5, 7, 9, 11, 13, 14, 16, 24, 25, 27, 28, 29, 30, 32, 33}

/-- Orbit-`2` base block (orbit size `18`) of `designF9`. -/
@[expose] def f9Base2 : Finset (Fin 35) :=
  {0, 5, 6, 9, 10, 11, 13, 16, 19, 20, 21, 23, 24, 26, 28, 29, 34}

/-- Orbit-`3` base block (orbit size `6`) of `designF9`. -/
@[expose] def f9Base3 : Finset (Fin 35) :=
  {0, 1, 2, 3, 5, 6, 8, 9, 11, 12, 17, 18, 23, 24, 29, 31, 33}

/-- The `k`-th block (`0 ≤ k < 35`) of the `ℤ₆ × ℤ₃`-invariant `2-(35, 17, 8)` design. -/
@[expose] def f9BlockAt (k : Fin 35) : Finset (Fin 35) :=
  if h0 : k.val < 2 then f9Base0.map (f9Act ⟨k.val, by omega⟩ 0).toEmbedding
  else if h1 : k.val < 11 then
    let t := k.val - 2
    f9Base1.map (f9Act ⟨t % 3, by omega⟩ ⟨t / 3, by omega⟩).toEmbedding
  else if h2 : k.val < 29 then
    let t := k.val - 11
    f9Base2.map (f9Act ⟨t % 6, by omega⟩ ⟨t / 6, by omega⟩).toEmbedding
  else
    let t := k.val - 29
    f9Base3.map (f9Act ⟨t, by have hk := k.isLt; omega⟩ 0).toEmbedding

/-- The `ℤ₆ × ℤ₃`-invariant symmetric `2-(35, 17, 8)` design `designF9` on `Fin 35`. -/
@[expose] def designF9 : Finset (Finset (Fin 35)) := Finset.univ.image f9BlockAt

/-- Definitional unfolding of `designF9`. -/
lemma designF9_def : designF9 = Finset.univ.image f9BlockAt := rfl

private lemma card_f9BlockAt (k : Fin 35) : #(f9BlockAt k) = 17 := by
  dsimp [f9BlockAt]
  split_ifs <;> (rw [Finset.card_map]; decide)

private lemma card_inter_f9Base_01 (a : Fin 6) (b : Fin 3) :
    #(f9Base0 ∩ f9Base1.map (f9Act a b).toEmbedding) = 8 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma card_inter_f9Base_02 (a : Fin 6) (b : Fin 3) :
    #(f9Base0 ∩ f9Base2.map (f9Act a b).toEmbedding) = 8 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma card_inter_f9Base_03 (a : Fin 6) (b : Fin 3) :
    #(f9Base0 ∩ f9Base3.map (f9Act a b).toEmbedding) = 8 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma card_inter_f9Base_12 (a : Fin 6) (b : Fin 3) :
    #(f9Base1 ∩ f9Base2.map (f9Act a b).toEmbedding) = 8 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma card_inter_f9Base_13 (a : Fin 6) (b : Fin 3) :
    #(f9Base1 ∩ f9Base3.map (f9Act a b).toEmbedding) = 8 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma card_inter_f9Base_23 (a : Fin 6) (b : Fin 3) :
    #(f9Base2 ∩ f9Base3.map (f9Act a b).toEmbedding) = 8 := by
  fin_cases a <;> fin_cases b <;> decide
private lemma card_inter_f9Base_00 :
    #(f9Base0 ∩ f9Base0.map (f9Act 1 0).toEmbedding) = 8 := by decide

private lemma card_inter_f9Base_11 (a : Fin 6) (b : Fin 3) (ha : a ≠ 0 ∧ a ≠ 3 ∨ b ≠ 0) :
    #(f9Base1 ∩ f9Base1.map (f9Act a b).toEmbedding) = 8 := by
  fin_cases a <;> fin_cases b <;> first | exact absurd ha (by decide) | decide

private lemma card_inter_f9Base_22 (a : Fin 6) (b : Fin 3) (h : a ≠ 0 ∨ b ≠ 0) :
    #(f9Base2 ∩ f9Base2.map (f9Act a b).toEmbedding) = 8 := by
  fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | decide

private lemma card_inter_f9Base_33 (a : Fin 6) (h : a ≠ 0) :
    #(f9Base3 ∩ f9Base3.map (f9Act a 0).toEmbedding) = 8 := by
  fin_cases a <;> first | exact absurd rfl h | decide

private lemma card_inter_act (B₁ B₂ : Finset (Fin 35)) (a₁ a₂ : Fin 6) (b₁ b₂ : Fin 3) :
    #(B₁.map (f9Act a₁ b₁).toEmbedding ∩ B₂.map (f9Act a₂ b₂).toEmbedding) =
      #(B₁ ∩ B₂.map (f9Act (a₂ - a₁) (b₂ - b₁)).toEmbedding) := by
  have himg : (B₁ ∩ B₂.map (f9Act (a₂ - a₁) (b₂ - b₁)).toEmbedding).map
      (f9Act a₁ b₁).toEmbedding =
      B₁.map (f9Act a₁ b₁).toEmbedding ∩ B₂.map (f9Act a₂ b₂).toEmbedding := by
    rw [Finset.map_inter]
    congr 1
    ext x
    simp only [Finset.mem_map_equiv]
    have hinv : (f9Act (a₂ - a₁) (b₂ - b₁)).symm ((f9Act a₁ b₁).symm x) =
        (f9Act a₂ b₂).symm x := by
      change ((f9Act (a₂ - a₁) (b₂ - b₁))⁻¹ * (f9Act a₁ b₁)⁻¹) x = (f9Act a₂ b₂)⁻¹ x
      rw [← mul_inv_rev, ← f9Act_add, show a₁ + (a₂ - a₁) = a₂ by abel,
        show b₁ + (b₂ - b₁) = b₂ by abel]
    rw [hinv]
  rw [← himg, Finset.card_map]

private lemma card_inter_f9BlockAt {k₁ k₂ : Fin 35} (hne : k₁ ≠ k₂) :
    #(f9BlockAt k₁ ∩ f9BlockAt k₂) = 8 := by
  suffices h : ∀ i j : Fin 35, i.val < j.val → #(f9BlockAt i ∩ f9BlockAt j) = 8 by
    rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
    · exact h k₁ k₂ hlt
    · exact absurd (Fin.ext heq) hne
    · rw [Finset.inter_comm]
      exact h k₂ k₁ hgt
  intro i j hij
  dsimp [f9BlockAt]
  split_ifs with hi0 hj0 hj1 hj2 hj0' hi1 hj1' hj2' hi2 hj2''
  · have hi_eq : i.val = 0 := by omega
    have hj_eq : j.val = 1 := by omega
    simp only [hi_eq, hj_eq, card_inter_act, sub_zero]
    exact card_inter_f9Base_00
  · rw [card_inter_act]; exact card_inter_f9Base_01 _ _
  · rw [card_inter_act]; exact card_inter_f9Base_02 _ _
  · rw [card_inter_act]; exact card_inter_f9Base_03 _ _
  · exfalso; omega
  · rw [card_inter_act]
    refine card_inter_f9Base_11 _ _ ?_
    have hmod_ne : (⟨(j.val - 2) % 3, by omega⟩ : Fin 6) - ⟨(i.val - 2) % 3, by omega⟩ ≠ 3 := by
      intro heq
      have hv := congrArg Fin.val heq
      have h1 : (j.val - 2) % 3 < 3 := Nat.mod_lt _ (by decide)
      have h2 : (i.val - 2) % 3 < 3 := Nat.mod_lt _ (by decide)
      rw [Fin.val_sub] at hv
      dsimp at hv
      omega
    by_cases hb : (⟨(j.val - 2) / 3, by omega⟩ : Fin 3) = ⟨(i.val - 2) / 3, by omega⟩
    · left
      refine ⟨?_, hmod_ne⟩
      intro ha
      have ha' := congrArg Fin.val (sub_eq_zero.mp ha)
      have hb' := congrArg Fin.val hb
      have hi2 : 2 ≤ i.val := by omega
      have hj2 : 2 ≤ j.val := by omega
      dsimp at ha' hb'
      omega
    · right; exact sub_ne_zero.mpr hb
  · rw [card_inter_act]; exact card_inter_f9Base_12 _ _
  · rw [card_inter_act]; exact card_inter_f9Base_13 _ _
  · exfalso; omega
  · exfalso; omega
  · rw [card_inter_act]
    refine card_inter_f9Base_22 _ _ ?_
    by_cases hb : (⟨(j.val - 11) / 6, by omega⟩ : Fin 3) = ⟨(i.val - 11) / 6, by omega⟩
    · left
      intro ha
      have ha' := congrArg Fin.val (sub_eq_zero.mp ha)
      have hb' := congrArg Fin.val hb
      have hi11 : 11 ≤ i.val := by omega
      have hj11 : 11 ≤ j.val := by omega
      dsimp at ha' hb'
      omega
    · right; exact sub_ne_zero.mpr hb
  · rw [card_inter_act]; exact card_inter_f9Base_23 _ _
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · rw [card_inter_act]
    refine card_inter_f9Base_33 _ ?_
    intro ha
    have ha' := congrArg Fin.val (sub_eq_zero.mp ha)
    have hi29 : 29 ≤ i.val := by omega
    have hj29 : 29 ≤ j.val := by omega
    have hi35 := i.isLt
    have hj35 := j.isLt
    dsimp at ha'
    omega

private lemma injective_f9BlockAt : Function.Injective f9BlockAt := by
  intro k₁ k₂ heq
  by_contra hne
  have hinter := card_inter_f9BlockAt hne
  rw [heq, Finset.inter_self, card_f9BlockAt] at hinter
  omega

private def f9Hadamard : Matrix (Fin 36) (Fin 36) ℤ :=
  Matrix.hadamardMatrixOfBlockFamily (m := 9) f9BlockAt

private lemma isNormalizedHadamard_f9Hadamard : f9Hadamard.IsNormalizedHadamard := by
  have hrow_sum : ∀ i : Fin 35,
      ∑ j : Fin 35, f9Hadamard ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = -1 := fun i ↦ by
    simp_rw [show ∀ j : Fin 35, f9Hadamard ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ =
        2 * (if j ∈ f9BlockAt i then (1 : ℤ) else 0) - 1 from fun j ↦ by
      dsimp [f9Hadamard]
      rw [Matrix.hadamardMatrixOfBlockFamily_succ_succ]
      split_ifs <;> ring]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, card_f9BlockAt]
    norm_num
  have hrow_dot : ∀ {i₁ i₂ : Fin 35}, i₁ ≠ i₂ →
      ∑ j : Fin 35, f9Hadamard ⟨i₁.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ *
        f9Hadamard ⟨i₂.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = -1 := fun {i₁ i₂} hne ↦ by
    simp_rw [show ∀ j : Fin 35,
        f9Hadamard ⟨i₁.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ *
          f9Hadamard ⟨i₂.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ =
        1 - 2 * (if j ∈ f9BlockAt i₁ then (1 : ℤ) else 0) -
          2 * (if j ∈ f9BlockAt i₂ then (1 : ℤ) else 0) +
          4 * (if j ∈ f9BlockAt i₁ ∩ f9BlockAt i₂ then (1 : ℤ) else 0) from fun j ↦ by
      dsimp [f9Hadamard]
      rw [Matrix.hadamardMatrixOfBlockFamily_succ_succ,
        Matrix.hadamardMatrixOfBlockFamily_succ_succ]
      by_cases h1 : j ∈ f9BlockAt i₁ <;> by_cases h2 : j ∈ f9BlockAt i₂ <;> simp [h1, h2]]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, card_f9BlockAt, card_inter_f9BlockAt hne]
    norm_num
  refine ⟨Matrix.IsHadamard.of_mul_conjTranspose (fun i j ↦
      Unitary.mem_iff_eq_one_or_eq_neg_one.mpr
        (Matrix.hadamardMatrixOfBlockFamily_entry_pm (m := 9) f9BlockAt i j)) ?_
      (by simpa using (isRegular_iff_ne_zero.mpr (by decide : (36 : ℤ) ≠ 0))),
    Matrix.hadamardMatrixOfBlockFamily_row_zero (m := 9) f9BlockAt,
    Matrix.hadamardMatrixOfBlockFamily_col_zero (m := 9) f9BlockAt⟩
  ext r₁ r₂
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, star_trivial]
  by_cases hr : r₁ = r₂
  · subst hr
    have hsq : ∀ k, f9Hadamard r₁ k * f9Hadamard r₁ k = 1 := fun k ↦ by
      rcases Matrix.hadamardMatrixOfBlockFamily_entry_pm (m := 9) f9BlockAt r₁ k with h | h <;>
        simp [f9Hadamard, h]
    simp [hsq]
  · simp only [Matrix.smul_apply, Matrix.one_apply_ne hr, smul_zero]
    rw [Fin.sum_univ_succ]
    have h01 : f9Hadamard r₁ 0 = 1 :=
      Matrix.hadamardMatrixOfBlockFamily_col_zero (m := 9) f9BlockAt r₁ 0 rfl
    have h02 : f9Hadamard r₂ 0 = 1 :=
      Matrix.hadamardMatrixOfBlockFamily_col_zero (m := 9) f9BlockAt r₂ 0 rfl
    rw [h01, h02, mul_one]
    rcases Fin.eq_zero_or_eq_succ r₁ with rfl | ⟨i₁, rfl⟩
    · rcases Fin.eq_zero_or_eq_succ r₂ with rfl | ⟨i₂, rfl⟩
      · exact absurd rfl hr
      · simp_rw [show ∀ j : Fin 35, f9Hadamard 0 j.succ = 1 from
          fun j ↦ Matrix.hadamardMatrixOfBlockFamily_row_zero (m := 9) f9BlockAt 0 j.succ rfl,
          one_mul]
        have heq : (∑ j : Fin 35, f9Hadamard i₂.succ j.succ) = -1 := by
          simpa [Fin.succ] using hrow_sum i₂
        linarith
    · rcases Fin.eq_zero_or_eq_succ r₂ with rfl | ⟨i₂, rfl⟩
      · simp_rw [show ∀ j : Fin 35, f9Hadamard 0 j.succ = 1 from
          fun j ↦ Matrix.hadamardMatrixOfBlockFamily_row_zero (m := 9) f9BlockAt 0 j.succ rfl,
          mul_one]
        have heq : (∑ j : Fin 35, f9Hadamard i₁.succ j.succ) = -1 := by
          simpa [Fin.succ] using hrow_sum i₁
        linarith
      · have hne : i₁ ≠ i₂ := fun h ↦ hr (congrArg Fin.succ h)
        have heq : (∑ j : Fin 35, f9Hadamard i₁.succ j.succ * f9Hadamard i₂.succ j.succ) = -1 := by
          simpa [Fin.succ] using hrow_dot hne
        linarith

/-- `designF9` is a symmetric `(35, 17, 8)`-BIBD on `Fin 35`. -/
theorem isSymmetricBIBD_designF9 : designF9.IsSymmetricBIBD 35 17 8 := by
  have heq : Matrix.hadamardDesignFinset (m := 9) f9Hadamard = designF9 := by
    ext β
    simp only [Matrix.hadamardDesignFinset_def, designF9_def, Finset.mem_image, Finset.mem_univ,
      true_and, f9Hadamard, Matrix.hadamardCoreBlock_hadamardMatrixOfBlockFamily]
  rw [← heq]
  exact isNormalizedHadamard_f9Hadamard.isSymmetricBIBD_hadamardDesignFinset (m := 9) (by decide)

/-- Central order-`2` automorphism `s₆³` of `designF9` fixing `9` points. -/
@[expose] def f9Perm9 : Equiv.Perm (Fin 35) := f9Act 3 0

private lemma f9Base1_map_act30 : f9Base1.map (f9Act 3 0).toEmbedding = f9Base1 := by decide

private lemma f9BlockAt_map_f9Perm9 (k : Fin 35) :
    ∃ k' : Fin 35, (f9BlockAt k).map f9Perm9.toEmbedding = f9BlockAt k' := by
  have hmap : ∀ (B : Finset (Fin 35)) (a : Fin 6) (b : Fin 3),
      (B.map (f9Act a b).toEmbedding).map (f9Act 3 0).toEmbedding =
        B.map (f9Act (3 + a) b).toEmbedding := fun B a b ↦ by
    rw [Finset.map_map]
    congr 1; ext x
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    rw [← Equiv.Perm.mul_apply, ← f9Act_add, zero_add]
  rcases lt_or_ge k.val 2 with h0 | h0
  · have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  · rcases lt_or_ge k.val 11 with h1 | h1
    · let t := k.val - 2
      refine ⟨k, ?_⟩
      have hL : f9BlockAt k =
          f9Base1.map (f9Act ⟨t % 3, by omega⟩ ⟨t / 3, by omega⟩).toEmbedding := by
        dsimp [f9BlockAt]; split_ifs <;> first | (exfalso; omega) | rfl
      rw [hL, show f9Perm9 = f9Act 3 0 from rfl, hmap]
      have hm : f9Act (3 + ⟨t % 3, by omega⟩) ⟨t / 3, by omega⟩ =
          f9Act ⟨t % 3, by omega⟩ ⟨t / 3, by omega⟩ * f9Act 3 0 := by
        rw [← f9Act_add, add_comm (3 : Fin 6), add_zero]
      rw [hm]
      conv_rhs => rw [← f9Base1_map_act30, Finset.map_map]
      congr 1
    · rcases lt_or_ge k.val 29 with h2 | h2
      · let t := k.val - 11
        let a' : Fin 6 := 3 + ⟨t % 6, by omega⟩
        let b : Fin 3 := ⟨t / 6, by omega⟩
        let k' : Fin 35 := ⟨11 + 6 * b.val + a'.val, by omega⟩
        refine ⟨k', ?_⟩
        have ha_lt : a'.val < 6 := a'.isLt
        have hb_lt : b.val < 3 := b.isLt
        have hk0 : ¬ k'.val < 2 := by dsimp [k']; omega
        have hk1 : ¬ k'.val < 11 := by dsimp [k']; omega
        have hk2 : k'.val < 29 := by dsimp [k']; omega
        have hL : f9BlockAt k = f9Base2.map (f9Act ⟨t % 6, by omega⟩ b).toEmbedding := by
          dsimp [f9BlockAt]; split_ifs <;> first | (exfalso; omega) | rfl
        have ha : a' = ⟨(k'.val - 11) % 6, by omega⟩ := Fin.ext (by dsimp [k']; omega)
        have hb : b = ⟨(k'.val - 11) / 6, by omega⟩ := Fin.ext (by dsimp [k']; omega)
        have hR : f9BlockAt k' = f9Base2.map (f9Act a' b).toEmbedding := by
          simp only [f9BlockAt, hk0, ↓reduceDIte, hk1, hk2, ← ha, ← hb]
        rw [hL, show f9Perm9 = f9Act 3 0 from rfl, hmap, hR]
      · let t := k.val - 29
        have hk35 := k.isLt
        let a' : Fin 6 := 3 + ⟨t, by omega⟩
        let k' : Fin 35 := ⟨29 + a'.val, by omega⟩
        refine ⟨k', ?_⟩
        have hk0 : ¬ k'.val < 2 := by dsimp [k']; omega
        have hk1 : ¬ k'.val < 11 := by dsimp [k']; omega
        have hk2 : ¬ k'.val < 29 := by dsimp [k']; omega
        have hL : f9BlockAt k = f9Base3.map (f9Act ⟨t, by omega⟩ 0).toEmbedding := by
          dsimp [f9BlockAt]; split_ifs <;> first | (exfalso; omega) | rfl
        have ha : a' = ⟨k'.val - 29, by omega⟩ := Fin.ext (by dsimp [k']; omega)
        have hR : f9BlockAt k' = f9Base3.map (f9Act a' 0).toEmbedding := by
          simp only [f9BlockAt, hk0, ↓reduceDIte, hk1, hk2, ← ha]
        rw [hL, show f9Perm9 = f9Act 3 0 from rfl, hmap, hR]

/-- `f9Perm9` is an order-2 automorphism of `designF9` fixing `9` points. -/
theorem f9Perm9_props :
    (∀ β ∈ designF9, β.map f9Perm9.toEmbedding ∈ designF9) ∧
      f9Perm9 ^ 2 = 1 ∧ f9Perm9 ≠ 1 ∧
      Fintype.card {p : Fin 35 // f9Perm9 p = p} = 9 := by
  refine ⟨fun β hβ ↦ ?_, ?_, ?_, ?_⟩
  · rw [designF9_def] at hβ ⊢
    rcases Finset.mem_image.mp hβ with ⟨k, -, rfl⟩
    obtain ⟨k', hk'⟩ := f9BlockAt_map_f9Perm9 k
    rw [hk']
    exact Finset.mem_image_of_mem _ (Finset.mem_univ k')
  · rw [f9Perm9, sq, ← f9Act_add]
    have h0 : (3 : Fin 6) + 3 = 0 := by decide
    rw [h0, zero_add, f9Act_zero]
  · intro h1; have h0 := Equiv.Perm.ext_iff.mp h1 0; revert h0; decide
  · rw [Fintype.card_subtype]; decide

end DesignF9Construction

/-! ### 4. Combined `Fin 35` Realizability and `3-(36, 18, 8)` Hadamard Extensions -/

section RealizabilityAndExtensions

private lemma card_fixed_permCongr {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (e : α ≃ β) (σ : Equiv.Perm α) :
    Fintype.card {y : β // e.permCongr σ y = y} = Fintype.card {x : α // σ x = x} :=
  Fintype.card_congr
    { toFun := fun y ↦ ⟨e.symm y.1, by simpa [Equiv.permCongr_apply] using congrArg e.symm y.2⟩
      invFun := fun x ↦ ⟨e x.1, by simp [Equiv.permCongr_apply, x.2]⟩
      left_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      right_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1) }

private lemma permCongr_invariant {α β : Type*} [DecidableEq β]
    (e : α ≃ β) {B : Finset (Finset α)} {σ : Equiv.Perm α}
    (hinv : ∀ γ ∈ B, γ.map σ.toEmbedding ∈ B) :
    ∀ γ ∈ B.image (Finset.map e.toEmbedding),
      γ.map (e.permCongr σ).toEmbedding ∈ B.image (Finset.map e.toEmbedding) := by
  intro γ hγ
  rcases Finset.mem_image.mp hγ with ⟨δ, hδ, rfl⟩
  refine Finset.mem_image.mpr ⟨δ.map σ.toEmbedding, hinv δ hδ, ?_⟩
  ext y
  simp only [Finset.mem_map_equiv]
  have heq : (e.permCongr σ).symm y = e (σ.symm (e.symm y)) := by
    apply (e.permCongr σ).injective
    simp [Equiv.permCongr_apply]
  rw [heq]; simp

private lemma exists_witness_from_d35 {f : ℕ} (σ : Equiv.Perm D35Point)
    (h : (∀ β ∈ d35Blocks, β.map σ.toEmbedding ∈ d35Blocks) ∧
      σ ^ 2 = 1 ∧ σ ≠ 1 ∧ Fintype.card {p : D35Point // σ p = p} = f) :
    ∃ B : Finset (Finset (Fin 35)), B.IsSymmetricBIBD 35 17 8 ∧
      ∃ τ : Equiv.Perm (Fin 35), (∀ β ∈ B, β.map τ.toEmbedding ∈ B) ∧
        τ ^ 2 = 1 ∧ τ ≠ 1 ∧ Fintype.card {p : Fin 35 // τ p = p} = f := by
  let e : D35Point ≃ Fin 35 := Fintype.equivOfCardEq (by rw [card_d35Point, Fintype.card_fin])
  refine ⟨d35Blocks.image (Finset.map e.toEmbedding),
    (Equiv.isSymmetricBIBD_image_iff e).mpr isSymmetricBIBD_d35Blocks,
    e.permCongr σ, permCongr_invariant e h.1,
    by
      ext x
      simp [sq, Equiv.permCongr_apply,
        show σ (σ (e.symm x)) = e.symm x from by
          simpa [sq] using Equiv.Perm.ext_iff.mp h.2.1 (e.symm x)],
    fun h1 ↦ h.2.2.1 (Equiv.ext fun x ↦ by
      have hx := Equiv.Perm.ext_iff.mp h1 (e x)
      simpa [Equiv.permCongr_apply] using congrArg e.symm hx),
    (card_fixed_permCongr e σ).trans h.2.2.2⟩

/-- Every admissible involution fixed-point count `f ∈ {3, 5, 7, 9, 11, 15}` is realized by an
explicit symmetric `2-(35, 17, 8)` design on `Fin 35` admitting an order-`2` automorphism with
exactly `f` fixed points. -/
theorem exists_isSymmetricBIBD_35_17_8_with_involution :
    ∀ f ∈ ({3, 5, 7, 9, 11, 15} : Finset ℕ),
      ∃ B : Finset (Finset (Fin 35)), B.IsSymmetricBIBD 35 17 8 ∧
        ∃ σ : Equiv.Perm (Fin 35), (∀ β ∈ B, β.map σ.toEmbedding ∈ B) ∧
          σ ^ 2 = 1 ∧ σ ≠ 1 ∧ Fintype.card {p : Fin 35 // σ p = p} = f := by
  intro f hf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_witness_from_d35 d35Perm3 d35Perm3_props
  · exact ⟨latin6Design, isSymmetricBIBD_latin6Design, latin6Perm5, latin6Perm5_props⟩
  · exact exists_witness_from_d35 d35Perm7 d35Perm7_props
  · exact ⟨designF9, isSymmetricBIBD_designF9, f9Perm9, f9Perm9_props⟩
  · exact exists_witness_from_d35 d35Perm11 d35Perm11_props
  · exact exists_witness_from_d35 d35Perm15 d35Perm15_props

/-- Hadamard `3-(36, 18, 8)` extension of `d35Blocks` on `Option D35Point`. -/
@[expose] def d35HadamardExtend : Finset (Finset (Option D35Point)) :=
  d35Blocks.hadamardExtend

/-- Hadamard `3-(36, 18, 8)` extension of `latin6Design` on `Option (Fin 35)`. -/
@[expose] def latin6HadamardExtend : Finset (Finset (Option (Fin 35))) :=
  latin6Design.hadamardExtend

/-- Hadamard `3-(36, 18, 8)` extension of `designF9` on `Option (Fin 35)`. -/
@[expose] def designF9HadamardExtend : Finset (Finset (Option (Fin 35))) :=
  designF9.hadamardExtend

/-- `d35HadamardExtend` is a `3-(36, 18, 8)`-design on `Option D35Point`. -/
theorem isTDesign_d35HadamardExtend : d35HadamardExtend.IsTDesign 3 36 18 8 :=
  isSymmetricBIBD_d35Blocks.isTDesign_hadamardExtend (t := 9) (by decide)

/-- `d35HadamardExtend` has `70` blocks. -/
theorem card_d35HadamardExtend : #d35HadamardExtend = 70 :=
  isSymmetricBIBD_d35Blocks.card_hadamardExtend (t := 9) (by decide)

/-- `latin6HadamardExtend` is a `3-(36, 18, 8)`-design on `Option (Fin 35)`. -/
theorem isTDesign_latin6HadamardExtend : latin6HadamardExtend.IsTDesign 3 36 18 8 :=
  isSymmetricBIBD_latin6Design.isTDesign_hadamardExtend (t := 9) (by decide)

/-- `latin6HadamardExtend` has `70` blocks. -/
theorem card_latin6HadamardExtend : #latin6HadamardExtend = 70 :=
  isSymmetricBIBD_latin6Design.card_hadamardExtend (t := 9) (by decide)

/-- `designF9HadamardExtend` is a `3-(36, 18, 8)`-design on `Option (Fin 35)`. -/
theorem isTDesign_designF9HadamardExtend : designF9HadamardExtend.IsTDesign 3 36 18 8 :=
  isSymmetricBIBD_designF9.isTDesign_hadamardExtend (t := 9) (by decide)

/-- `designF9HadamardExtend` has `70` blocks. -/
theorem card_designF9HadamardExtend : #designF9HadamardExtend = 70 :=
  isSymmetricBIBD_designF9.card_hadamardExtend (t := 9) (by decide)

end RealizabilityAndExtensions

end Papers.arxiv_2503_13722
