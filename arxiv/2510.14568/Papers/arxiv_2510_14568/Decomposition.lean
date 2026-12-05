module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niccolo' Castronuovo, Alberto Dennunzio,
   Luciano Margara, "Decidability and Characterization of Expansivity for Group Cellular
   Automata", arXiv:2510.14568, https://arxiv.org/abs/2510.14568. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Colex
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Papers.arxiv_2510_14568.GroupSubshift
public import Papers.arxiv_2510_14568.InvariantlySimple
public import Papers.arxiv_2510_14568.LinearCAMixing
public import Papers.arxiv_2510_14568.SimpleProducts

import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Linarith

/-!
# Computable GCA Decomposition, Theorem 4, and Theorem 6

Formalizes:
- A computable finite quotient group `CosetGroup H` and computable quotient local rule
  `LocalGCA.quotientCoset` (with zero `Classical.choice`).
- **Algorithm 1 (`Decomposition`, `main.tex:1017-1032`)** as a computable recursive function
  `decomposition` decomposing any local GCA on a finite linearly ordered group into invariantly
  simple components.
- **Theorem 4 (`rem`, `main.tex:1043-1054`)**: `decomposition_invariantlySimple`,
  `decomposition_injective_iff`, and `decomposition_isExpansive_iff`.
- **Theorem 6 (`espimplicatrans`, `main.tex:1096-1116`)** and **Remark 2 (`main.tex:1120-1122`)**:
  every expansive GCA on a finite group is topologically mixing and hence topologically transitive.

## Main definitions

- `CosetGroup`: computable finite quotient group `G / H` represented by left-coset `Finset`s.
- `LocalGCA.quotientCoset`: computable local rule for the quotient GCA on `CosetGroup H`.
- `properFullyInvariantFinsets`: computable finset of all proper nontrivial fully invariant
  subgroups of a finite group `G`.
- `GCAComponent`, `decomposition` (**Algorithm 1**, `main.tex:1017-1032`): computable decomposition
  of a finite-group local GCA into invariantly simple components.

## Main results

- `decomposition_invariantlySimple`, `decomposition_injective_iff`,
  `decomposition_isExpansive_iff` (**Theorem 4**, `rem`, `main.tex:1043`).
- `GCA.isTopologicallyMixing_of_isExpansive` (**Remark 2**, `main.tex:1120`) and
  `GCA.isTopologicallyTransitive_of_isExpansive` (**Theorem 6**, `espimplicatrans`,
  `main.tex:1096`).
-/

public section

namespace Papers.arxiv_2510_14568

/-! ### Computable finite quotient group `CosetGroup H` -/

section CosetGroupSection

variable {G : Type*} [Group G] [Fintype G]

/-- The left coset `g H` as a computable `Finset G`. -/
def leftCosetFinset (H : Subgroup G) [DecidablePred (· ∈ H)] (g : G) : Finset G :=
  Finset.univ.filter fun x ↦ g⁻¹ * x ∈ H

theorem mem_leftCosetFinset {H : Subgroup G} [DecidablePred (· ∈ H)] {g x : G} :
    x ∈ leftCosetFinset H g ↔ g⁻¹ * x ∈ H := by
  simp [leftCosetFinset]

theorem leftCosetFinset_eq_iff {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} :
    leftCosetFinset H a = leftCosetFinset H b ↔ a⁻¹ * b ∈ H := by
  constructor
  · intro heq
    have hb : b ∈ leftCosetFinset H a := by
      rw [heq, mem_leftCosetFinset, inv_mul_cancel]
      exact H.one_mem
    exact mem_leftCosetFinset.mp hb
  · intro hab
    ext x
    rw [mem_leftCosetFinset, mem_leftCosetFinset]
    constructor
    · intro hax
      have h1 : (a⁻¹ * b)⁻¹ * (a⁻¹ * x) ∈ H := H.mul_mem (H.inv_mem hab) hax
      simpa [mul_assoc] using h1
    · intro hbx
      have h1 : (a⁻¹ * b) * (b⁻¹ * x) ∈ H := H.mul_mem hab hbx
      simpa [mul_assoc] using h1

/-- Computable finite quotient group `G / H` whose elements are left-coset `Finset`s. -/
@[ext]
structure CosetGroup (H : Subgroup G) [DecidablePred (· ∈ H)] where
  /-- The underlying left coset `g H ⊆ G`. -/
  carrier : Finset G
  /-- Witness that `carrier` is a left coset of `H`. -/
  isCoset : ∃ g : G, carrier = leftCosetFinset H g

/-- Canonical projection `G → CosetGroup H`. -/
def mkCoset (H : Subgroup G) [DecidablePred (· ∈ H)] (g : G) : CosetGroup H :=
  ⟨leftCosetFinset H g, ⟨g, rfl⟩⟩

theorem mkCoset_eq_iff {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} :
    mkCoset H a = mkCoset H b ↔ a⁻¹ * b ∈ H := by
  rw [CosetGroup.ext_iff]
  exact leftCosetFinset_eq_iff

theorem mkCoset_surjective (H : Subgroup G) [DecidablePred (· ∈ H)] :
    Function.Surjective (mkCoset H) := fun C ↦ by
  rcases C.isCoset with ⟨g, hg⟩
  exact ⟨g, CosetGroup.ext hg.symm⟩

variable [DecidableEq G]

instance instDecidableEqCosetGroup (H : Subgroup G) [DecidablePred (· ∈ H)] :
    DecidableEq (CosetGroup H) := fun a b ↦
  decidable_of_iff (a.carrier = b.carrier) CosetGroup.ext_iff.symm

instance instFintypeCosetGroup (H : Subgroup G) [DecidablePred (· ∈ H)] :
    Fintype (CosetGroup H) where
  elems := (Finset.univ.image (leftCosetFinset H)).attach.map
    ⟨fun s ↦ ⟨s.1, by
        rcases Finset.mem_image.mp s.2 with ⟨g, _, hg⟩
        exact ⟨g, hg.symm⟩⟩,
      fun a b h ↦ Subtype.ext (congrArg CosetGroup.carrier h)⟩
  complete C := by
    rw [Finset.mem_map]
    rcases C.isCoset with ⟨g, hg⟩
    have hmem : C.carrier ∈ Finset.univ.image (leftCosetFinset H) :=
      Finset.mem_image.mpr ⟨g, Finset.mem_univ g, hg.symm⟩
    refine ⟨⟨C.carrier, hmem⟩, Finset.mem_attach _ _, ?_⟩
    exact CosetGroup.ext rfl

instance instLinearOrderCosetGroup [LinearOrder G] (H : Subgroup G) [DecidablePred (· ∈ H)] :
    LinearOrder (CosetGroup H) :=
  LinearOrder.lift' (fun C : CosetGroup H ↦ toColex C.carrier)
    (fun _ _ h ↦ CosetGroup.ext (toColex.injective h))

private theorem coset_biUnion_eq {H : Subgroup G} [DecidablePred (· ∈ H)] [H.Normal] (a b : G) :
    ((leftCosetFinset H a).biUnion fun x ↦ (leftCosetFinset H b).image (x * ·)) =
      leftCosetFinset H (a * b) := by
  ext z
  rw [Finset.mem_biUnion, mem_leftCosetFinset]
  constructor
  · rintro ⟨x, hx, hz⟩
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    rw [mem_leftCosetFinset] at hx hy
    have hconj : b⁻¹ * (a⁻¹ * x) * b ∈ H := by
      have h := (‹H.Normal›).conj_mem (a⁻¹ * x) hx b⁻¹
      simpa using h
    have hprod : (b⁻¹ * (a⁻¹ * x) * b) * (b⁻¹ * y) ∈ H := H.mul_mem hconj hy
    simpa [mul_assoc] using hprod
  · intro hz
    refine ⟨a, mem_leftCosetFinset.mpr (by rw [inv_mul_cancel]; exact H.one_mem), ?_⟩
    rw [Finset.mem_image]
    refine ⟨a⁻¹ * z, mem_leftCosetFinset.mpr (by simpa [mul_assoc] using hz), by simp⟩

private theorem coset_image_inv_eq {H : Subgroup G} [DecidablePred (· ∈ H)] [H.Normal] (a : G) :
    (leftCosetFinset H a).image (·⁻¹) = leftCosetFinset H a⁻¹ := by
  ext z
  rw [Finset.mem_image, mem_leftCosetFinset]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_leftCosetFinset] at hx
    have h1 : a * (a⁻¹ * x)⁻¹ * a⁻¹ ∈ H := (‹H.Normal›).conj_mem _ (H.inv_mem hx) a
    simpa [mul_assoc] using h1
  · intro hz
    refine ⟨z⁻¹, mem_leftCosetFinset.mpr ?_, inv_inv z⟩
    have h1 : a⁻¹ * (a * z)⁻¹ * a ∈ H := by
      have h := (‹H.Normal›).conj_mem _ (H.inv_mem (by simpa using hz)) a⁻¹
      simpa using h
    simpa [mul_assoc] using h1

instance instGroupCosetGroup (H : Subgroup G) [DecidablePred (· ∈ H)] [H.Normal] :
    Group (CosetGroup H) where
  one := mkCoset H 1
  mul C₁ C₂ :=
    ⟨C₁.carrier.biUnion fun x ↦ C₂.carrier.image (x * ·), by
      rcases C₁.isCoset with ⟨a, ha⟩
      rcases C₂.isCoset with ⟨b, hb⟩
      exact ⟨a * b, by rw [ha, hb, coset_biUnion_eq]⟩⟩
  inv C :=
    ⟨C.carrier.image (·⁻¹), by
      rcases C.isCoset with ⟨a, ha⟩
      exact ⟨a⁻¹, by rw [ha, coset_image_inv_eq]⟩⟩
  mul_assoc C₁ C₂ C₃ := by
    rcases C₁ with ⟨c₁, ⟨a, rfl⟩⟩
    rcases C₂ with ⟨c₂, ⟨b, rfl⟩⟩
    rcases C₃ with ⟨c₃, ⟨c, rfl⟩⟩
    apply CosetGroup.ext
    change ((leftCosetFinset H a).biUnion fun x ↦ (leftCosetFinset H b).image (x * ·)).biUnion
        (fun x ↦ (leftCosetFinset H c).image (x * ·)) =
      (leftCosetFinset H a).biUnion fun x ↦
        ((leftCosetFinset H b).biUnion fun y ↦ (leftCosetFinset H c).image (y * ·)).image (x * ·)
    rw [coset_biUnion_eq, coset_biUnion_eq, coset_biUnion_eq, coset_biUnion_eq, mul_assoc]
  one_mul C := by
    rcases C with ⟨c, ⟨a, rfl⟩⟩
    apply CosetGroup.ext
    change ((leftCosetFinset H 1).biUnion fun x ↦ (leftCosetFinset H a).image (x * ·)) =
      leftCosetFinset H a
    rw [coset_biUnion_eq, one_mul]
  mul_one C := by
    rcases C with ⟨c, ⟨a, rfl⟩⟩
    apply CosetGroup.ext
    change ((leftCosetFinset H a).biUnion fun x ↦ (leftCosetFinset H 1).image (x * ·)) =
      leftCosetFinset H a
    rw [coset_biUnion_eq, mul_one]
  inv_mul_cancel C := by
    rcases C with ⟨c, ⟨a, rfl⟩⟩
    apply CosetGroup.ext
    change ((leftCosetFinset H a).image (·⁻¹)).biUnion
        (fun x ↦ (leftCosetFinset H a).image (x * ·)) = leftCosetFinset H 1
    rw [coset_image_inv_eq, coset_biUnion_eq, inv_mul_cancel]

/-- Homomorphism `G →* CosetGroup H`. -/
def mkCosetHom (H : Subgroup G) [DecidablePred (· ∈ H)] [H.Normal] : G →* CosetGroup H where
  toFun := mkCoset H
  map_one' := rfl
  map_mul' a b := by
    apply CosetGroup.ext
    change leftCosetFinset H (a * b) =
      (leftCosetFinset H a).biUnion fun x ↦ (leftCosetFinset H b).image (x * ·)
    exact (coset_biUnion_eq a b).symm

/-- Canonical isomorphism `G ⧸ H ≃* CosetGroup H`. -/
noncomputable def quotientEquivCoset (H : Subgroup G) [DecidablePred (· ∈ H)] [H.Normal] :
    (G ⧸ H) ≃* CosetGroup H := by
  let φ : (G ⧸ H) →* CosetGroup H :=
    QuotientGroup.lift H (mkCosetHom H) fun h hh ↦ by
      change mkCoset H h = mkCoset H 1
      rw [mkCoset_eq_iff]
      simpa using H.inv_mem hh
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro q hq
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have h1 : mkCoset H g = mkCoset H 1 := hq
      rw [mkCoset_eq_iff] at h1
      have hg : g ∈ H := by simpa using H.inv_mem h1
      exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff g).mpr hg)
    · intro C
      obtain ⟨g, rfl⟩ := mkCoset_surjective H C
      exact ⟨QuotientGroup.mk g, rfl⟩
  exact MulEquiv.ofBijective φ hbij

theorem quotientEquivCoset_mk (H : Subgroup G) [DecidablePred (· ∈ H)] [H.Normal] (g : G) :
    quotientEquivCoset H (QuotientGroup.mk g) = mkCoset H g := by rfl

theorem card_cosetGroup_mul (H : Subgroup G) [DecidablePred (· ∈ H)] [H.Normal] :
    Fintype.card (CosetGroup H) * Fintype.card H = Fintype.card G := by
  classical
  have hL := Subgroup.card_eq_card_quotient_mul_card_subgroup H
  have h1 : Nat.card (G ⧸ H) = Fintype.card (CosetGroup H) := by
    rw [Nat.card_congr (quotientEquivCoset H).toEquiv, Nat.card_eq_fintype_card]
  have h2 : Nat.card H = Fintype.card H := Nat.card_eq_fintype_card
  have h3 : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
  rw [h1, h2, h3] at hL
  exact hL.symm

/-- Computable action of an `H`-preserving endomorphism `φ : G →* G` on `CosetGroup H`. -/
def mapCoset (H : Subgroup G) [DecidablePred (· ∈ H)] (φ : G →* G)
    (hφ : ∀ h ∈ H, φ h ∈ H) (C : CosetGroup H) : CosetGroup H :=
  ⟨Finset.univ.filter fun y ↦ ∃ x ∈ C.carrier, (φ x)⁻¹ * y ∈ H, by
    rcases C.isCoset with ⟨g, hg⟩
    refine ⟨φ g, ?_⟩
    ext y
    rw [Finset.mem_filter, mem_leftCosetFinset]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, hxy⟩
      rw [hg, mem_leftCosetFinset] at hx
      have h1 : φ (g⁻¹ * x) ∈ H := hφ _ hx
      rw [map_mul, map_inv] at h1
      have hprod := H.mul_mem h1 hxy
      simpa [mul_assoc] using hprod
    · intro hgy
      exact ⟨g, by rw [hg, mem_leftCosetFinset, inv_mul_cancel]; exact H.one_mem, hgy⟩⟩

omit [DecidableEq G] in
theorem mapCoset_mkCoset {H : Subgroup G} [DecidablePred (· ∈ H)] (φ : G →* G)
    (hφ : ∀ h ∈ H, φ h ∈ H) (g : G) :
    mapCoset H φ hφ (mkCoset H g) = mkCoset H (φ g) := by
  apply CosetGroup.ext
  ext y
  change y ∈ Finset.univ.filter (fun y ↦ ∃ x ∈ leftCosetFinset H g, (φ x)⁻¹ * y ∈ H) ↔
    y ∈ leftCosetFinset H (φ g)
  rw [Finset.mem_filter, mem_leftCosetFinset]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, hxy⟩
    rw [mem_leftCosetFinset] at hx
    have h1 : φ (g⁻¹ * x) ∈ H := hφ _ hx
    rw [map_mul, map_inv] at h1
    have hprod := H.mul_mem h1 hxy
    simpa [mul_assoc] using hprod
  · intro hgy
    exact ⟨g, mem_leftCosetFinset.mpr (by rw [inv_mul_cancel]; exact H.one_mem), hgy⟩

omit [Fintype G] [DecidableEq G] in
private theorem LocalGCA.compHom_mem_of_preservesSubgroup {ρ : ℕ} (L : LocalGCA G ρ)
    (H : Subgroup G) (hinv : L.toGCA.PreservesSubgroup H) (k : Fin (2 * ρ + 1))
    {h : G} (hh : h ∈ H) : L.compHom k h ∈ H := by
  let w : Fin (2 * ρ + 1) → G := fun j ↦ if j = k then h else 1
  have hw : ∀ j, w j ∈ H := fun j ↦ by
    dsimp only [w]
    split_ifs
    · exact hh
    · exact H.one_mem
  have hmem := (L.preservesSubgroup_iff_localRule H).mp hinv w hw
  have heq : L.localRule w = L.compHom k h := by
    rw [L.localRule_eq_prod_compHom]
    have hprod : ∀ l : List (Fin (2 * ρ + 1)), l.Nodup →
        (l.map fun j ↦ L.compHom j (w j)).prod = if k ∈ l then L.compHom k h else 1 := by
      intro l hnd
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.prod_cons, ih hnd.2]
        by_cases hak : a = k
        · subst hak
          simp [w, hnd.1]
        · have hwa : w a = 1 := by simp [w, hak]
          rw [hwa, map_one, one_mul]
          simp [Ne.symm hak]
    rw [hprod (List.finRange (2 * ρ + 1)) (List.nodup_finRange _)]
    simp [List.mem_finRange]
  rwa [heq] at hmem

/-- Computable local rule for the quotient GCA on `CosetGroup H` (`main.tex:988`). -/
def LocalGCA.quotientCoset {ρ : ℕ} (L : LocalGCA G ρ) (H : Subgroup G)
    [DecidablePred (· ∈ H)] [H.Normal] (hinv : L.toGCA.PreservesSubgroup H) :
    LocalGCA (CosetGroup H) ρ where
  localRule :=
    { toFun := fun w ↦
        ((List.finRange (2 * ρ + 1)).map fun k ↦
          mapCoset H (L.compHom k)
            (fun _ hh ↦ L.compHom_mem_of_preservesSubgroup H hinv k hh) (w k)).prod
      map_one' := by
        have h1 : ∀ k : Fin (2 * ρ + 1),
            mapCoset H (L.compHom k)
              (fun _ hh ↦ L.compHom_mem_of_preservesSubgroup H hinv k hh) (1 : CosetGroup H) =
            1 := fun k ↦ by
          change mapCoset H (L.compHom k) _ (mkCoset H 1) = mkCoset H 1
          rw [mapCoset_mkCoset, map_one]
        have hlist : ∀ l : List (Fin (2 * ρ + 1)),
            (l.map fun k ↦ mapCoset H (L.compHom k)
              (fun _ hh ↦ L.compHom_mem_of_preservesSubgroup H hinv k hh)
              ((1 : Fin (2 * ρ + 1) → CosetGroup H) k)).prod = 1 := fun l ↦ by
          induction l with
          | nil => rfl
          | cons a l ih => rw [List.map_cons, List.prod_cons, Pi.one_apply, h1 a, ih, one_mul]
        exact hlist (List.finRange (2 * ρ + 1))
      map_mul' := fun w₁ w₂ ↦ by
        choose g₁ hg₁ using fun k ↦ mkCoset_surjective H (w₁ k)
        choose g₂ hg₂ using fun k ↦ mkCoset_surjective H (w₂ k)
        have hstep : ∀ g : Fin (2 * ρ + 1) → G,
            ((List.finRange (2 * ρ + 1)).map fun k ↦
              mapCoset H (L.compHom k)
                (fun _ hh ↦ L.compHom_mem_of_preservesSubgroup H hinv k hh)
                (mkCoset H (g k))).prod =
            mkCoset H (L.localRule g) := fun g ↦ by
          rw [L.localRule_eq_prod_compHom]
          change _ = mkCosetHom H _
          rw [map_list_prod, List.map_map]
          congr 1
          refine List.map_congr_left fun k _ ↦ ?_
          exact mapCoset_mkCoset (L.compHom k) _ (g k)
        have hw1 : w₁ = fun k ↦ mkCoset H (g₁ k) := funext fun k ↦ (hg₁ k).symm
        have hw2 : w₂ = fun k ↦ mkCoset H (g₂ k) := funext fun k ↦ (hg₂ k).symm
        have hwm : w₁ * w₂ = fun k ↦ mkCoset H ((g₁ * g₂) k) := funext fun k ↦ by
          rw [Pi.mul_apply, hw1, hw2, Pi.mul_apply]
          exact (map_mul (mkCosetHom H) (g₁ k) (g₂ k)).symm
        rw [hwm, hstep (g₁ * g₂), hw1, hw2, hstep g₁, hstep g₂, map_mul]
        exact map_mul (mkCosetHom H) (L.localRule g₁) (L.localRule g₂) }

theorem LocalGCA.quotientCoset_toGCA {ρ : ℕ} (L : LocalGCA G ρ) (H : Subgroup G)
    [DecidablePred (· ∈ H)] [H.Normal] (hinv : L.toGCA.PreservesSubgroup H) :
    (L.quotientCoset H hinv).toGCA =
      (L.toGCA.quotient H hinv).mapEquiv (quotientEquivCoset H) := by
  apply GCA.ext
  apply MonoidHom.ext
  intro q
  funext i
  choose c hc using fun z ↦ mkCoset_surjective H (q z)
  have hq : q = fun z ↦ mkCoset H (c z) := funext fun z ↦ (hc z).symm
  rw [hq]
  have hrhs : (L.toGCA.quotient H hinv).mapEquiv (quotientEquivCoset H)
      (fun z ↦ mkCoset H (c z)) i = mkCoset H (L.toGCA c i) := by
    rw [GCA.mapEquiv_apply]
    have hpre : (fun z ↦ (quotientEquivCoset H).symm (mkCoset H (c z))) =
        fun z ↦ QuotientGroup.mk (c z) := by
      ext z
      rw [← quotientEquivCoset_mk H (c z), MulEquiv.symm_apply_apply]
    rw [hpre, GCA.quotient_mk, quotientEquivCoset_mk]
  change (L.quotientCoset H hinv).toGCA (fun z ↦ mkCoset H (c z)) i =
    (L.toGCA.quotient H hinv).mapEquiv (quotientEquivCoset H) (fun z ↦ mkCoset H (c z)) i
  rw [hrhs, LocalGCA.toGCA_apply, LocalGCA.toGCA_apply, L.localRule_eq_prod_compHom]
  change ((List.finRange (2 * ρ + 1)).map fun k ↦
      mapCoset H (L.compHom k) _ (mkCoset H (LocalGCA.window ρ c i k))).prod =
    mkCosetHom H ((List.finRange (2 * ρ + 1)).map fun k ↦
      L.compHom k (LocalGCA.window ρ c i k)).prod
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun k _ ↦ ?_
  exact mapCoset_mkCoset (L.compHom k) _ _

end CosetGroupSection

/-! ### Computable proper nontrivial fully invariant subgroups -/

section FullyInvariantFinset

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Convert a subgroup-closed `Finset G` into a `Subgroup G` with computable membership. -/
def finsetToSubgroup (S : Finset G) (h1 : (1 : G) ∈ S)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hinv : ∀ a ∈ S, a⁻¹ ∈ S) : Subgroup G where
  carrier := (S : Set G)
  one_mem' := h1
  mul_mem' ha hb := hmul _ ha _ hb
  inv_mem' ha := hinv _ ha

omit [Fintype G] [DecidableEq G] in
theorem mem_finsetToSubgroup (S : Finset G) (h1 : (1 : G) ∈ S)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hinv : ∀ a ∈ S, a⁻¹ ∈ S) (g : G) :
    g ∈ finsetToSubgroup S h1 hmul hinv ↔ g ∈ S := by
  rfl

instance instDecidablePredMemFinsetToSubgroup (S : Finset G) (h1 : (1 : G) ∈ S)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hinv : ∀ a ∈ S, a⁻¹ ∈ S) :
    DecidablePred (· ∈ finsetToSubgroup S h1 hmul hinv) :=
  fun g ↦ inferInstanceAs (Decidable (g ∈ S))

theorem card_finsetToSubgroup (S : Finset G) (h1 : (1 : G) ∈ S)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hinv : ∀ a ∈ S, a⁻¹ ∈ S) :
    Fintype.card (finsetToSubgroup S h1 hmul hinv) = S.card := by
  let e : (finsetToSubgroup S h1 hmul hinv : Type _) ≃ S := Equiv.refl _
  rw [Fintype.card_congr e, Fintype.card_coe]

/-- Decidable predicate characterizing proper nontrivial fully invariant subgroups of `G` as
`Finset`s. -/
structure IsProperFullyInvariantFinset (S : Finset G) : Prop where
  /-- `S` is nontrivial (`|S| > 1`). -/
  one_lt_card : 1 < S.card
  /-- `S` is proper (`|S| < |G|`). -/
  card_lt : S.card < Fintype.card G
  /-- `1 ∈ S`. -/
  one_mem : (1 : G) ∈ S
  /-- `S` is closed under multiplication. -/
  mul_mem : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S
  /-- `S` is closed under inversion. -/
  inv_mem : ∀ a ∈ S, a⁻¹ ∈ S
  /-- `S` is invariant under every group endomorphism of `G`. -/
  endo_mem : ∀ f : G → G, (f 1 = 1 ∧ ∀ a b : G, f (a * b) = f a * f b) → ∀ g ∈ S, f g ∈ S

omit [DecidableEq G] in
theorem isProperFullyInvariantFinset_iff (S : Finset G) :
    IsProperFullyInvariantFinset S ↔
      1 < S.card ∧ S.card < Fintype.card G ∧ (1 : G) ∈ S ∧
      (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧ (∀ a ∈ S, a⁻¹ ∈ S) ∧
      (∀ f : G → G, (f 1 = 1 ∧ ∀ a b : G, f (a * b) = f a * f b) → ∀ g ∈ S, f g ∈ S) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

instance instDecidablePredIsProperFullyInvariantFinset :
    DecidablePred (IsProperFullyInvariantFinset (G := G)) := fun S ↦
  decidable_of_iff' _ (isProperFullyInvariantFinset_iff S)

end FullyInvariantFinset

/-- Computable finset of all proper nontrivial fully invariant subgroups of `G`. -/
def properFullyInvariantFinsets (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Finset (Finset G) :=
  Finset.univ.powerset.filter IsProperFullyInvariantFinset

section FullyInvariantFinset

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem mem_properFullyInvariantFinsets (S : Finset G) :
    S ∈ properFullyInvariantFinsets G ↔ IsProperFullyInvariantFinset S := by
  unfold properFullyInvariantFinsets
  simp

omit [DecidableEq G] in
theorem isFullyInvariant_finsetToSubgroup {S : Finset G} (hS : IsProperFullyInvariantFinset S) :
    IsFullyInvariant (finsetToSubgroup S hS.one_mem hS.mul_mem hS.inv_mem) := by
  rw [isFullyInvariant_iff]
  intro φ g hg
  exact hS.endo_mem φ ⟨map_one φ, map_mul φ⟩ g hg

omit [DecidableEq G] in
theorem normal_finsetToSubgroup {S : Finset G} (hS : IsProperFullyInvariantFinset S) :
    (finsetToSubgroup S hS.one_mem hS.mul_mem hS.inv_mem).Normal :=
  (isFullyInvariant_finsetToSubgroup hS).normal

theorem properFullyInvariantFinsets_eq_empty_iff :
    properFullyInvariantFinsets G = ∅ ↔ IsInvariantlySimple G := by
  rw [isInvariantlySimple_iff, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro hempty H hH
    classical
    let S : Finset G := Finset.univ.filter (· ∈ H)
    have hnot : ¬ IsProperFullyInvariantFinset S := fun hS ↦
      hempty S (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hS⟩)
    have h1 : (1 : G) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.one_mem⟩
    have hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := fun a ha b hb ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        H.mul_mem (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2⟩
    have hinv : ∀ a ∈ S, a⁻¹ ∈ S := fun a ha ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.inv_mem (Finset.mem_filter.mp ha).2⟩
    have hfi : ∀ f : G → G, (f 1 = 1 ∧ ∀ a b : G, f (a * b) = f a * f b) → ∀ g ∈ S, f g ∈ S := by
      intro f ⟨hf1, hfmul⟩ g hg
      let φ : G →* G := { toFun := f, map_one' := hf1, map_mul' := hfmul }
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (isFullyInvariant_iff.mp hH) φ g (Finset.mem_filter.mp hg).2⟩
    have hcard_le : S.card ≤ Fintype.card G := Finset.card_le_univ S
    have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨1, h1⟩
    by_cases hle1 : S.card ≤ 1
    · left
      rw [eq_bot_iff]
      intro g hg
      have hgS : g ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩
      have hcard1 : S.card = 1 := by omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
      rw [hx, Finset.mem_singleton] at h1 hgS
      exact Subgroup.mem_bot.mpr (hgS.trans h1.symm)
    · right
      have hcard_eq : S.card = Fintype.card G := by
        by_contra hne
        exact hnot ⟨by omega, by omega, h1, hmul, hinv, hfi⟩
      have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S hcard_eq
      rw [eq_top_iff]
      intro g _
      have hgS : g ∈ S := by rw [hSuniv]; exact Finset.mem_univ g
      exact (Finset.mem_filter.mp hgS).2
  · intro hIS S hSmem
    have hS : IsProperFullyInvariantFinset S := (Finset.mem_filter.mp hSmem).2
    let H := finsetToSubgroup S hS.one_mem hS.mul_mem hS.inv_mem
    rcases hIS H (isFullyInvariant_finsetToSubgroup hS) with hbot | htop
    · have hcard1 : S.card = 1 := by
        rw [← card_finsetToSubgroup S hS.one_mem hS.mul_mem hS.inv_mem]
        have : Unique H :=
          ⟨⟨1⟩, fun x ↦ Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ x.2))⟩
        exact Fintype.card_unique
      have := hS.one_lt_card
      omega
    · have hcardG : S.card = Fintype.card G := by
        have hSuniv : S = Finset.univ := by
          ext g
          simp only [Finset.mem_univ, iff_true]
          have : g ∈ H := by rw [htop]; trivial
          exact this
        rw [hSuniv, Finset.card_univ]
      have := hS.card_lt
      omega

end FullyInvariantFinset

/-! ### Algorithm 1 (`Decomposition`, `main.tex:1017`) and Theorem 4 (`rem`, `main.tex:1043`) -/

/-- An output component `(L_i, G_i)` produced by Algorithm 1 (`Decomposition`). -/
structure GCAComponent.{u} (ρ : ℕ) where
  /-- The finite alphabet group `G_i`. -/
  carrier : Type u
  /-- Group instance on `G_i`. -/
  [groupInst : Group carrier]
  /-- Fintype instance on `G_i`. -/
  [fintypeInst : Fintype carrier]
  /-- DecidableEq instance on `G_i`. -/
  [decEqInst : DecidableEq carrier]
  /-- LinearOrder instance on `G_i`. -/
  [linOrdInst : LinearOrder carrier]
  /-- The local GCA on `G_i` with radius `ρ`. -/
  localGCA : LocalGCA carrier ρ

instance instGroupGCAComponent.{u} {ρ : ℕ} (c : GCAComponent.{u} ρ) : Group c.carrier :=
  c.groupInst

instance instFintypeGCAComponent.{u} {ρ : ℕ} (c : GCAComponent.{u} ρ) : Fintype c.carrier :=
  c.fintypeInst

instance instDecidableEqGCAComponent.{u} {ρ : ℕ} (c : GCAComponent.{u} ρ) :
    DecidableEq c.carrier :=
  c.decEqInst

instance instLinearOrderGCAComponent.{u} {ρ : ℕ} (c : GCAComponent.{u} ρ) :
    LinearOrder c.carrier :=
  c.linOrdInst

/-- **Algorithm 1 (`Decomposition`, `main.tex:1017-1032`)**: computable recursive decomposition of a
local GCA `(L, G)` into a list of local GCAs on invariantly simple groups by splitting along a
proper nontrivial fully invariant subgroup `H` into `(L̃, G / H)` and `(L̄, H)`. -/
def decomposition.{u} {G : Type u} [Group G] [Fintype G] [DecidableEq G] [LinearOrder G]
    {ρ : ℕ} (L : LocalGCA G ρ) : List (GCAComponent.{u} ρ) :=
  let FIs := properFullyInvariantFinsets G
  if h : FIs.Nonempty then
    let S : Finset G := ofColex ((FIs.image toColex).min' (h.image toColex))
    have hSmem : S ∈ FIs := by
      have hmin := Finset.min'_mem (FIs.image toColex) (h.image toColex)
      rcases Finset.mem_image.mp hmin with ⟨T, hT, hTeq⟩
      have hST : S = T := by
        dsimp only [S]
        rw [← hTeq]
        exact Equiv.symm_apply_apply toColex T
      rwa [hST]
    have hS : IsProperFullyInvariantFinset S := (Finset.mem_filter.mp hSmem).2
    let H := finsetToSubgroup S hS.one_mem hS.mul_mem hS.inv_mem
    have hnorm : H.Normal := normal_finsetToSubgroup hS
    have hinv : L.toGCA.PreservesSubgroup H :=
      L.toGCA.preservesSubgroup_of_isFullyInvariant (isFullyInvariant_finsetToSubgroup hS)
    have hcardH : Fintype.card H = S.card := card_finsetToSubgroup S _ _ _
    have hcardH_lt : Fintype.card H < Fintype.card G := by rw [hcardH]; exact hS.card_lt
    have hcardQ_lt : Fintype.card (CosetGroup H) < Fintype.card G := by
      have hmul := card_cosetGroup_mul H
      have hH_gt1 : 1 < Fintype.card H := by rw [hcardH]; exact hS.one_lt_card
      have hQ_pos : 0 < Fintype.card (CosetGroup H) := Fintype.card_pos_iff.mpr ⟨1⟩
      nlinarith
    decomposition (L.quotientCoset H hinv) ++ decomposition (L.restrict H hinv)
  else
    [⟨G, L⟩]
termination_by Fintype.card G

/-- Auxiliary induction lemma proving all three properties of **Theorem 4** (`rem`, `main.tex:1043`)
simultaneously by strong induction on `Fintype.card G`. -/
private theorem decomposition_spec_aux.{u} :
    ∀ (N : ℕ) {G : Type u} [Group G] [Fintype G] [DecidableEq G] [LinearOrder G],
      Fintype.card G = N → ∀ {ρ : ℕ} (L : LocalGCA G ρ),
        (∀ comp ∈ decomposition L, IsInvariantlySimple comp.carrier) ∧
        (Function.Injective L.toGCA ↔
          ∀ comp ∈ decomposition L, Function.Injective comp.localGCA.toGCA) ∧
        (L.toGCA.IsExpansive ↔
          ∀ comp ∈ decomposition L, comp.localGCA.toGCA.IsExpansive) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro G _ _ _ _ hcard ρ L
    rw [decomposition]
    dsimp only
    split_ifs with h
    · set FIs := properFullyInvariantFinsets G
      set S : Finset G := ofColex ((FIs.image toColex).min' (h.image toColex))
      have hSmem : S ∈ FIs := by
        have hmin := Finset.min'_mem (FIs.image toColex) (h.image toColex)
        rcases Finset.mem_image.mp hmin with ⟨T, hT, hTeq⟩
        have hST : S = T := by
          dsimp only [S]
          rw [← hTeq]
          exact Equiv.symm_apply_apply toColex T
        rwa [hST]
      have hS : IsProperFullyInvariantFinset S := (Finset.mem_filter.mp hSmem).2
      let H := finsetToSubgroup S hS.one_mem hS.mul_mem hS.inv_mem
      have hnorm : H.Normal := normal_finsetToSubgroup hS
      have hinv : L.toGCA.PreservesSubgroup H :=
        L.toGCA.preservesSubgroup_of_isFullyInvariant (isFullyInvariant_finsetToSubgroup hS)
      have hcardH : Fintype.card H = S.card := card_finsetToSubgroup S _ _ _
      have hcardH_lt : Fintype.card H < N := by rw [← hcard, hcardH]; exact hS.card_lt
      have hcardQ_lt : Fintype.card (CosetGroup H) < N := by
        rw [← hcard]
        have hmul := card_cosetGroup_mul H
        have hH_gt1 : 1 < Fintype.card H := by rw [hcardH]; exact hS.one_lt_card
        have hQ_pos : 0 < Fintype.card (CosetGroup H) := Fintype.card_pos_iff.mpr ⟨1⟩
        nlinarith
      have ihQ := ih (Fintype.card (CosetGroup H)) hcardQ_lt rfl (L.quotientCoset H hinv)
      have ihH := ih (Fintype.card H) hcardH_lt rfl (L.restrict H hinv)
      have hQ_inj :
          Function.Injective (L.quotientCoset H hinv).toGCA ↔
            Function.Injective (L.toGCA.quotient H hinv) := by
        rw [LocalGCA.quotientCoset_toGCA, GCA.mapEquiv_injective_iff]
      have hQ_exp :
          (L.quotientCoset H hinv).toGCA.IsExpansive ↔
            (L.toGCA.quotient H hinv).IsExpansive := by
        rw [LocalGCA.quotientCoset_toGCA, GCA.isExpansive_mapEquiv]
      have hH_toGCA : (L.restrict H hinv).toGCA = L.toGCA.restrict H hinv :=
        L.restrict_toGCA H hinv
      refine ⟨?_, ?_, ?_⟩
      · intro comp hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · exact ihQ.1 comp h1
        · exact ihH.1 comp h2
      · rw [L.toGCA.injective_iff_restrict_and_quotient H hinv, ← hH_toGCA, ← hQ_inj,
          ihQ.2.1, ihH.2.1]
        constructor
        · rintro ⟨h1, h2⟩ comp hmem
          rcases List.mem_append.mp hmem with hq | hr
          · exact h2 comp hq
          · exact h1 comp hr
        · intro hall
          exact ⟨fun comp hr ↦ hall comp (List.mem_append_right _ hr),
            fun comp hq ↦ hall comp (List.mem_append_left _ hq)⟩
      · constructor
        · intro hexp comp hmem
          have hinj : Function.Injective L.toGCA := (L.toGCA.isExpansive_iff.mp hexp).1.1
          have hboth := (L.toGCA.isExpansive_iff_restrict_and_quotient hinj H hinv).mp hexp
          rcases List.mem_append.mp hmem with hq | hr
          · exact ihQ.2.2.mp (hQ_exp.mpr hboth.2) comp hq
          · exact ihH.2.2.mp (by rw [hH_toGCA]; exact hboth.1) comp hr
        · intro hall
          have hQ_e : (L.toGCA.quotient H hinv).IsExpansive :=
            hQ_exp.mp (ihQ.2.2.mpr fun comp hq ↦ hall comp (List.mem_append_left _ hq))
          have hH_e : (L.toGCA.restrict H hinv).IsExpansive := by
            rw [← hH_toGCA]
            exact ihH.2.2.mpr fun comp hr ↦ hall comp (List.mem_append_right _ hr)
          have hQ_i : Function.Injective (L.toGCA.quotient H hinv) :=
            ((L.toGCA.quotient H hinv).isExpansive_iff.mp hQ_e).1.1
          have hH_i : Function.Injective (L.toGCA.restrict H hinv) :=
            ((L.toGCA.restrict H hinv).isExpansive_iff.mp hH_e).1.1
          have hinj : Function.Injective L.toGCA :=
            (L.toGCA.injective_iff_restrict_and_quotient H hinv).mpr ⟨hH_i, hQ_i⟩
          exact (L.toGCA.isExpansive_iff_restrict_and_quotient hinj H hinv).mpr ⟨hH_e, hQ_e⟩
    · have hempty : properFullyInvariantFinsets G = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      have hIS : IsInvariantlySimple G := properFullyInvariantFinsets_eq_empty_iff.mp hempty
      refine ⟨?_, ?_, ?_⟩
      · intro comp hmem
        rw [List.mem_singleton] at hmem
        subst hmem
        exact hIS
      · simp
      · simp

/-- Every component returned by `decomposition L` is defined on an invariantly simple group
(`main.tex:1035`). -/
theorem decomposition_invariantlySimple.{u} {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    [LinearOrder G] {ρ : ℕ} (L : LocalGCA G ρ) :
    ∀ comp ∈ decomposition L, IsInvariantlySimple comp.carrier :=
  (decomposition_spec_aux (Fintype.card G) rfl L).1

/-- `L.toGCA` is injective if and only if every component returned by `decomposition L` is
injective (`main.tex:1035`). -/
theorem decomposition_injective_iff.{u} {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    [LinearOrder G] {ρ : ℕ} (L : LocalGCA G ρ) :
    Function.Injective L.toGCA ↔
      ∀ comp ∈ decomposition L, Function.Injective comp.localGCA.toGCA :=
  (decomposition_spec_aux (Fintype.card G) rfl L).2.1

/-- **Theorem 4** (`main.tex:1043-1051`, `rem`): a local GCA `L` on a finite group `G` is expansive
if and only if every component in `decomposition L` is expansive. -/
theorem decomposition_isExpansive_iff.{u} {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    [LinearOrder G] {ρ : ℕ} (L : LocalGCA G ρ) :
    L.toGCA.IsExpansive ↔
      ∀ comp ∈ decomposition L, comp.localGCA.toGCA.IsExpansive :=
  (decomposition_spec_aux (Fintype.card G) rfl L).2.2

/-! ### Theorem 6 (`espimplicatrans`, `main.tex:1096`) and Remark 2 (`main.tex:1120`) -/

private theorem isTopologicallyMixing_of_isExpansive_aux.{u} :
    ∀ (N : ℕ) {G : Type u} [Group G] [Finite G], Nat.card G = N →
      ∀ (F : GCA G), F.IsExpansive → F.IsTopologicallyMixing := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro G _ _ hcard F hexp
    classical
    by_cases h1 : N ≤ 1
    · have hsub : Subsingleton G := by
        have hpos : 0 < Nat.card G := Nat.card_pos
        have hcard1 : Nat.card G = 1 := by omega
        exact (Nat.card_eq_one_iff_unique.mp hcard1).1
      rw [F.isTopologicallyMixing_iff_cylinders]
      intro R u v
      exact ⟨0, fun _ _ ↦ ⟨1, fun j _ ↦ Subsingleton.elim _ _, fun j _ ↦ Subsingleton.elim _ _⟩⟩
    · have hnt : Nontrivial G := by
        have hgt : 1 < Nat.card G := by omega
        exact Finite.one_lt_card_iff_nontrivial.mp hgt
      by_cases hIS : IsInvariantlySimple G
      · by_cases hab : ∀ a b : G, a * b = b * a
        · let _ : CommGroup G := { mul_comm := hab }
          obtain ⟨p, hp, m, _, ⟨e⟩⟩ := invariantlySimple_commGroup_equiv_zmod_pi hIS
          have hexp' : (F.mapEquiv e).IsExpansive := (F.isExpansive_mapEquiv e).mpr hexp
          have hmix' : (F.mapEquiv e).IsTopologicallyMixing :=
            isTopologicallyMixing_of_isExpansive_zmod_pi (F.mapEquiv e) hexp'
          exact (F.isTopologicallyMixing_mapEquiv e).mp hmix'
        · obtain ⟨S, _, hS_fin, hS_simple, m, _, ⟨e⟩⟩ := invariantlySimple_equiv_pi_simple hIS
          have hS_nonab : ¬ ∀ a b : S, a * b = b * a := by
            intro hScomm
            apply hab
            intro a b
            apply e.injective
            rw [map_mul, map_mul]
            ext i
            exact hScomm (e a i) (e b i)
          have hexp' : (F.mapEquiv e).IsExpansive := (F.isExpansive_mapEquiv e).mpr hexp
          have hmix' : (F.mapEquiv e).IsTopologicallyMixing :=
            isTopologicallyMixing_of_isExpansive_nonabelian_simple_prod hS_simple hS_nonab
              (F.mapEquiv e) hexp'
          exact (F.isTopologicallyMixing_mapEquiv e).mp hmix'
      · rw [isInvariantlySimple_iff] at hIS
        push Not at hIS
        obtain ⟨H, hH_fi, hH_bot, hH_top⟩ := hIS
        have hH_norm : H.Normal := hH_fi.normal
        have hinv : F.PreservesSubgroup H := F.preservesSubgroup_of_isFullyInvariant hH_fi
        have hinj : Function.Injective F := (F.isExpansive_iff.mp hexp).1.1
        have hboth := (F.isExpansive_iff_restrict_and_quotient hinj H hinv).mp hexp
        have : Finite (G ⧸ H) :=
          Finite.of_surjective QuotientGroup.mk QuotientGroup.mk_surjective
        have hL := Subgroup.card_eq_card_quotient_mul_card_subgroup H
        have hH_gt1 : 1 < Nat.card H := by
          have hex_g : ∃ g ∈ H, g ≠ 1 := by
            by_contra hall; push Not at hall
            exact hH_bot (eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr (hall g hg))
          obtain ⟨g, hgH, hg1⟩ := hex_g
          have : Nontrivial H := ⟨⟨⟨g, hgH⟩, 1, fun h ↦ hg1 (congrArg Subtype.val h)⟩⟩
          exact Finite.one_lt_card
        have hQ_gt1 : 1 < Nat.card (G ⧸ H) := by
          have hex_g : ∃ g : G, g ∉ H := by
            by_contra hall; push Not at hall
            exact hH_top (eq_top_iff.mpr fun g _ ↦ hall g)
          obtain ⟨g, hgH⟩ := hex_g
          have : Nontrivial (G ⧸ H) :=
            ⟨⟨QuotientGroup.mk g, 1, fun h ↦ hgH (by simpa using QuotientGroup.eq.mp h)⟩⟩
          exact Finite.one_lt_card
        have hH_lt : Nat.card H < N := by nlinarith
        have hQ_lt : Nat.card (G ⧸ H) < N := by nlinarith
        have hmix_H := ih (Nat.card H) hH_lt rfl (F.restrict H hinv) hboth.1
        have hmix_Q := ih (Nat.card (G ⧸ H)) hQ_lt rfl (F.quotient H hinv) hboth.2
        exact F.isTopologicallyMixing_of_restrict_and_quotient H hinv hmix_H hmix_Q

/-- **Remark 2** (`main.tex:1120-1122`): every expansive GCA on a finite group is topologically
mixing. -/
theorem GCA.isTopologicallyMixing_of_isExpansive {G : Type*} [Group G] [Finite G]
    (F : GCA G) (hexp : F.IsExpansive) : F.IsTopologicallyMixing :=
  isTopologicallyMixing_of_isExpansive_aux (Nat.card G) rfl F hexp

/-- **Theorem 6** (`main.tex:1096-1116`, `espimplicatrans`): every expansive GCA on a finite group
is topologically transitive. -/
theorem GCA.isTopologicallyTransitive_of_isExpansive {G : Type*} [Group G] [Finite G]
    (F : GCA G) (hexp : F.IsExpansive) : F.IsTopologicallyTransitive :=
  (F.isTopologicallyMixing_of_isExpansive hexp).isTopologicallyTransitive

end Papers.arxiv_2510_14568
