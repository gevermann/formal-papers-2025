module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leo Margolis, Taro Sakurai, "Where
   isomorphisms of group algebras fail to lift", arXiv:2508.14169,
   https://arxiv.org/abs/2508.14169v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.Algebra.MonoidAlgebra.Augmentation

import Mathlib.Tactic.Group
import TauCeti.Algebra.MonoidAlgebra.CharacterTwist

/-!
# Relative Augmentation Ideals, Scalar Reduction, and Dimension Subgroups

This module develops the preparatory algebraic theory of augmentation ideals, relative augmentation
ideals, residue quotient modules, scalar-extension and character-twisted normalization of
group-algebra isomorphisms, and dimension subgroups with lower central series containment, all
proved under standard Lean axioms.

## Main declarations

* **Augmentation and relative augmentation ideals**: `augIdeal`, `relAugIdeal`,
  `relAugIdeal_eq_sup`, `disjoint_map_algebraLinearMap_augIdeal`, `idealZPow`, `mul_le_idealZPow`,
  `piHat`, `sub_algebraMap_augmentation_eq_sum`, `ker_piHat_eq_map`, `ker_piHat_eq`,
  `map_relAugIdeal_piHat`, `map_relAugIdeal_le`, `map_relAugIdeal_pow_le`.
* **Residue quotient modules and scalar reduction**: `augSquareQuot`, `mkAugSquareQuot`,
  `augSquareClass`, `span_augSquareClass_of_closure_eq_top`, `idealStepQuot`, `mkIdealStepQuot`,
  `algEquivOfRingHom`, `nonempty_algEquiv_of_ringHom`, `exists_augmentation_preserving_algEquiv`,
  `augIdeal_inf_comap_augIdeal_sq`, `relAugIdeal_stepQuot_one_linearEquiv`.
* **Dimension subgroups**: `dimSubgroup`, `dimSubgroup_antitone`,
  `lowerCentralSeries_le_dimSubgroup`.

## Source correspondence

* `mod4.tex` (`arXiv:2508.14169v1`):
  * Lines 269–283: `augIdeal`, `relAugIdeal`, `relAugIdeal_eq_sup`, `piHat`, `ker_piHat_eq`.
  * `\label{lem:reduce}` (lines 287–308): `algEquivOfRingHom`, `nonempty_algEquiv_of_ringHom`.
  * Normalized isomorphism twist (line 985): `exists_augmentation_preserving_algEquiv`.
  * `\label{lem:kernel}` (lines 310–345): `augIdeal_inf_comap_augIdeal_sq`.
  * `\label{prop:RelAug}` (lines 347–374): `relAugIdeal_stepQuot_one_linearEquiv`.
  * `\label{lem:DimensionSubgroupsAndGamma}` (lines 403–424): `dimSubgroup`,
    `lowerCentralSeries_le_dimSubgroup`.

## Formalization Notes

None.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2508_14169

/-! ### 1. Augmentation and Relative Augmentation Ideals -/

section AugmentationIdeals

private lemma map_mem_pow_of_map_mem {A B : Type*} [Semiring A] [Semiring B] (φ : A →+* B)
    {I : Ideal A} {J : Ideal B} (hIJ : ∀ x ∈ I, φ x ∈ J) :
    ∀ (k : ℕ) {x : A}, x ∈ I ^ k → φ x ∈ J ^ k
  | 0, _, _ => by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | k + 1, _, hx =>
    Submodule.mul_induction_on hx
      (fun a ha b hb ↦ by
        rw [map_mul, Submodule.pow_succ]
        exact Submodule.mul_mem_mul (map_mem_pow_of_map_mem φ hIJ k ha) (hIJ b hb))
      (fun _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)

private lemma ideal_mul_mono {A : Type*} [Semiring A] {I₁ I₂ J₁ J₂ : Ideal A}
    (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) : I₁ * J₁ ≤ I₂ * J₂ :=
  Submodule.mul_le.mpr fun _ ha _ hb ↦ Submodule.mul_mem_mul (hI ha) (hJ hb)

private lemma ideal_pow_mono {A : Type*} [Semiring A] {I J : Ideal A} (h : I ≤ J) :
    ∀ k : ℕ, I ^ k ≤ J ^ k
  | 0 => le_rfl
  | k + 1 => ideal_mul_mono (ideal_pow_mono h k) h

private lemma ideal_pow_antitone {A : Type*} [Semiring A] (I : Ideal A) :
    Antitone fun k : ℕ ↦ I ^ k :=
  antitone_nat_of_succ_le fun k ↦ by
    cases k with
    | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact le_top
    | succ m => rw [I.pow_succ' m.succ_ne_zero]; exact Submodule.smul_le_right

private lemma mem_of_mem_pow_one {A : Type*} [Semiring A] {I : Ideal A} {x : A}
    (hx : x ∈ I ^ 1) : x ∈ I := (Submodule.pow_one I) ▸ hx

private lemma mem_pow_one_of_mem {A : Type*} [Semiring A] {I : Ideal A} {x : A}
    (hx : x ∈ I) : x ∈ I ^ 1 := (Submodule.pow_one I).symm ▸ hx

private lemma mem_of_restrict_pow_one {S A : Type*} [CommRing S] [Ring A] [Algebra S A]
    {I : Ideal A} {x : A} (hx : x ∈ (I ^ 1).restrictScalars S) : x ∈ I :=
  mem_of_mem_pow_one ((Submodule.restrictScalars_mem S (I ^ 1) x).mp hx)

private lemma mem_restrict_pow_one {S A : Type*} [CommRing S] [Ring A] [Algebra S A]
    {I : Ideal A} {x : A} (hx : x ∈ I) : x ∈ (I ^ 1).restrictScalars S :=
  (Submodule.restrictScalars_mem S (I ^ 1) x).mpr (mem_pow_one_of_mem hx)

/-- The augmentation ideal $\Delta(SG)$ of $S[G]$, kernel of $\varepsilon_{SG} : S[G] \to S$. -/
noncomputable def augIdeal (S G : Type*) [CommRing S] [Group G] : Ideal (MonoidAlgebra S G) :=
  RingHom.ker (MonoidAlgebra.augmentation S G)

theorem augIdeal_def (S G : Type*) [CommRing S] [Group G] :
    augIdeal S G = RingHom.ker (MonoidAlgebra.augmentation S G) := by rfl

variable {S : Type*} [CommRing S]

@[simp, grind =]
theorem mem_augIdeal_iff {G : Type*} [Group G] {x : MonoidAlgebra S G} :
    x ∈ augIdeal S G ↔ MonoidAlgebra.augmentation S G x = 0 :=
  RingHom.mem_ker

theorem single_sub_one_mem_augIdeal {G : Type*} [Group G] (g : G) :
    MonoidAlgebra.single g (1 : S) - 1 ∈ augIdeal S G := by
  rw [mem_augIdeal_iff, map_sub, map_one, MonoidAlgebra.augmentation_single, sub_self]

private lemma augmentation_algebraMap {G : Type*} [Group G] (s : S) :
    MonoidAlgebra.augmentation S G (algebraMap S (MonoidAlgebra S G) s) = s := by
  change MonoidAlgebra.augmentation S G (MonoidAlgebra.single 1 s) = s
  exact MonoidAlgebra.augmentation_single S 1 s

/-- The relative augmentation ideal
$\Delta(SG : \mathfrak{n}) = \varepsilon_{SG}^{-1}(\mathfrak{n})$ for $\mathfrak{n} \subseteq S$. -/
noncomputable def relAugIdeal (G : Type*) [Group G] (𝔫 : Ideal S) : Ideal (MonoidAlgebra S G) :=
  𝔫.comap (MonoidAlgebra.augmentation S G)

theorem relAugIdeal_def (G : Type*) [Group G] (𝔫 : Ideal S) :
    relAugIdeal G 𝔫 = 𝔫.comap (MonoidAlgebra.augmentation S G) := by rfl

@[simp, grind =]
theorem mem_relAugIdeal_iff {G : Type*} [Group G] {𝔫 : Ideal S} {x : MonoidAlgebra S G} :
    x ∈ relAugIdeal G 𝔫 ↔ MonoidAlgebra.augmentation S G x ∈ 𝔫 :=
  Iff.rfl

@[simp]
theorem relAugIdeal_bot (G : Type*) [Group G] : relAugIdeal G (⊥ : Ideal S) = augIdeal S G := by rfl

/-- $\Delta(SG) \le \Delta(SG : \mathfrak{n})$ for every ideal $\mathfrak{n} \subseteq S$. -/
theorem augIdeal_le_relAugIdeal (G : Type*) [Group G] (𝔫 : Ideal S) :
    augIdeal S G ≤ relAugIdeal G 𝔫 := fun _ hx ↦ by
  rw [mem_relAugIdeal_iff, mem_augIdeal_iff.mp hx]; exact 𝔫.zero_mem

/-- Scalar elements in $\mathfrak{n}$ embed into $\Delta(SG : \mathfrak{n})$. -/
theorem algebraMap_mem_relAugIdeal {G : Type*} [Group G] {𝔫 : Ideal S} {s : S} (hs : s ∈ 𝔫) :
    algebraMap S (MonoidAlgebra S G) s ∈ relAugIdeal G 𝔫 := by
  rwa [mem_relAugIdeal_iff, augmentation_algebraMap]

theorem algebraMap_mem_relAugIdeal_iff {G : Type*} [Group G] {𝔫 : Ideal S} {s : S} :
    algebraMap S (MonoidAlgebra S G) s ∈ relAugIdeal G 𝔫 ↔ s ∈ 𝔫 := by
  rw [mem_relAugIdeal_iff, augmentation_algebraMap]

/-- Direct-sum join $\Delta(SG : \mathfrak{n}) = \mathfrak{n} \oplus \Delta(SG)$ over $S$. -/
theorem relAugIdeal_eq_sup (G : Type*) [Group G] (𝔫 : Ideal S) :
    (relAugIdeal G 𝔫).restrictScalars S =
      Submodule.map (Algebra.linearMap S (MonoidAlgebra S G)) 𝔫 ⊔
        (augIdeal S G).restrictScalars S := by
  apply le_antisymm
  · intro x hx
    rw [Submodule.restrictScalars_mem, mem_relAugIdeal_iff] at hx
    let s := MonoidAlgebra.augmentation S G x
    have h2 : x - algebraMap S (MonoidAlgebra S G) s ∈ (augIdeal S G).restrictScalars S := by
      rw [Submodule.restrictScalars_mem, mem_augIdeal_iff, map_sub, augmentation_algebraMap,
        sub_self]
    have h1 : algebraMap S (MonoidAlgebra S G) s ∈
        Submodule.map (Algebra.linearMap S (MonoidAlgebra S G)) 𝔫 :=
      ⟨s, hx, Algebra.linearMap_apply S (MonoidAlgebra S G) s⟩
    simpa only [add_sub_cancel] using Submodule.add_mem_sup h1 h2
  · refine sup_le ?_ (fun _ hx ↦ augIdeal_le_relAugIdeal G 𝔫 hx)
    rintro _ ⟨s, hs, rfl⟩; exact algebraMap_mem_relAugIdeal hs

/-- Disjointness of $\mathfrak{n}$ and $\Delta(SG)$ inside $S[G]$. -/
theorem disjoint_map_algebraLinearMap_augIdeal (G : Type*) [Group G] (𝔫 : Ideal S) :
    Disjoint (Submodule.map (Algebra.linearMap S (MonoidAlgebra S G)) 𝔫)
      ((augIdeal S G).restrictScalars S) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨s, _, rfl⟩ hx
  rw [Submodule.restrictScalars_mem, mem_augIdeal_iff] at hx
  have hs0 : s = 0 := by simpa [Algebra.linearMap_apply, augmentation_algebraMap] using hx
  simp [hs0]

/-- Integer powers $\mathfrak{n}^j$ ($j \in \mathbb{Z}$), equal to $\top = S$ for $j \le 0$. -/
def idealZPow (𝔫 : Ideal S) (j : ℤ) : Ideal S :=
  if j ≤ 0 then ⊤ else 𝔫 ^ j.natAbs

theorem idealZPow_def (𝔫 : Ideal S) (j : ℤ) :
    idealZPow 𝔫 j = if j ≤ 0 then ⊤ else 𝔫 ^ j.natAbs := by rfl

@[simp, grind =]
theorem idealZPow_of_nonpos (𝔫 : Ideal S) {j : ℤ} (hj : j ≤ 0) : idealZPow 𝔫 j = ⊤ := by
  rw [idealZPow_def]; split_ifs; rfl

@[simp, grind =]
theorem idealZPow_natCast (𝔫 : Ideal S) (k : ℕ) : idealZPow 𝔫 (k : ℤ) = 𝔫 ^ k := by
  rw [idealZPow_def]; split_ifs with hk
  · obtain rfl : k = 0 := by omega
    rw [pow_zero, Ideal.one_eq_top]
  · simp

theorem idealZPow_antitone (𝔫 : Ideal S) : Antitone (idealZPow 𝔫) := fun a b hab ↦ by
  rw [idealZPow_def, idealZPow_def]; split_ifs with hb ha ha
  · exact le_rfl
  · omega
  · exact le_top
  · exact Ideal.pow_le_pow_right (by omega)

/-- Submultiplicativity $\mathfrak{n}^a \cdot \mathfrak{n}^b \le \mathfrak{n}^{a + b}$ for all
$a, b \in \mathbb{Z}$. -/
theorem mul_le_idealZPow (𝔫 : Ideal S) (a b : ℤ) :
    idealZPow 𝔫 a * idealZPow 𝔫 b ≤ idealZPow 𝔫 (a + b) := by
  by_cases hab : a + b ≤ 0
  · rw [idealZPow_of_nonpos 𝔫 hab]; exact le_top
  · by_cases ha : a ≤ 0
    · exact Ideal.mul_le_right.trans (idealZPow_antitone 𝔫 (show a + b ≤ b by omega))
    · by_cases hb : b ≤ 0
      · exact Ideal.mul_le_left.trans (idealZPow_antitone 𝔫 (show a + b ≤ a by omega))
      · rw [idealZPow_def, idealZPow_def, idealZPow_def]; split_ifs
        rw [← pow_add, show a.natAbs + b.natAbs = (a + b).natAbs by omega]

/-- Coefficient reduction homomorphism $\hat\pi : S[G] \to (S/\mathfrak{n})[G]$. -/
noncomputable def piHat (G : Type*) [Group G] (𝔫 : Ideal S) :
    MonoidAlgebra S G →+* MonoidAlgebra (S ⧸ 𝔫) G :=
  MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk 𝔫)

theorem piHat_def (G : Type*) [Group G] (𝔫 : Ideal S) :
    piHat G 𝔫 = MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk 𝔫) := by rfl

@[simp, grind =]
theorem piHat_single {G : Type*} [Group G] (𝔫 : Ideal S) (g : G) (s : S) :
    piHat G 𝔫 (MonoidAlgebra.single g s) = MonoidAlgebra.single g (Ideal.Quotient.mk 𝔫 s) :=
  MonoidAlgebra.mapRingHom_single (Ideal.Quotient.mk 𝔫) g s

@[simp]
theorem coeff_piHat {G : Type*} [Group G] (𝔫 : Ideal S) (x : MonoidAlgebra S G) (g : G) :
    (piHat G 𝔫 x).coeff g = Ideal.Quotient.mk 𝔫 (x.coeff g) :=
  MonoidAlgebra.coeff_mapRingHom (Ideal.Quotient.mk 𝔫) x g

theorem piHat_surjective (G : Type*) [Group G] (𝔫 : Ideal S) : Function.Surjective (piHat G 𝔫) :=
  MonoidAlgebra.map_surjective (Ideal.Quotient.mk 𝔫).toAddMonoidHom Ideal.Quotient.mk_surjective

@[simp]
theorem augmentation_piHat {G : Type*} [Group G] (𝔫 : Ideal S) (x : MonoidAlgebra S G) :
    MonoidAlgebra.augmentation (S ⧸ 𝔫) G (piHat G 𝔫 x) =
      Ideal.Quotient.mk 𝔫 (MonoidAlgebra.augmentation S G x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp [hx, hy]
  | single _ _ => simp

/-- Expansion of $x - \varepsilon_{SG}(x)$ in the standard augmentation-ideal basis $g - 1$. -/
theorem sub_algebraMap_augmentation_eq_sum {G : Type*} [Group G] (x : MonoidAlgebra S G) :
    x - algebraMap S (MonoidAlgebra S G) (MonoidAlgebra.augmentation S G x) =
      x.coeff.sum fun g c ↦
        algebraMap S (MonoidAlgebra S G) c * (MonoidAlgebra.single g (1 : S) - 1) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [MonoidAlgebra.coeff_add]
    have hsum : (x.coeff + y.coeff).sum
        (fun g c ↦ algebraMap S (MonoidAlgebra S G) c * (MonoidAlgebra.single g 1 - 1)) =
          x.coeff.sum
              (fun g c ↦ algebraMap S (MonoidAlgebra S G) c * (MonoidAlgebra.single g 1 - 1)) +
            y.coeff.sum
              (fun g c ↦ algebraMap S (MonoidAlgebra S G) c * (MonoidAlgebra.single g 1 - 1)) :=
      Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [map_add, add_mul])
    rw [hsum, ← hx, ← hy, map_add, map_add]; abel
  | single g s =>
    rw [MonoidAlgebra.augmentation_single, MonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by simp)]
    change MonoidAlgebra.single g s - MonoidAlgebra.single 1 s =
      MonoidAlgebra.single 1 s * (MonoidAlgebra.single g 1 - MonoidAlgebra.single 1 1)
    rw [mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
      one_mul, mul_one]

/-- Ideal equality $\ker \hat\pi = \mathfrak{n} \cdot S[G]$. -/
theorem ker_piHat_eq_map (G : Type*) [Group G] (𝔫 : Ideal S) :
    RingHom.ker (piHat G 𝔫) = Ideal.map (algebraMap S (MonoidAlgebra S G)) 𝔫 := by
  apply le_antisymm
  · intro x hx
    have hcoeff : ∀ g : G, x.coeff g ∈ 𝔫 := fun g ↦
      Ideal.Quotient.eq_zero_iff_mem.mp <| by
        simpa [coeff_piHat] using congrArg (fun z ↦ z.coeff g) (RingHom.mem_ker.mp hx)
    rw [← MonoidAlgebra.sum_coeff_single x]
    refine sum_mem fun g _ ↦ ?_
    have hmul := Ideal.mul_mem_left _ (MonoidAlgebra.single g (1 : S))
      (Ideal.mem_map_of_mem (algebraMap S (MonoidAlgebra S G)) (hcoeff g))
    change MonoidAlgebra.single g 1 * MonoidAlgebra.single 1 (x.coeff g) ∈ _ at hmul
    simpa using hmul
  · rw [Ideal.map_le_iff_le_comap]; intro s hs
    change piHat G 𝔫 (MonoidAlgebra.single 1 s) = 0
    rw [piHat_single, Ideal.Quotient.eq_zero_iff_mem.mpr hs, MonoidAlgebra.single_zero]

private lemma ker_piHat_inf_augIdeal_le (G : Type*) [Group G] (𝔫 : Ideal S) :
    RingHom.ker (piHat G 𝔫) ⊓ augIdeal S G ≤
      Ideal.map (algebraMap S (MonoidAlgebra S G)) 𝔫 * augIdeal S G := by
  rintro x ⟨hxker, hxaug⟩
  have hcoeff : ∀ g : G, x.coeff g ∈ 𝔫 := fun g ↦
    Ideal.Quotient.eq_zero_iff_mem.mp <| by
      simpa [coeff_piHat] using congrArg (fun z ↦ z.coeff g) (RingHom.mem_ker.mp hxker)
  have hdecomp := sub_algebraMap_augmentation_eq_sum x
  rw [mem_augIdeal_iff.mp hxaug, map_zero, sub_zero] at hdecomp
  rw [hdecomp]
  exact sum_mem fun g _ ↦
    Submodule.mul_mem_mul (Ideal.mem_map_of_mem _ (hcoeff g)) (single_sub_one_mem_augIdeal g)

private lemma ker_piHat_mul_le (G : Type*) [Group G] (𝔫 : Ideal S)
    (I : Ideal (MonoidAlgebra S G)) :
    RingHom.ker (piHat G 𝔫) * I ≤ RingHom.ker (piHat G 𝔫) :=
  Submodule.mul_le.mpr fun _ ha _ _ ↦ by
    rw [RingHom.mem_ker, map_mul, RingHom.mem_ker.mp ha, zero_mul]

/-- Decomposition $\ker \hat\pi = \mathfrak{n} \oplus \mathfrak{n}\Delta(SG)$ over $S$. -/
theorem ker_piHat_eq (G : Type*) [Group G] (𝔫 : Ideal S) :
    (RingHom.ker (piHat G 𝔫)).restrictScalars S =
      Submodule.map (Algebra.linearMap S (MonoidAlgebra S G)) 𝔫 ⊔
        (Ideal.map (algebraMap S (MonoidAlgebra S G)) 𝔫 * augIdeal S G).restrictScalars S := by
  apply le_antisymm
  · intro x hx
    rw [Submodule.restrictScalars_mem] at hx
    let s := MonoidAlgebra.augmentation S G x
    have hs : s ∈ 𝔫 := Ideal.Quotient.eq_zero_iff_mem.mp <| by
      rw [← augmentation_piHat, RingHom.mem_ker.mp hx, map_zero]
    have h2 : x - algebraMap S (MonoidAlgebra S G) s ∈
        (Ideal.map (algebraMap S (MonoidAlgebra S G)) 𝔫 * augIdeal S G).restrictScalars S := by
      rw [Submodule.restrictScalars_mem]
      refine ker_piHat_inf_augIdeal_le G 𝔫 ⟨sub_mem hx ?_, ?_⟩
      · rw [ker_piHat_eq_map]; exact Ideal.mem_map_of_mem _ hs
      · change x - algebraMap S (MonoidAlgebra S G) s ∈ augIdeal S G
        rw [mem_augIdeal_iff, map_sub, augmentation_algebraMap, sub_self]
    have h1 : algebraMap S (MonoidAlgebra S G) s ∈
        Submodule.map (Algebra.linearMap S (MonoidAlgebra S G)) 𝔫 :=
      ⟨s, hs, Algebra.linearMap_apply S (MonoidAlgebra S G) s⟩
    simpa only [add_sub_cancel] using Submodule.add_mem_sup h1 h2
  · refine sup_le ?_ (fun _ hx ↦ ?_)
    · rintro _ ⟨s, hs, rfl⟩
      rw [Submodule.restrictScalars_mem, ker_piHat_eq_map]; exact Ideal.mem_map_of_mem _ hs
    · rw [Submodule.restrictScalars_mem, ← ker_piHat_eq_map G 𝔫] at hx
      exact ker_piHat_mul_le G 𝔫 (augIdeal S G) hx

/-- Disjointness of $\mathfrak{n}$ and $\mathfrak{n}\Delta(SG)$ inside $S[G]$. -/
theorem disjoint_map_algebraLinearMap_mul_augIdeal (G : Type*) [Group G] (𝔫 : Ideal S) :
    Disjoint (Submodule.map (Algebra.linearMap S (MonoidAlgebra S G)) 𝔫)
      ((Ideal.map (algebraMap S (MonoidAlgebra S G)) 𝔫 * augIdeal S G).restrictScalars S) :=
  (disjoint_map_algebraLinearMap_augIdeal G 𝔫).mono_right fun _ hx ↦
    Submodule.smul_le_right (I := Ideal.map (algebraMap S (MonoidAlgebra S G)) 𝔫)
      (N := augIdeal S G) hx

@[simp]
theorem comap_augIdeal_piHat (G : Type*) [Group G] (𝔫 : Ideal S) :
    (augIdeal (S ⧸ 𝔫) G).comap (piHat G 𝔫) = relAugIdeal G 𝔫 := by
  ext x
  rw [Ideal.mem_comap, mem_augIdeal_iff, augmentation_piHat, Ideal.Quotient.eq_zero_iff_mem,
    mem_relAugIdeal_iff]

/-- Reduction mod $\mathfrak{n}$ maps $\Delta(SG : \mathfrak{n})$ onto
$\Delta((S/\mathfrak{n})G)$. -/
theorem map_relAugIdeal_piHat (G : Type*) [Group G] (𝔫 : Ideal S) :
    Ideal.map (piHat G 𝔫) (relAugIdeal G 𝔫) = augIdeal (S ⧸ 𝔫) G := by
  rw [← comap_augIdeal_piHat G 𝔫]
  exact Ideal.map_comap_of_surjective (piHat G 𝔫) (piHat_surjective G 𝔫) (augIdeal (S ⧸ 𝔫) G)

/-- Setwise image of $\Delta(SG : \mathfrak{n})$ under $\hat\pi$ is $\Delta((S/\mathfrak{n})G)$. -/
theorem image_relAugIdeal_piHat (G : Type*) [Group G] (𝔫 : Ideal S) :
    piHat G 𝔫 '' (relAugIdeal G 𝔫 : Set (MonoidAlgebra S G)) =
      (augIdeal (S ⧸ 𝔫) G : Set (MonoidAlgebra (S ⧸ 𝔫) G)) := by
  rw [← comap_augIdeal_piHat G 𝔫]; exact Set.image_preimage_eq _ (piHat_surjective G 𝔫)

/-- Setwise image of $\Delta(SG)$ under $\hat\pi$ is $\Delta((S/\mathfrak{n})G)$. -/
theorem image_augIdeal_piHat (G : Type*) [Group G] (𝔫 : Ideal S) :
    piHat G 𝔫 '' (augIdeal S G : Set (MonoidAlgebra S G)) =
      (augIdeal (S ⧸ 𝔫) G : Set (MonoidAlgebra (S ⧸ 𝔫) G)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_augIdeal_iff, augmentation_piHat, mem_augIdeal_iff.mp hx, map_zero]
  · intro y hy
    obtain ⟨x, rfl⟩ := piHat_surjective G 𝔫 y
    have hs : MonoidAlgebra.augmentation S G x ∈ 𝔫 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← augmentation_piHat]; exact mem_augIdeal_iff.mp hy
    refine ⟨x - algebraMap S (MonoidAlgebra S G) (MonoidAlgebra.augmentation S G x), ?_,
      ?_⟩
    · rw [SetLike.mem_coe, mem_augIdeal_iff, map_sub, augmentation_algebraMap, sub_self]
    · have hker : algebraMap S (MonoidAlgebra S G) (MonoidAlgebra.augmentation S G x) ∈
          RingHom.ker (piHat G 𝔫) := by rw [ker_piHat_eq_map]; exact Ideal.mem_map_of_mem _ hs
      rw [map_sub, RingHom.mem_ker.mp hker, sub_zero]

variable {G K : Type*} [Group G] [Group K]

private lemma mapDomainAlgHom_surjective {f : G →* K} (hf : Function.Surjective f) :
    Function.Surjective (MonoidAlgebra.mapDomainAlgHom S S f) := fun y ↦ by
  induction y using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ ha hb =>
    obtain ⟨a', rfl⟩ := ha; obtain ⟨b', rfl⟩ := hb; exact ⟨a' + b', map_add _ a' b'⟩
  | single k s => obtain ⟨g, rfl⟩ := hf k; exact ⟨MonoidAlgebra.single g s, by simp⟩

theorem mem_relAugIdeal_mapDomainAlgHom (f : G →* K) (𝔫 : Ideal S) (x : MonoidAlgebra S G) :
    MonoidAlgebra.mapDomainAlgHom S S f x ∈ relAugIdeal K 𝔫 ↔ x ∈ relAugIdeal G 𝔫 := by
  have haug := RingHom.congr_fun (MonoidAlgebra.augmentation_comp_mapDomainRingHom S f) x
  rw [mem_relAugIdeal_iff, mem_relAugIdeal_iff]; exact Iff.of_eq (congrArg (· ∈ 𝔫) haug)

/-- Functoriality of relative augmentation ideals under `MonoidAlgebra.mapDomainAlgHom`. -/
theorem map_relAugIdeal_le (f : G →* K) (𝔫 : Ideal S) :
    Ideal.map (MonoidAlgebra.mapDomainAlgHom S S f).toRingHom (relAugIdeal G 𝔫) ≤
      relAugIdeal K 𝔫 := by
  rw [Ideal.map_le_iff_le_comap]; exact fun x hx ↦ (mem_relAugIdeal_mapDomainAlgHom f 𝔫 x).mpr hx

/-- Setwise surjectivity on $\Delta(SG : \mathfrak{n}) \twoheadrightarrow \Delta(SK : \mathfrak{n})$
for surjective $f : G \twoheadrightarrow K$. -/
theorem image_relAugIdeal_eq_of_surjective {f : G →* K} (hf : Function.Surjective f)
    (𝔫 : Ideal S) :
    MonoidAlgebra.mapDomainAlgHom S S f '' (relAugIdeal G 𝔫 : Set (MonoidAlgebra S G)) =
      (relAugIdeal K 𝔫 : Set (MonoidAlgebra S K)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩; exact (mem_relAugIdeal_mapDomainAlgHom f 𝔫 x).mpr hx
  · intro y hy
    obtain ⟨x, rfl⟩ := mapDomainAlgHom_surjective (S := S) hf y
    exact ⟨x, (mem_relAugIdeal_mapDomainAlgHom f 𝔫 x).mp hy, rfl⟩

/-- Ideal equality for the image of $\Delta(SG : \mathfrak{n})$ under surjective $f$. -/
theorem map_relAugIdeal_eq_of_surjective {f : G →* K} (hf : Function.Surjective f) (𝔫 : Ideal S) :
    Ideal.map (MonoidAlgebra.mapDomainAlgHom S S f).toRingHom (relAugIdeal G 𝔫) =
      relAugIdeal K 𝔫 := by
  apply le_antisymm (map_relAugIdeal_le f 𝔫); intro y hy
  obtain ⟨x, hx, rfl⟩ := (image_relAugIdeal_eq_of_surjective hf 𝔫).symm.subset hy
  exact Ideal.mem_map_of_mem _ hx

/-- Elementwise functoriality of powers $\Delta(SG : \mathfrak{n})^k$ along $f : G \to K$. -/
theorem mem_relAugIdeal_pow_mapDomainAlgHom (f : G →* K) (𝔫 : Ideal S) (k : ℕ)
    {x : MonoidAlgebra S G} (hx : x ∈ relAugIdeal G 𝔫 ^ k) :
    MonoidAlgebra.mapDomainAlgHom S S f x ∈ relAugIdeal K 𝔫 ^ k :=
  map_mem_pow_of_map_mem (MonoidAlgebra.mapDomainAlgHom S S f).toRingHom
    (fun y hy ↦ (mem_relAugIdeal_mapDomainAlgHom f 𝔫 y).mpr hy) k hx

/-- Ideal-level functoriality of powers $\Delta(SG : \mathfrak{n})^k$ along $f : G \to K$. -/
theorem map_relAugIdeal_pow_le (f : G →* K) (𝔫 : Ideal S) (k : ℕ) :
    Ideal.map (MonoidAlgebra.mapDomainAlgHom S S f).toRingHom (relAugIdeal G 𝔫 ^ k) ≤
      relAugIdeal K 𝔫 ^ k := by
  rw [Ideal.map_le_iff_le_comap]; exact fun _ hx ↦ mem_relAugIdeal_pow_mapDomainAlgHom f 𝔫 k hx

/-- Setwise surjectivity on powers $\Delta(SG : \mathfrak{n})^k \twoheadrightarrow
\Delta(SK : \mathfrak{n})^k$ for surjective $f : G \twoheadrightarrow K$. -/
theorem image_relAugIdeal_pow_eq_of_surjective {f : G →* K} (hf : Function.Surjective f)
    (𝔫 : Ideal S) (k : ℕ) :
    MonoidAlgebra.mapDomainAlgHom S S f '' ((relAugIdeal G 𝔫 ^ k : Ideal _) : Set _) =
      ((relAugIdeal K 𝔫 ^ k : Ideal _) : Set _) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩; exact mem_relAugIdeal_pow_mapDomainAlgHom f 𝔫 k hx
  · induction k with
    | zero =>
      intro y _
      obtain ⟨x, rfl⟩ := mapDomainAlgHom_surjective (S := S) hf y
      refine ⟨x, ?_, rfl⟩
      rw [SetLike.mem_coe, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ k ih =>
      intro y hy
      rw [SetLike.mem_coe, Submodule.pow_succ] at hy
      refine Submodule.mul_induction_on hy (fun a ha b hb ↦ ?_) (fun u v hu hv ↦ ?_)
      · obtain ⟨a', ha', rfl⟩ := ih ha
        obtain ⟨b', hb', rfl⟩ := (image_relAugIdeal_eq_of_surjective hf 𝔫).symm.subset hb
        refine ⟨a' * b', ?_, map_mul _ a' b'⟩
        rw [SetLike.mem_coe, Submodule.pow_succ]
        exact Submodule.mul_mem_mul ha' hb'
      · obtain ⟨u', hu', rfl⟩ := hu
        obtain ⟨v', hv', rfl⟩ := hv
        exact ⟨u' + v', add_mem hu' hv', map_add _ u' v'⟩

end AugmentationIdeals

/-! ### 2. Residue Quotient Modules (`augSquareQuot`, `idealStepQuot`) -/

section ResidueQuotients

/-- The $F$-module $\Delta(FG)/\Delta(FG)^2$ for a commutative ring $F$ and group $G$. -/
@[expose]
def augSquareQuot (F G : Type*) [CommRing F] [Group G] : Type _ :=
  (augIdeal F G).restrictScalars F ⧸
    ((augIdeal F G ^ 2).restrictScalars F).comap ((augIdeal F G).restrictScalars F).subtype

theorem augSquareQuot_def (F G : Type*) [CommRing F] [Group G] :
    augSquareQuot F G =
      ((augIdeal F G).restrictScalars F ⧸
        ((augIdeal F G ^ 2).restrictScalars F).comap
          ((augIdeal F G).restrictScalars F).subtype) := by rfl

/-- Additive commutative group structure on $\Delta(FG)/\Delta(FG)^2$. -/
noncomputable instance instAddCommGroupAugSquareQuot (F G : Type*) [CommRing F] [Group G] :
    AddCommGroup (augSquareQuot F G) :=
  Submodule.Quotient.addCommGroup
    (((augIdeal F G ^ 2).restrictScalars F).comap ((augIdeal F G).restrictScalars F).subtype)

/-- $F$-module structure on $\Delta(FG)/\Delta(FG)^2$. -/
noncomputable instance instModuleAugSquareQuot (F G : Type*) [CommRing F] [Group G] :
    Module F (augSquareQuot F G) :=
  Submodule.Quotient.module
    (((augIdeal F G ^ 2).restrictScalars F).comap ((augIdeal F G).restrictScalars F).subtype)

/-- Canonical $F$-linear quotient map $\Delta(FG) \to \Delta(FG)/\Delta(FG)^2$. -/
@[expose]
noncomputable def mkAugSquareQuot (F G : Type*) [CommRing F] [Group G] :
    (augIdeal F G).restrictScalars F →ₗ[F] augSquareQuot F G :=
  Submodule.mkQ
    (((augIdeal F G ^ 2).restrictScalars F).comap ((augIdeal F G).restrictScalars F).subtype)

theorem mkAugSquareQuot_surjective (F G : Type*) [CommRing F] [Group G] :
    Function.Surjective (mkAugSquareQuot F G) :=
  Submodule.mkQ_surjective _

@[simp, grind =]
theorem mkAugSquareQuot_eq_zero_iff {F G : Type*} [CommRing F] [Group G]
    (x : (augIdeal F G).restrictScalars F) :
    mkAugSquareQuot F G x = 0 ↔ (x : MonoidAlgebra F G) ∈ augIdeal F G ^ 2 :=
  Submodule.Quotient.mk_eq_zero _

/-- The residue class of $g - 1$ in $\Delta(FG)/\Delta(FG)^2$. -/
noncomputable def augSquareClass {F G : Type*} [CommRing F] [Group G] (g : G) :
    augSquareQuot F G :=
  mkAugSquareQuot F G ⟨MonoidAlgebra.single g (1 : F) - 1, single_sub_one_mem_augIdeal g⟩

theorem augSquareClass_def {F G : Type*} [CommRing F] [Group G] (g : G) :
    augSquareClass (F := F) g =
      mkAugSquareQuot F G
        ⟨MonoidAlgebra.single g (1 : F) - 1, single_sub_one_mem_augIdeal g⟩ := by rfl

@[simp]
theorem augSquareClass_one {F G : Type*} [CommRing F] [Group G] :
    augSquareClass (F := F) (1 : G) = 0 := by
  rw [augSquareClass_def, mkAugSquareQuot_eq_zero_iff]
  change MonoidAlgebra.single 1 (1 : F) - 1 ∈ augIdeal F G ^ 2
  rw [← MonoidAlgebra.one_def, sub_self]; exact zero_mem _

@[simp]
theorem augSquareClass_mul {F G : Type*} [CommRing F] [Group G] (g h : G) :
    augSquareClass (F := F) (g * h) = augSquareClass (F := F) g + augSquareClass (F := F) h := by
  rw [augSquareClass_def, augSquareClass_def, augSquareClass_def, ← map_add, ← sub_eq_zero,
    ← map_sub, mkAugSquareQuot_eq_zero_iff]
  change (MonoidAlgebra.single (g * h) (1 : F) - 1) -
      ((MonoidAlgebra.single g 1 - 1) + (MonoidAlgebra.single h 1 - 1)) ∈ augIdeal F G ^ 2
  have hid : (MonoidAlgebra.single (g * h) (1 : F) - 1) -
      ((MonoidAlgebra.single g 1 - 1) + (MonoidAlgebra.single h 1 - 1)) =
        (MonoidAlgebra.single g 1 - 1) * (MonoidAlgebra.single h 1 - 1) := by
    rw [sub_mul, one_mul, mul_sub, mul_one, MonoidAlgebra.single_mul_single, one_mul]; abel
  rw [hid, Submodule.pow_succ, Submodule.pow_one]
  exact Submodule.mul_mem_mul (single_sub_one_mem_augIdeal g) (single_sub_one_mem_augIdeal h)

@[simp]
theorem augSquareClass_inv {F G : Type*} [CommRing F] [Group G] (g : G) :
    augSquareClass (F := F) g⁻¹ = -augSquareClass (F := F) g :=
  eq_neg_of_add_eq_zero_left (by rw [← augSquareClass_mul, inv_mul_cancel, augSquareClass_one])

@[simp]
theorem augSquareClass_pow {F G : Type*} [CommRing F] [Group G] (g : G) (n : ℕ) :
    augSquareClass (F := F) (g ^ n) = n • augSquareClass (F := F) g := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, augSquareClass_mul, ih, succ_nsmul]

/-- Any generating set of $G$ maps via `augSquareClass` to an $F$-spanning set of
$\Delta(FG)/\Delta(FG)^2$. -/
theorem span_augSquareClass_of_closure_eq_top {F G : Type*} [CommRing F] [Group G]
    {s : Set G} (hs : Subgroup.closure s = ⊤) :
    Submodule.span F ((augSquareClass (F := F)) '' s) = ⊤ := by
  rw [eq_top_iff]; intro q _
  obtain ⟨⟨x, hx⟩, rfl⟩ := mkAugSquareQuot_surjective F G q
  have hx' : x ∈ augIdeal F G := hx
  have hdecomp := sub_algebraMap_augmentation_eq_sum x
  rw [mem_augIdeal_iff.mp hx', map_zero, sub_zero] at hdecomp
  have hall : ∀ g : G, augSquareClass (F := F) g ∈
      Submodule.span F ((augSquareClass (F := F)) '' s) := fun g ↦ by
    have hg : g ∈ Subgroup.closure s := hs ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
    | one => rw [augSquareClass_one]; exact zero_mem _
    | mul _ _ _ _ ha hb => rw [augSquareClass_mul]; exact add_mem ha hb
    | inv _ _ ha => rw [augSquareClass_inv]; exact neg_mem ha
  have hx_eq : (⟨x, hx⟩ : (augIdeal F G).restrictScalars F) =
      ∑ g ∈ x.coeff.support,
        x.coeff g • (⟨MonoidAlgebra.single g (1 : F) - 1,
          (Submodule.restrictScalars_mem F _ _).mpr (single_sub_one_mem_augIdeal g)⟩ :
            (augIdeal F G).restrictScalars F) := by
    apply Subtype.ext
    have hcoe : (∑ g ∈ x.coeff.support,
        x.coeff g • (⟨MonoidAlgebra.single g (1 : F) - 1,
          (Submodule.restrictScalars_mem F _ _).mpr (single_sub_one_mem_augIdeal g)⟩ :
            (augIdeal F G).restrictScalars F) : (augIdeal F G).restrictScalars F).1 =
        ∑ g ∈ x.coeff.support, x.coeff g • (MonoidAlgebra.single g (1 : F) - 1) := by
      rw [Submodule.coe_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    change x = _
    rw [hcoe]; nth_rw 1 [hdecomp]
    dsimp only [Finsupp.sum]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [Algebra.smul_def]
  rw [hx_eq, map_sum]
  exact sum_mem fun g _ ↦ by
    rw [LinearMap.map_smul]; exact Submodule.smul_mem _ _ (hall g)

/-- The successive filtration quotient $I^k / I^{k + 1}$ of an ideal $I$ of an $S$-algebra $A$. -/
@[expose]
def idealStepQuot {S A : Type*} [CommRing S] [Ring A] [Algebra S A] (I : Ideal A) (k : ℕ) :
    Type _ :=
  (I ^ k).restrictScalars S ⧸
    ((I ^ (k + 1)).restrictScalars S).comap ((I ^ k).restrictScalars S).subtype

theorem idealStepQuot_def {S A : Type*} [CommRing S] [Ring A] [Algebra S A] (I : Ideal A) (k : ℕ) :
    idealStepQuot (S := S) I k =
      ((I ^ k).restrictScalars S ⧸
        ((I ^ (k + 1)).restrictScalars S).comap ((I ^ k).restrictScalars S).subtype) := by rfl

/-- Additive commutative group structure on the filtration quotient $I^k / I^{k + 1}$. -/
noncomputable instance instAddCommGroupIdealStepQuot {S A : Type*} [CommRing S] [Ring A]
    [Algebra S A] (I : Ideal A) (k : ℕ) :
    AddCommGroup (idealStepQuot (S := S) I k) :=
  Submodule.Quotient.addCommGroup
    (((I ^ (k + 1)).restrictScalars S).comap ((I ^ k).restrictScalars S).subtype)

/-- $S$-module structure on the filtration quotient $I^k / I^{k + 1}$. -/
noncomputable instance instModuleIdealStepQuot {S A : Type*} [CommRing S] [Ring A] [Algebra S A]
    (I : Ideal A) (k : ℕ) :
    Module S (idealStepQuot (S := S) I k) :=
  Submodule.Quotient.module
    (((I ^ (k + 1)).restrictScalars S).comap ((I ^ k).restrictScalars S).subtype)

/-- Canonical $S$-linear quotient map $I^k \to I^k / I^{k + 1}$. -/
@[expose]
noncomputable def mkIdealStepQuot {S A : Type*} [CommRing S] [Ring A] [Algebra S A] (I : Ideal A)
    (k : ℕ) :
    (I ^ k).restrictScalars S →ₗ[S] idealStepQuot (S := S) I k :=
  Submodule.mkQ (((I ^ (k + 1)).restrictScalars S).comap ((I ^ k).restrictScalars S).subtype)

theorem mkIdealStepQuot_surjective {S A : Type*} [CommRing S] [Ring A] [Algebra S A] (I : Ideal A)
    (k : ℕ) :
    Function.Surjective (mkIdealStepQuot (S := S) I k) :=
  Submodule.mkQ_surjective _

@[simp, grind =]
theorem mkIdealStepQuot_eq_zero_iff {S A : Type*} [CommRing S] [Ring A] [Algebra S A] (I : Ideal A)
    (k : ℕ) (x : (I ^ k).restrictScalars S) :
    mkIdealStepQuot (S := S) I k x = 0 ↔ (x : A) ∈ I ^ (k + 1) :=
  Submodule.Quotient.mk_eq_zero _

/-- Induced $(S/\mathfrak{n})$-module structure on $I^k / I^{k + 1}$ whenever $\mathfrak{n}$ maps
into $I$ under `algebraMap S A`. -/
@[instance_reducible]
noncomputable def moduleQuotientOfIdealLe {S A : Type*} [CommRing S] [Ring A] [Algebra S A]
    {𝔫 : Ideal S} {I : Ideal A} (h𝔫 : ∀ s ∈ 𝔫, algebraMap S A s ∈ I) (k : ℕ) :
    Module (S ⧸ 𝔫) (idealStepQuot (S := S) I k) :=
  let hann : ∀ s ∈ 𝔫, ∀ q : idealStepQuot (S := S) I k, s • q = 0 := fun s hs q ↦ by
    obtain ⟨x, rfl⟩ := mkIdealStepQuot_surjective (S := S) I k q
    rw [← LinearMap.map_smul, mkIdealStepQuot_eq_zero_iff, SetLike.val_smul, Algebra.smul_def]
    cases k with
    | zero =>
      rw [zero_add, Submodule.pow_one, Algebra.commutes]; exact I.smul_mem x.1 (h𝔫 s hs)
    | succ m =>
      rw [I.pow_succ' m.succ_ne_zero]; exact Submodule.mul_mem_mul (h𝔫 s hs) x.2
  { smul := fun q x ↦ Quotient.liftOn' q (fun s ↦ s • x) fun s₁ s₂ hs ↦ by
      have hsub : s₁ - s₂ ∈ 𝔫 := Ideal.Quotient.eq.mp (Quotient.eq'.mpr hs)
      exact eq_of_sub_eq_zero (by rw [← sub_smul]; exact hann (s₁ - s₂) hsub x)
    one_smul := fun q ↦ one_smul S q
    mul_smul := fun q₁ q₂ x ↦ Quotient.inductionOn₂' q₁ q₂ fun s₁ s₂ ↦ mul_smul s₁ s₂ x
    smul_zero := fun q ↦ Quotient.inductionOn' q fun s ↦ smul_zero s
    smul_add := fun q x y ↦ Quotient.inductionOn' q fun s ↦ smul_add s x y
    add_smul := fun q₁ q₂ x ↦ Quotient.inductionOn₂' q₁ q₂ fun s₁ s₂ ↦ add_smul s₁ s₂ x
    zero_smul := fun x ↦ zero_smul S x }

/-- $(S/\mathfrak{n})$-module structure on
$\Delta(SG : \mathfrak{n})^k / \Delta(SG : \mathfrak{n})^{k + 1}$. -/
noncomputable instance instModuleQuotientRelAugIdealStepQuot {S : Type*} [CommRing S] (G : Type*)
    [Group G] (𝔫 : Ideal S) (k : ℕ) :
    Module (S ⧸ 𝔫) (idealStepQuot (S := S) (relAugIdeal G 𝔫) k) :=
  moduleQuotientOfIdealLe (fun _ hs ↦ algebraMap_mem_relAugIdeal hs) k

@[simp, grind =]
theorem quotient_mk_smul_relAugIdeal_stepQuot {S : Type*} [CommRing S] {G : Type*} [Group G]
    (𝔫 : Ideal S) (k : ℕ) (s : S) (x : idealStepQuot (S := S) (relAugIdeal G 𝔫) k) :
    Ideal.Quotient.mk 𝔫 s • x = s • x := by rfl

/-- Compatibility of $S$- and $(S/\mathfrak{n})$-actions on
$\Delta(SG : \mathfrak{n})^k / \Delta(SG : \mathfrak{n})^{k + 1}$. -/
instance instIsScalarTowerRelAugIdealStepQuot {S : Type*} [CommRing S] (G : Type*) [Group G]
    (𝔫 : Ideal S) (k : ℕ) :
    IsScalarTower S (S ⧸ 𝔫) (idealStepQuot (S := S) (relAugIdeal G 𝔫) k) :=
  ⟨fun s q x ↦ Quotient.inductionOn' q fun t ↦ by
    change Ideal.Quotient.mk 𝔫 (s * t) • x = s • (Ideal.Quotient.mk 𝔫 t • x)
    rw [quotient_mk_smul_relAugIdeal_stepQuot, quotient_mk_smul_relAugIdeal_stepQuot, mul_smul]⟩

/-- $(S/\mathfrak{n})$-module structure on $\mathfrak{n}^k / \mathfrak{n}^{k + 1}$. -/
noncomputable instance instModuleQuotientIdealStepQuot {S : Type*} [CommRing S] (𝔫 : Ideal S)
    (k : ℕ) :
    Module (S ⧸ 𝔫) (idealStepQuot (S := S) 𝔫 k) :=
  moduleQuotientOfIdealLe (fun _ hs ↦ hs) k

@[simp, grind =]
theorem quotient_mk_smul_ideal_stepQuot {S : Type*} [CommRing S] (𝔫 : Ideal S) (k : ℕ) (s : S)
    (x : idealStepQuot (S := S) 𝔫 k) :
    Ideal.Quotient.mk 𝔫 s • x = s • x := by rfl

/-- Compatibility of $S$- and $(S/\mathfrak{n})$-actions on $\mathfrak{n}^k / \mathfrak{n}^{k + 1}$.
-/
instance instIsScalarTowerIdealStepQuot {S : Type*} [CommRing S] (𝔫 : Ideal S) (k : ℕ) :
    IsScalarTower S (S ⧸ 𝔫) (idealStepQuot (S := S) 𝔫 k) :=
  ⟨fun s q x ↦ Quotient.inductionOn' q fun t ↦ by
    change Ideal.Quotient.mk 𝔫 (s * t) • x = s • (Ideal.Quotient.mk 𝔫 t • x)
    rw [quotient_mk_smul_ideal_stepQuot, quotient_mk_smul_ideal_stepQuot, mul_smul]⟩

end ResidueQuotients

/-! ### 3. Base Change and Normalized Group-Algebra Isomorphisms -/

section BaseChangeAndTwist

private noncomputable def liftMapRingHomAlgHom {R S G H : Type*} [CommRing R] [CommRing S]
    [Group G] [Group H] (ρ : R →+* S) (f : MonoidAlgebra R G →ₐ[R] MonoidAlgebra R H) :
    MonoidAlgebra S G →ₐ[S] MonoidAlgebra S H :=
  MonoidAlgebra.lift S (MonoidAlgebra S H) G
    (((MonoidAlgebra.mapRingHom H ρ).toMonoidHom.comp f.toRingHom.toMonoidHom).comp
      (MonoidAlgebra.of R G))

private lemma liftMapRingHomAlgHom_comp_mapRingHom {R S G H : Type*} [CommRing R] [CommRing S]
    [Group G] [Group H] (ρ : R →+* S) (f : MonoidAlgebra R G →ₐ[R] MonoidAlgebra R H)
    (z : MonoidAlgebra R G) :
    liftMapRingHomAlgHom ρ f (MonoidAlgebra.mapRingHom G ρ z) =
      MonoidAlgebra.mapRingHom H ρ (f z) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp [hx, hy]
  | single g r =>
    have hsmul : ∀ (c : R) (w : MonoidAlgebra R H),
        MonoidAlgebra.mapRingHom H ρ (c • w) = ρ c • MonoidAlgebra.mapRingHom H ρ w := fun c w ↦ by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      change MonoidAlgebra.mapRingHom H ρ (MonoidAlgebra.single 1 c) * _ =
        MonoidAlgebra.single 1 (ρ c) * _
      rw [MonoidAlgebra.mapRingHom_single]
    rw [MonoidAlgebra.mapRingHom_single, liftMapRingHomAlgHom, MonoidAlgebra.lift_single]
    have hfg : f (MonoidAlgebra.single g r) = r • f (MonoidAlgebra.of R G g) := by
      rw [← map_smul f, MonoidAlgebra.of_apply, Algebra.smul_def]
      change f (MonoidAlgebra.single g r) =
        f (MonoidAlgebra.single 1 r * MonoidAlgebra.single g 1)
      rw [MonoidAlgebra.single_mul_single, one_mul, mul_one]
    rw [hfg, hsmul]; rfl

/-- Explicit $S$-algebra isomorphism $S[G] \simeq_{\mathrm{alg}} S[H]$ induced from
$R[G] \simeq_{\mathrm{alg}} R[H]$ along $\rho : R \to S$. -/
noncomputable def algEquivOfRingHom {R S G H : Type*} [CommRing R] [CommRing S] [Group G] [Group H]
    (ρ : R →+* S) (φ : MonoidAlgebra R G ≃ₐ[R] MonoidAlgebra R H) :
    MonoidAlgebra S G ≃ₐ[S] MonoidAlgebra S H :=
  AlgEquiv.ofAlgHom (liftMapRingHomAlgHom ρ φ.toAlgHom) (liftMapRingHomAlgHom ρ φ.symm.toAlgHom)
    (by
      refine MonoidAlgebra.algHom_ext (fun h ↦ ?_) (by ext)
      change liftMapRingHomAlgHom ρ φ.toAlgHom
        (liftMapRingHomAlgHom ρ φ.symm.toAlgHom (MonoidAlgebra.single h (1 : S))) =
          MonoidAlgebra.single h 1
      rw [show MonoidAlgebra.single h (1 : S) =
          MonoidAlgebra.mapRingHom H ρ (MonoidAlgebra.single h (1 : R)) by simp]
      rw [liftMapRingHomAlgHom_comp_mapRingHom, liftMapRingHomAlgHom_comp_mapRingHom,
        AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, φ.apply_symm_apply,
        MonoidAlgebra.mapRingHom_single, map_one])
    (by
      refine MonoidAlgebra.algHom_ext (fun g ↦ ?_) (by ext)
      change liftMapRingHomAlgHom ρ φ.symm.toAlgHom
        (liftMapRingHomAlgHom ρ φ.toAlgHom (MonoidAlgebra.single g (1 : S))) =
          MonoidAlgebra.single g 1
      rw [show MonoidAlgebra.single g (1 : S) =
          MonoidAlgebra.mapRingHom G ρ (MonoidAlgebra.single g (1 : R)) by simp]
      rw [liftMapRingHomAlgHom_comp_mapRingHom, liftMapRingHomAlgHom_comp_mapRingHom,
        AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, φ.symm_apply_apply,
        MonoidAlgebra.mapRingHom_single, map_one])

@[simp]
theorem algEquivOfRingHom_single {R S G H : Type*} [CommRing R] [CommRing S] [Group G] [Group H]
    (ρ : R →+* S) (φ : MonoidAlgebra R G ≃ₐ[R] MonoidAlgebra R H) (g : G) (s : S) :
    algEquivOfRingHom ρ φ (MonoidAlgebra.single g s) =
      s • MonoidAlgebra.mapRingHom H ρ (φ (MonoidAlgebra.of R G g)) :=
  MonoidAlgebra.lift_single _ _ _

/-- Base-change of group algebra isomorphism existence along $\rho : R \to S$. -/
theorem nonempty_algEquiv_of_ringHom {R S G H : Type*} [CommRing R] [CommRing S] [Group G]
    [Group H] (ρ : R →+* S) :
    Nonempty (MonoidAlgebra R G ≃ₐ[R] MonoidAlgebra R H) →
      Nonempty (MonoidAlgebra S G ≃ₐ[S] MonoidAlgebra S H) :=
  fun ⟨φ⟩ ↦ ⟨algEquivOfRingHom ρ φ⟩

/-- Character-twisting any $S[G] \simeq_{\mathrm{alg}} S[H]$ to an augmentation-preserving
isomorphism. -/
theorem exists_augmentation_preserving_algEquiv {S G H : Type*} [CommRing S] [Group G] [Group H]
    (φ : MonoidAlgebra S G ≃ₐ[S] MonoidAlgebra S H) :
    ∃ ψ : MonoidAlgebra S G ≃ₐ[S] MonoidAlgebra S H,
      ∀ x : MonoidAlgebra S G,
        MonoidAlgebra.augmentation S H (ψ x) =
          MonoidAlgebra.augmentation S G x := by
  let u : G →* Sˣ :=
    (((MonoidAlgebra.augmentation S H).toMonoidHom.comp
      φ.toRingEquiv.toMonoidHom).comp (MonoidAlgebra.of S G)).toHomUnits
  let χ : G →* Sˣ := u⁻¹
  refine ⟨(MonoidAlgebra.charTwist χ).trans φ, fun x ↦ ?_⟩
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single g s =>
    rw [AlgEquiv.trans_apply, MonoidAlgebra.charTwist_single,
      MonoidAlgebra.augmentation_single]
    have hsmul : MonoidAlgebra.single g ((χ g : S) * s) =
        ((χ g : S) * s) • MonoidAlgebra.of S G g := by
      rw [MonoidAlgebra.of_apply, Algebra.smul_def]
      change _ = MonoidAlgebra.single 1 ((χ g : S) * s) * MonoidAlgebra.single g 1
      rw [MonoidAlgebra.single_mul_single, one_mul, mul_one]
    rw [hsmul, map_smul φ, ← MonoidAlgebra.augmentationLinearMap_apply, LinearMap.map_smul,
      MonoidAlgebra.augmentationLinearMap_apply, smul_eq_mul]
    have hu : MonoidAlgebra.augmentation S H (φ (MonoidAlgebra.of S G g)) = (u g : S) :=
      rfl
    rw [hu, mul_right_comm, show (χ g : S) * (u g : S) = 1 from Units.inv_mul (u g), one_mul]

/-- Augmentation-preserving algebra isomorphisms preserve $\Delta(SG)$. -/
theorem mem_augIdeal_iff_of_augmentation_eq {S G H : Type*} [CommRing S] [Group G] [Group H]
    {ψ : MonoidAlgebra S G ≃ₐ[S] MonoidAlgebra S H}
    (hψ : ∀ x, MonoidAlgebra.augmentation S H (ψ x) =
      MonoidAlgebra.augmentation S G x)
    (x : MonoidAlgebra S G) :
    ψ x ∈ augIdeal S H ↔ x ∈ augIdeal S G := by
  rw [mem_augIdeal_iff, mem_augIdeal_iff, hψ]

/-- Augmentation-preserving algebra isomorphisms preserve every power $\Delta(SG : \mathfrak{n})^k$.
-/
theorem mem_relAugIdeal_pow_iff_of_augmentation_eq {S G H : Type*} [CommRing S] [Group G] [Group H]
    {ψ : MonoidAlgebra S G ≃ₐ[S] MonoidAlgebra S H}
    (hψ : ∀ x, MonoidAlgebra.augmentation S H (ψ x) =
      MonoidAlgebra.augmentation S G x)
    (𝔫 : Ideal S) (k : ℕ) (x : MonoidAlgebra S G) :
    ψ x ∈ relAugIdeal H 𝔫 ^ k ↔ x ∈ relAugIdeal G 𝔫 ^ k := by
  have hfwd : ∀ z ∈ relAugIdeal G 𝔫, ψ.toRingHom z ∈ relAugIdeal H 𝔫 := fun z hz ↦ by
    change ψ z ∈ relAugIdeal H 𝔫; rwa [mem_relAugIdeal_iff, hψ]
  have hinv : ∀ w ∈ relAugIdeal H 𝔫, ψ.symm.toRingHom w ∈ relAugIdeal G 𝔫 := fun w hw ↦ by
    change ψ.symm w ∈ relAugIdeal G 𝔫
    rw [mem_relAugIdeal_iff, ← hψ (ψ.symm w), ψ.apply_symm_apply]; exact hw
  refine ⟨fun h ↦ ?_, fun h ↦ map_mem_pow_of_map_mem ψ.toRingHom hfwd k h⟩
  simpa using map_mem_pow_of_map_mem ψ.symm.toRingHom hinv k h

end BaseChangeAndTwist

/-! ### 4. Kernel Intersection and Structure of
$\Delta(SG : \mathfrak{n})/\Delta(SG : \mathfrak{n})^2$ -/

section KernelAndRelAugQuot

variable {S : Type*} [CommRing S]

/-- Intersection identity $\Delta(SG) \cap \hat\pi^{-1}(\Delta(FG)^2) =
\mathfrak{n}\Delta(SG) + \Delta(SG)^2$. -/
theorem augIdeal_inf_comap_augIdeal_sq (G : Type*) [Group G] (𝔫 : Ideal S) :
    augIdeal S G ⊓ (augIdeal (S ⧸ 𝔫) G ^ 2).comap (piHat G 𝔫) =
      Ideal.map (algebraMap S (MonoidAlgebra S G)) 𝔫 * augIdeal S G + augIdeal S G ^ 2 := by
  apply le_antisymm
  · rintro x ⟨hxaug, hxsq⟩
    have hxsq' : piHat G 𝔫 x ∈ augIdeal (S ⧸ 𝔫) G ^ 2 := hxsq
    have hlift : ∀ y ∈ augIdeal (S ⧸ 𝔫) G ^ 2, ∃ w ∈ augIdeal S G ^ 2, piHat G 𝔫 w = y := by
      intro y hy
      rw [Submodule.pow_succ, Submodule.pow_one] at hy
      refine Submodule.mul_induction_on hy (fun a ha b hb ↦ ?_) (fun u v ⟨u', hu', hpiu⟩
          ⟨v', hv', hpiv⟩ ↦ ⟨u' + v', add_mem hu' hv', by rw [map_add, hpiu, hpiv]⟩)
      obtain ⟨a', ha', rfl⟩ := (image_augIdeal_piHat G 𝔫).symm.subset ha
      obtain ⟨b', hb', rfl⟩ := (image_augIdeal_piHat G 𝔫).symm.subset hb
      refine ⟨a' * b', ?_, map_mul (piHat G 𝔫) a' b'⟩
      rw [Submodule.pow_succ, Submodule.pow_one]; exact Submodule.mul_mem_mul ha' hb'
    obtain ⟨w, hw, hpiw⟩ := hlift (piHat G 𝔫 x) hxsq'
    have hw_aug : w ∈ augIdeal S G :=
      mem_of_mem_pow_one (ideal_pow_antitone (augIdeal S G) (by decide : 1 ≤ 2) hw)
    have hz : x - w ∈ Ideal.map (algebraMap S (MonoidAlgebra S G)) 𝔫 * augIdeal S G := by
      refine ker_piHat_inf_augIdeal_le G 𝔫 ⟨?_, sub_mem hxaug hw_aug⟩
      change piHat G 𝔫 (x - w) = 0; rw [map_sub, hpiw, sub_self]
    have hadd : (x - w) + w ∈
        Ideal.map (algebraMap S (MonoidAlgebra S G)) 𝔫 * augIdeal S G ⊔ augIdeal S G ^ 2 :=
      Submodule.add_mem_sup hz hw
    rw [sub_add_cancel] at hadd
    exact hadd
  · refine sup_le ?_ ?_
    · refine le_inf Submodule.smul_le_right fun x hx ↦ ?_
      rw [Ideal.mem_comap]
      rw [← ker_piHat_eq_map G 𝔫] at hx
      have h0 : x ∈ RingHom.ker (piHat G 𝔫) := ker_piHat_mul_le G 𝔫 (augIdeal S G) hx
      rw [RingHom.mem_ker.mp h0]; exact zero_mem _
    · refine le_inf (fun _ hx ↦
          mem_of_mem_pow_one (ideal_pow_antitone (augIdeal S G) (by decide : 1 ≤ 2) hx))
        (fun _ hx ↦ map_mem_pow_of_map_mem (piHat G 𝔫)
          (fun y hy ↦ (image_augIdeal_piHat G 𝔫).subset ⟨y, hy, rfl⟩) 2 hx)

private noncomputable def relAugStepOneFwd (G : Type*) [Group G] (𝔫 : Ideal S) :
    idealStepQuot (S := S) (relAugIdeal G 𝔫) 1 →ₗ[S ⧸ 𝔫]
      idealStepQuot (S := S) 𝔫 1 × augSquareQuot (S ⧸ 𝔫) G := by
  let raw₁ : (relAugIdeal G 𝔫 ^ 1).restrictScalars S →ₗ[S] idealStepQuot (S := S) 𝔫 1 :=
    { toFun := fun x ↦ mkIdealStepQuot (S := S) 𝔫 1
        ⟨MonoidAlgebra.augmentation S G x.1,
          mem_restrict_pow_one (mem_relAugIdeal_iff.mp (mem_of_restrict_pow_one x.2))⟩
      map_add' := fun x y ↦ by
        rw [← map_add]; congr 1; apply Subtype.ext; exact map_add _ x.1 y.1
      map_smul' := fun s x ↦ by
        rw [RingHom.id_apply, ← LinearMap.map_smul]; congr 1; apply Subtype.ext
        change MonoidAlgebra.augmentation S G (s • x.1) = s * _
        rw [← MonoidAlgebra.augmentationLinearMap_apply, LinearMap.map_smul,
          MonoidAlgebra.augmentationLinearMap_apply, smul_eq_mul] }
  have hker₁ : (((relAugIdeal G 𝔫 ^ (1 + 1)).restrictScalars S).comap
      ((relAugIdeal G 𝔫 ^ 1).restrictScalars S).subtype) ≤ LinearMap.ker raw₁ := fun x hx ↦ by
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem] at hx
    rw [LinearMap.mem_ker]; change mkIdealStepQuot (S := S) 𝔫 1 _ = 0
    rw [mkIdealStepQuot_eq_zero_iff]
    exact map_mem_pow_of_map_mem (MonoidAlgebra.augmentation S G)
      (fun _ hy ↦ mem_relAugIdeal_iff.mp hy) 2 hx
  let q₁ := Submodule.liftQ _ raw₁ hker₁
  let fwd₁ : idealStepQuot (S := S) (relAugIdeal G 𝔫) 1 →ₗ[S ⧸ 𝔫] idealStepQuot (S := S) 𝔫 1 :=
    { toFun := q₁
      map_add' := q₁.map_add
      map_smul' := fun q x ↦ Quotient.inductionOn' q fun s ↦ by
        change q₁ (s • x) = s • q₁ x; exact q₁.map_smul s x }
  let _ : Module S (augSquareQuot (S ⧸ 𝔫) G) := Module.compHom _ (Ideal.Quotient.mk 𝔫)
  let raw₂ : (relAugIdeal G 𝔫 ^ 1).restrictScalars S →ₗ[S] augSquareQuot (S ⧸ 𝔫) G :=
    { toFun := fun x ↦ mkAugSquareQuot (S ⧸ 𝔫) G
        ⟨piHat G 𝔫 x.1, (Submodule.restrictScalars_mem _ _ _).mpr <|
          (Ideal.mem_comap.mp ((comap_augIdeal_piHat G 𝔫).symm ▸
            mem_of_restrict_pow_one x.2))⟩
      map_add' := fun x y ↦ by
        rw [← map_add]; congr 1; apply Subtype.ext; exact map_add _ x.1 y.1
      map_smul' := fun s x ↦ by
        rw [RingHom.id_apply]
        change mkAugSquareQuot (S ⧸ 𝔫) G _ = Ideal.Quotient.mk 𝔫 s • mkAugSquareQuot (S ⧸ 𝔫) G _
        rw [← LinearMap.map_smul]; congr 1; apply Subtype.ext
        change piHat G 𝔫 (s • x.1) = Ideal.Quotient.mk 𝔫 s • piHat G 𝔫 x.1
        rw [Algebra.smul_def, map_mul]
        change piHat G 𝔫 (MonoidAlgebra.single 1 s) * piHat G 𝔫 x.1 = _
        rw [piHat_single, Algebra.smul_def]; rfl }
  have hker₂ : (((relAugIdeal G 𝔫 ^ (1 + 1)).restrictScalars S).comap
      ((relAugIdeal G 𝔫 ^ 1).restrictScalars S).subtype) ≤ LinearMap.ker raw₂ := fun x hx ↦ by
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem] at hx
    rw [LinearMap.mem_ker]; change mkAugSquareQuot (S ⧸ 𝔫) G _ = 0
    rw [mkAugSquareQuot_eq_zero_iff]
    exact map_mem_pow_of_map_mem (piHat G 𝔫)
      (fun y hy ↦ Ideal.mem_comap.mp ((comap_augIdeal_piHat G 𝔫).symm ▸ hy)) 2 hx
  let q₂ := Submodule.liftQ _ raw₂ hker₂
  let fwd₂ : idealStepQuot (S := S) (relAugIdeal G 𝔫) 1 →ₗ[S ⧸ 𝔫] augSquareQuot (S ⧸ 𝔫) G :=
    { toFun := q₂
      map_add' := q₂.map_add
      map_smul' := fun q x ↦ Quotient.inductionOn' q fun s ↦ by
        change q₂ (s • x) = Ideal.Quotient.mk 𝔫 s • q₂ x; exact q₂.map_smul s x }
  exact fwd₁.prod fwd₂

/-- Canonical $(S/\mathfrak{n})$-linear isomorphism
$\Delta(SG : \mathfrak{n})/\Delta(SG : \mathfrak{n})^2 \simeq_{\mathrm{lin}}
\mathfrak{n}/\mathfrak{n}^2 \times \Delta(FG)/\Delta(FG)^2$. -/
noncomputable def relAugIdeal_stepQuot_one_linearEquiv (G : Type*) [Group G] (𝔫 : Ideal S) :
    idealStepQuot (S := S) (relAugIdeal G 𝔫) 1 ≃ₗ[S ⧸ 𝔫]
      (idealStepQuot (S := S) 𝔫 1 × augSquareQuot (S ⧸ 𝔫) G) := by
  refine LinearEquiv.ofBijective (relAugStepOneFwd G 𝔫) ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := mkIdealStepQuot_surjective (S := S) (relAugIdeal G 𝔫) 1 q
    rw [LinearMap.mem_ker] at hq
    have hq1 : mkIdealStepQuot (S := S) 𝔫 1
        ⟨MonoidAlgebra.augmentation S G x.1,
          mem_restrict_pow_one (mem_relAugIdeal_iff.mp (mem_of_restrict_pow_one x.2))⟩ = 0 :=
      (congrArg Prod.fst hq).trans rfl
    have hq2 : mkAugSquareQuot (S ⧸ 𝔫) G
        ⟨piHat G 𝔫 x.1, (Submodule.restrictScalars_mem _ _ _).mpr <|
          (Ideal.mem_comap.mp ((comap_augIdeal_piHat G 𝔫).symm ▸
            mem_of_restrict_pow_one x.2))⟩ = 0 := (congrArg Prod.snd hq).trans rfl
    rw [mkIdealStepQuot_eq_zero_iff] at hq1
    rw [mkAugSquareQuot_eq_zero_iff] at hq2
    rw [Submodule.mem_bot, mkIdealStepQuot_eq_zero_iff]
    let s := MonoidAlgebra.augmentation S G x.1
    have hs_mem : algebraMap S (MonoidAlgebra S G) s ∈ relAugIdeal G 𝔫 ^ 2 :=
      map_mem_pow_of_map_mem (algebraMap S (MonoidAlgebra S G))
        (fun _ ht ↦ algebraMap_mem_relAugIdeal ht) 2 hq1
    have hy_mem : x.1 - algebraMap S (MonoidAlgebra S G) s ∈ relAugIdeal G 𝔫 ^ 2 := by
      have hy_inf : x.1 - algebraMap S (MonoidAlgebra S G) s ∈
          augIdeal S G ⊓ (augIdeal (S ⧸ 𝔫) G ^ 2).comap (piHat G 𝔫) := by
        refine ⟨?_, ?_⟩
        · change x.1 - algebraMap S (MonoidAlgebra S G) s ∈ augIdeal S G
          rw [mem_augIdeal_iff, map_sub, augmentation_algebraMap, sub_self]
        · have hker : algebraMap S (MonoidAlgebra S G) s ∈ RingHom.ker (piHat G 𝔫) := by
            rw [ker_piHat_eq_map]; exact Ideal.mem_map_of_mem _ (Ideal.pow_le_self (by decide) hq1)
          change piHat G 𝔫 (x.1 - algebraMap S (MonoidAlgebra S G) s) ∈ augIdeal (S ⧸ 𝔫) G ^ 2
          rw [map_sub, RingHom.mem_ker.mp hker, sub_zero]; exact hq2
      rw [augIdeal_inf_comap_augIdeal_sq G 𝔫] at hy_inf
      have hsub1 : Ideal.map (algebraMap S (MonoidAlgebra S G)) 𝔫 * augIdeal S G ≤
          relAugIdeal G 𝔫 ^ 2 := by
        rw [Submodule.pow_succ, Submodule.pow_one]
        refine ideal_mul_mono ?_ (augIdeal_le_relAugIdeal G 𝔫)
        rw [Ideal.map_le_iff_le_comap]; exact fun _ ht ↦ algebraMap_mem_relAugIdeal ht
      exact sup_le hsub1 (ideal_pow_mono (augIdeal_le_relAugIdeal G 𝔫) 2) hy_inf
    simpa only [add_sub_cancel] using add_mem hs_mem hy_mem
  · rintro ⟨q₁, q₂⟩
    obtain ⟨s, rfl⟩ := mkIdealStepQuot_surjective (S := S) 𝔫 1 q₁
    obtain ⟨u, rfl⟩ := mkAugSquareQuot_surjective (S ⧸ 𝔫) G q₂
    obtain ⟨y, hy, hpiy⟩ := (image_augIdeal_piHat G 𝔫).symm.subset u.2
    have hs1 : s.1 ∈ 𝔫 := mem_of_restrict_pow_one s.2
    have hx : algebraMap S (MonoidAlgebra S G) s.1 + y ∈
        (relAugIdeal G 𝔫 ^ 1).restrictScalars S :=
      mem_restrict_pow_one (add_mem (algebraMap_mem_relAugIdeal hs1)
        (augIdeal_le_relAugIdeal G 𝔫 hy))
    refine ⟨mkIdealStepQuot (S := S) (relAugIdeal G 𝔫) 1 ⟨_, hx⟩, Prod.ext ?_ ?_⟩
    · change mkIdealStepQuot (S := S) 𝔫 1 _ = mkIdealStepQuot (S := S) 𝔫 1 s
      congr 1; apply Subtype.ext
      change MonoidAlgebra.augmentation S G (algebraMap S (MonoidAlgebra S G) s.1 + y) = s.1
      rw [map_add, augmentation_algebraMap, mem_augIdeal_iff.mp hy, add_zero]
    · change mkAugSquareQuot (S ⧸ 𝔫) G _ = mkAugSquareQuot (S ⧸ 𝔫) G u
      congr 1; apply Subtype.ext
      have hker : algebraMap S (MonoidAlgebra S G) s.1 ∈ RingHom.ker (piHat G 𝔫) := by
        rw [ker_piHat_eq_map]; exact Ideal.mem_map_of_mem _ hs1
      change piHat G 𝔫 (algebraMap S (MonoidAlgebra S G) s.1 + y) = u.1
      rw [map_add, RingHom.mem_ker.mp hker, zero_add, hpiy]

@[simp]
theorem relAugIdeal_stepQuot_one_linearEquiv_mk (G : Type*) [Group G] (𝔫 : Ideal S)
    (x : (relAugIdeal G 𝔫 ^ 1).restrictScalars S) :
    relAugIdeal_stepQuot_one_linearEquiv G 𝔫
        (mkIdealStepQuot (S := S) (relAugIdeal G 𝔫) 1 x) =
      (mkIdealStepQuot (S := S) 𝔫 1
          ⟨MonoidAlgebra.augmentation S G x.1, by
            have hx1 : x.1 ∈ relAugIdeal G 𝔫 :=
              Eq.mp (congrArg (x.1 ∈ ·) (Submodule.pow_one (relAugIdeal G 𝔫)))
                ((Submodule.restrictScalars_mem S (relAugIdeal G 𝔫 ^ 1) x.1).mp x.2)
            exact (Submodule.restrictScalars_mem S (𝔫 ^ 1) _).mpr <|
              Eq.mpr (congrArg (_ ∈ ·) (Submodule.pow_one 𝔫)) (mem_relAugIdeal_iff.mp hx1)⟩,
        mkAugSquareQuot (S ⧸ 𝔫) G
          ⟨piHat G 𝔫 x.1, by
            have hx1 : x.1 ∈ relAugIdeal G 𝔫 :=
              Eq.mp (congrArg (x.1 ∈ ·) (Submodule.pow_one (relAugIdeal G 𝔫)))
                ((Submodule.restrictScalars_mem S (relAugIdeal G 𝔫 ^ 1) x.1).mp x.2)
            rw [Submodule.restrictScalars_mem, ← Ideal.mem_comap, comap_augIdeal_piHat]
            exact hx1⟩) := by
  change relAugStepOneFwd G 𝔫 (mkIdealStepQuot (S := S) (relAugIdeal G 𝔫) 1 x) = _
  rfl

/-- On elements belonging to $\Delta(SG)$, `relAugIdeal_stepQuot_one_linearEquiv` vanishes in the
$\mathfrak{n}/\mathfrak{n}^2$ component and reduces modulo $\mathfrak{n}$ in the
$\Delta(FG)/\Delta(FG)^2$ component. -/
theorem relAugIdeal_stepQuot_one_linearEquiv_of_mem_augIdeal (G : Type*) [Group G] (𝔫 : Ideal S)
    {x : MonoidAlgebra S G} (hx : x ∈ augIdeal S G) :
    relAugIdeal_stepQuot_one_linearEquiv G 𝔫
        (mkIdealStepQuot (S := S) (relAugIdeal G 𝔫) 1
          ⟨x, (Submodule.restrictScalars_mem S (relAugIdeal G 𝔫 ^ 1) x).mpr <|
            (Submodule.pow_one (relAugIdeal G 𝔫)).symm ▸
              augIdeal_le_relAugIdeal G 𝔫 hx⟩) =
      (0, mkAugSquareQuot (S ⧸ 𝔫) G
        ⟨piHat G 𝔫 x, (image_augIdeal_piHat G 𝔫).subset ⟨x, hx, rfl⟩⟩) := by
  rw [relAugIdeal_stepQuot_one_linearEquiv_mk]
  refine Prod.ext ?_ rfl
  rw [mkIdealStepQuot_eq_zero_iff]
  change MonoidAlgebra.augmentation S G x ∈ 𝔫 ^ (1 + 1)
  rw [mem_augIdeal_iff.mp hx]; exact zero_mem _

end KernelAndRelAugQuot

/-! ### 5. Dimension Subgroups and Lower Central Series Containment -/

section DimensionSubgroups

/-- The $n$-th dimension subgroup $D_{n,S}(G) = \{ g \in G \mid g - 1 \in \Delta(SG)^n \}$. -/
noncomputable def dimSubgroup (n : ℕ) (S G : Type*) [CommRing S] [Group G] : Subgroup G where
  carrier := {g : G | MonoidAlgebra.single g (1 : S) - 1 ∈ augIdeal S G ^ n}
  one_mem' := by
    change MonoidAlgebra.single 1 (1 : S) - 1 ∈ augIdeal S G ^ n
    rw [← MonoidAlgebra.one_def, sub_self]; exact zero_mem _
  mul_mem' := fun {g h} hg hh ↦ by
    have hid : MonoidAlgebra.single (g * h) (1 : S) - 1 =
        MonoidAlgebra.single g 1 * (MonoidAlgebra.single h 1 - 1) +
          (MonoidAlgebra.single g 1 - 1) := by
      rw [mul_sub, MonoidAlgebra.single_mul_single, mul_one, mul_one]; abel
    change MonoidAlgebra.single (g * h) (1 : S) - 1 ∈ augIdeal S G ^ n
    rw [hid]; exact add_mem (Ideal.mul_mem_left _ _ hh) hg
  inv_mem' := fun {g} hg ↦ by
    have hid : MonoidAlgebra.single g⁻¹ (1 : S) - 1 =
        -(MonoidAlgebra.single g⁻¹ 1 * (MonoidAlgebra.single g 1 - 1)) := by
      rw [mul_sub, MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one, mul_one,
        MonoidAlgebra.one_def, neg_sub]
    change MonoidAlgebra.single g⁻¹ (1 : S) - 1 ∈ augIdeal S G ^ n
    rw [hid]; exact neg_mem (Ideal.mul_mem_left _ _ hg)

theorem dimSubgroup_def (n : ℕ) (S G : Type*) [CommRing S] [Group G] :
    (dimSubgroup n S G : Set G) =
      {g : G | MonoidAlgebra.single g (1 : S) - 1 ∈ augIdeal S G ^ n} := by rfl

@[simp, grind =]
theorem mem_dimSubgroup_iff {n : ℕ} {S G : Type*} [CommRing S] [Group G] {g : G} :
    g ∈ dimSubgroup n S G ↔ MonoidAlgebra.single g (1 : S) - 1 ∈ augIdeal S G ^ n := Iff.rfl

@[simp]
theorem dimSubgroup_zero (S G : Type*) [CommRing S] [Group G] : dimSubgroup 0 S G = ⊤ := by
  ext g; rw [mem_dimSubgroup_iff, Submodule.pow_zero, Ideal.one_eq_top]; simp

@[simp]
theorem dimSubgroup_one (S G : Type*) [CommRing S] [Group G] : dimSubgroup 1 S G = ⊤ := by
  ext g; rw [mem_dimSubgroup_iff, Submodule.pow_one]; simp

theorem dimSubgroup_antitone (S G : Type*) [CommRing S] [Group G] :
    Antitone fun n ↦ dimSubgroup n S G :=
  fun _ _ hmn _ hg ↦ ideal_pow_antitone (augIdeal S G) hmn hg

/-- Universal containment $\gamma_n(G) \le D_{n,S}(G)$ for all $n ≥ 1$. -/
theorem lowerCentralSeries_le_dimSubgroup {S G : Type*} [CommRing S] [Group G] {n : ℕ}
    (hn : 1 ≤ n) :
    (⊤ : Subgroup G).lowerCentralSeries (n - 1) ≤ dimSubgroup n S G := by
  suffices hall : ∀ k : ℕ, (⊤ : Subgroup G).lowerCentralSeries k ≤ dimSubgroup (k + 1) S G by
    simpa [Nat.sub_add_cancel hn] using hall (n - 1)
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro h hh g _
    have hh' : h⁻¹ ∈ dimSubgroup (k + 1) S G := (dimSubgroup (k + 1) S G).inv_mem (ih hh)
    rw [mem_dimSubgroup_iff] at hh' ⊢
    let u := MonoidAlgebra.single h⁻¹ (1 : S) - 1
    let v := MonoidAlgebra.single g⁻¹ (1 : S) - 1
    have hu_v : u * v ∈ augIdeal S G ^ (k + 2) :=
      Submodule.mul_mem_mul hh' (single_sub_one_mem_augIdeal g⁻¹)
    have hv_u : v * u ∈ augIdeal S G ^ (k + 2) := by
      rw [(augIdeal S G).pow_succ' k.succ_ne_zero]
      exact Submodule.mul_mem_mul (single_sub_one_mem_augIdeal g⁻¹) hh'
    have hdiff : v * u - u * v =
        MonoidAlgebra.single (g⁻¹ * h⁻¹) 1 - MonoidAlgebra.single (h⁻¹ * g⁻¹) 1 := by
      dsimp only [u, v]
      rw [sub_mul, one_mul, mul_sub, mul_one, sub_mul, one_mul, mul_sub, mul_one,
        MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul]; abel
    have hprod : -(MonoidAlgebra.single (h * g) (1 : S) * (v * u - u * v)) =
        MonoidAlgebra.single ⁅h, g⁆ 1 - 1 := by
      rw [hdiff, mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        one_mul, neg_sub, show (h * g) * (g⁻¹ * h⁻¹) = 1 by group,
        show (h * g) * (h⁻¹ * g⁻¹) = ⁅h, g⁆ by simp [commutatorElement_def, mul_assoc],
        MonoidAlgebra.one_def]
    rw [← hprod]; exact neg_mem (Ideal.mul_mem_left _ _ (sub_mem hv_u hu_v))

end DimensionSubgroups

end Papers.arxiv_2508_14169
