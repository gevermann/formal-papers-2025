module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Campanini, Laura Cossu, Salvatore
   Tringali, "The Category of Atomic Monoids: Universal Constructions and Arithmetic
   Properties", arXiv:2502.06610 (v1), https://arxiv.org/abs/2502.06610v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06610.Category
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Order.Bounds.Basic

import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.OfFn

/-!
# Products and Length-Set Invariants in the Category `AtoMon`

This module formalizes Section 5 of Campanini, Cossu, and Tringali's
*The Category of Atomic Monoids: Universal Constructions and Arithmetic Properties*
(`arXiv:2502.06610v1`):

1. **Direct products vs. categorical products**: characterization of irreducible elements in the
   direct product `∀ i : I, H i`, failure of canonical projections to preserve atoms on nontrivial
   families with at least one atom, atomicity of finite direct products of atomic monoids, and
   non-atomicity of infinite direct products admitting arbitrarily large minimal factorization
   lengths (instantiated concretely on `∀ _ : ℕ, Multiplicative ℕ`).
2. **Product submonoid**: the unit-tuple set `prodUnitGenSet H`, the atom-tuple set
   `prodAtomGenSet H`, the two-sided unit absorption identity
   `prodUnitGenSet H * prodAtomGenSet H * prodUnitGenSet H = prodAtomGenSet H`, the generated
   submonoid `prodSubmonoid H`, and full characterizations of its units, non-units, and atoms,
   establishing Dedekind-finiteness and atomicity for nonempty index types.
3. **Categorical products in `AtoMon`**: explicit construction of nonempty products via
   `AtoMon.prodObj`, `AtoMon.prodProj`, `AtoMon.prodFan`, and `AtoMon.prodFanIsLimit`, combined
   with the terminal object in the empty case to obtain `HasProducts.{u} AtoMon.{u}`.
4. **Preservation of cancellation classes**: preservation of acyclicity (`IsAcyclicMonoid`),
   unit-cancellativity (`IsUnitCancellativeMonoid`), and cancellativity (`IsCancelMul`) by
   `prodSubmonoid H` and `AtoMon.prodObj H`.
5. **Arithmetical invariants of products**: componentwise intersection formulas for length sets
   (`Monoid.lengthSet`), systems of length sets (`Monoid.lengthSetSystem`), and unions of length
   sets (`Monoid.unionOfLengthSets`).

## Main declarations

- `irreducible_pi_iff`, `exists_evalMonoidHom_not_irreducible`,
  `forall_evalMonoidHom_irreducible_iff`, `isAtomicMulMonoid_pi`,
  `not_exists_atom_list_prod_eq_of_isLeast_lengthSet`,
  `not_isAtomicMulMonoid_pi_of_isLeast_lengthSet`, `not_isAtomicMulMonoid_pi_multNat`: behavior of
  direct products `∀ i, H i`.
- `prodUnitGenSet`, `prodAtomGenSet`, `prodSubmonoid`,
  `prodUnitGenSet_mul_prodAtomGenSet_mul_prodUnitGenSet`, `isUnit_prodSubmonoid_iff`,
  `isDedekindFiniteMonoid_prodSubmonoid`, `not_isUnit_prodSubmonoid_iff`,
  `irreducible_prodSubmonoid_iff`, `isAtomicMulMonoid_prodSubmonoid`: unit/atom structure and
  atomicity of `prodSubmonoid H`.
- `AtoMon.prodObj`, `AtoMon.prodProj`, `AtoMon.prodLift`, `AtoMon.prodFan`,
  `AtoMon.prodFanIsLimit`, `AtoMon.instHasProducts`: categorical products in `AtoMon`.
- `isAcyclicMonoid_prodSubmonoid`, `isUnitCancellativeMonoid_prodSubmonoid`,
  `isCancelMul_prodSubmonoid`, `lengthSet_prodSubmonoid`, `lengthSetSystem_prodSubmonoid`,
  `unionOfLengthSets_prodSubmonoid` (and `AtoMon.prodObj` counterparts): preserved cancellation
  properties and length-set invariants.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.06610v1`, Section 5):
- Unlabelled introductory remark (`main.tex` lines 420–421): `irreducible_pi_iff`,
  `exists_evalMonoidHom_not_irreducible`, `forall_evalMonoidHom_irreducible_iff`,
  `isAtomicMulMonoid_pi`, `not_exists_atom_list_prod_eq_of_isLeast_lengthSet`,
  `not_isAtomicMulMonoid_pi_of_isLeast_lengthSet`, `not_isAtomicMulMonoid_pi_multNat`.
- Definitions of `\UPA`, `\APA`, `\PA` and `\label{rem: atoms}`: `prodUnitGenSet`,
  `prodAtomGenSet`, `prodSubmonoid`, `prodUnitGenSet_mul_prodAtomGenSet_mul_prodUnitGenSet`.
- `\label{lem: units and atoms}`: `isUnit_prodSubmonoid_iff`, `exists_mem_isUnit_prodSubmonoid_iff`,
  `isDedekindFiniteMonoid_prodSubmonoid`, `not_isUnit_prodSubmonoid_iff`,
  `not_isUnit_prodSubmonoid_iff_exists_submonoid_list`, `exists_mem_not_isUnit_prodSubmonoid_iff`,
  `irreducible_prodSubmonoid_iff`, `exists_mem_irreducible_prodSubmonoid_iff`,
  `isAtomicMulMonoid_prodSubmonoid`.
- `\label{thm:non-empty-products}`: `AtoMon.prodObj`, `AtoMon.prodProj`, `AtoMon.prodLift`,
  `AtoMon.prodFan`, `AtoMon.prodFanIsLimit`, `AtoMon.instHasProducts`.
- `\label{prop: preserved_properties_prod}`: `isAcyclicMonoid_prodSubmonoid`,
  `isUnitCancellativeMonoid_prodSubmonoid`, `isCancelMul_prodSubmonoid`,
  `AtoMon.isAcyclicMonoid_prodObj`, `AtoMon.isUnitCancellativeMonoid_prodObj`,
  `AtoMon.isCancelMul_prodObj`.
- `\label{prop: s.o.l. product}`: `lengthSet_prodSubmonoid`, `AtoMon.lengthSet_prodObj`.
- `\label{thm: s.s.o.l. product}`: `lengthSetSystem_prodSubmonoid`,
  `AtoMon.lengthSetSystem_prodObj`.
- `\label{thm: unions product}`: `unionOfLengthSets_prodSubmonoid`,
  `AtoMon.unionOfLengthSets_prodObj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_06610

universe u

open CategoryTheory CategoryTheory.Limits Monoid
open scoped Pointwise

/-! ### Direct Products of Atomic Monoids -/

section DirectProduct

/-- In a direct product of Dedekind-finite monoids, `f : ∀ i, H i` is irreducible if and only if
it is irreducible in a single coordinate `j` and a unit in every coordinate `i ≠ j`. -/
theorem irreducible_pi_iff {I : Type*} {H : I → Type*} [∀ i, Monoid (H i)]
    [∀ i, IsDedekindFiniteMonoid (H i)] {f : ∀ i, H i} :
    Irreducible f ↔ ∃ j : I, Irreducible (f j) ∧ ∀ i : I, i ≠ j → IsUnit (f i) := by
  classical
  constructor
  · intro hf
    have hnot : ¬∀ i : I, IsUnit (f i) := mt Pi.isUnit_iff.mpr hf.not_isUnit
    push Not at hnot
    obtain ⟨j, hfj⟩ := hnot
    have hother : ∀ i : I, i ≠ j → IsUnit (f i) := by
      let g : ∀ i, H i := fun i ↦ if i = j then f i else 1
      let h : ∀ i, H i := fun i ↦ if i = j then 1 else f i
      have hfac : f = g * h := by
        ext i
        change f i = g i * h i
        dsimp [g, h]
        split_ifs <;> simp
      rcases hf.isUnit_or_isUnit hfac with hg | hh
      · have hgj : IsUnit (g j) := Pi.isUnit_iff.mp hg j
        simp only [g, ↓reduceIte] at hgj
        exact absurd hgj hfj
      · intro i hij
        have hhi : IsUnit (h i) := Pi.isUnit_iff.mp hh i
        simpa [h, hij] using hhi
    refine ⟨j, ⟨hfj, fun a b hab ↦ ?_⟩, hother⟩
    let u : ∀ i, H i := fun i ↦ if h : i = j then h ▸ a else f i
    let v : ∀ i, H i := fun i ↦ if h : i = j then h ▸ b else 1
    have huv : f = u * v := by
      ext i
      change f i = u i * v i
      by_cases hij : i = j
      · subst hij
        simpa [u, v] using hab
      · simp [u, v, hij]
    rcases hf.isUnit_or_isUnit huv with hu | hv
    · have huj : IsUnit (u j) := Pi.isUnit_iff.mp hu j
      exact Or.inl (by simpa [u] using huj)
    · have hvj : IsUnit (v j) := Pi.isUnit_iff.mp hv j
      exact Or.inr (by simpa [v] using hvj)
  · rintro ⟨j, hfj, hother⟩
    refine ⟨fun hu ↦ hfj.not_isUnit (Pi.isUnit_iff.mp hu j), fun u v huv ↦ ?_⟩
    have hj_eq : f j = u j * v j := congr_fun huv j
    have hrest : ∀ i : I, i ≠ j → IsUnit (u i) ∧ IsUnit (v i) := fun i hij ↦ by
      have hi_eq : f i = u i * v i := congr_fun huv i
      exact IsUnit.mul_iff.mp (hi_eq ▸ hother i hij)
    rcases hfj.isUnit_or_isUnit hj_eq with huj | hvj
    · refine Or.inl (Pi.isUnit_iff.mpr fun i ↦ ?_)
      by_cases hij : i = j
      · exact hij ▸ huj
      · exact (hrest i hij).1
    · refine Or.inr (Pi.isUnit_iff.mpr fun i ↦ ?_)
      by_cases hij : i = j
      · exact hij ▸ hvj
      · exact (hrest i hij).2

private def piCoordSingle {I : Type*} {H : I → Type*} [∀ i, Monoid (H i)] [DecidableEq I]
    (j : I) : H j →* ∀ i, H i where
  toFun x i := if h : i = j then h ▸ x else 1
  map_one' := by
    ext i; change (if h : i = j then h ▸ (1 : H j) else 1) = 1
    split_ifs with h <;> [subst h; skip] <;> rfl
  map_mul' x y := by
    ext i
    change (if h : i = j then h ▸ (x * y) else 1) =
      (if h : i = j then h ▸ x else 1) * (if h : i = j then h ▸ y else 1)
    by_cases h : i = j
    · subst h; simp
    · simp [h]

private lemma piCoordSingle_apply_same {I : Type*} {H : I → Type*} [∀ i, Monoid (H i)]
    [DecidableEq I] (j : I) (x : H j) : piCoordSingle j x j = x := by simp [piCoordSingle]

private lemma piCoordSingle_apply_ne {I : Type*} {H : I → Type*} [∀ i, Monoid (H i)]
    [DecidableEq I] {i j : I} (hij : i ≠ j) (x : H j) : piCoordSingle j x i = 1 := by
  simp [piCoordSingle, hij]

private lemma irreducible_piCoordSingle {I : Type*} {H : I → Type*} [∀ i, Monoid (H i)]
    [∀ i, IsDedekindFiniteMonoid (H i)] [DecidableEq I] {j : I} {a : H j} (ha : Irreducible a) :
    Irreducible (piCoordSingle j a) := by
  rw [irreducible_pi_iff]
  exact ⟨j, by rwa [piCoordSingle_apply_same],
    fun i hij ↦ by rw [piCoordSingle_apply_ne hij]; exact isUnit_one⟩

/-- Over a nontrivial index type `I`, if at least one factor `H j` contains an irreducible element,
some canonical projection `Pi.evalMonoidHom H i` fails to preserve irreducibility. -/
theorem exists_evalMonoidHom_not_irreducible {I : Type*} {H : I → Type*} [Nontrivial I]
    [∀ i, Monoid (H i)] [∀ i, IsDedekindFiniteMonoid (H i)]
    (hex : ∃ j : I, ∃ a : H j, Irreducible a) :
    ∃ (i : I) (f : ∀ k, H k), Irreducible f ∧ ¬Irreducible (Pi.evalMonoidHom H i f) := by
  classical
  obtain ⟨j, a, ha⟩ := hex
  obtain ⟨i, hij⟩ := exists_ne j
  refine ⟨i, piCoordSingle j a, irreducible_piCoordSingle ha, ?_⟩
  change ¬Irreducible (piCoordSingle j a i)
  rw [piCoordSingle_apply_ne hij]
  exact not_irreducible_one

/-- Every canonical projection `Pi.evalMonoidHom H i` from a direct product of Dedekind-finite
monoids preserves irreducibility if and only if `I` has at most one element or no factor `H j`
has any irreducible elements. -/
theorem forall_evalMonoidHom_irreducible_iff {I : Type*} {H : I → Type*}
    [∀ i, Monoid (H i)] [∀ i, IsDedekindFiniteMonoid (H i)] :
    (∀ (i : I) (f : ∀ k, H k), Irreducible f → Irreducible (Pi.evalMonoidHom H i f)) ↔
      Subsingleton I ∨ ∀ (j : I) (a : H j), ¬Irreducible a := by
  constructor
  · intro hall
    by_cases hsub : Subsingleton I
    · exact Or.inl hsub
    · refine Or.inr fun j a ha ↦ ?_
      have : Nontrivial I := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨i, f, hf, hnot⟩ := exists_evalMonoidHom_not_irreducible ⟨j, a, ha⟩
      exact hnot (hall i f hf)
  · rintro (hsub | hno) i f hf <;> obtain ⟨j, hfj, _⟩ := irreducible_pi_iff.mp hf
    · exact Subsingleton.elim j i ▸ hfj
    · exact absurd hfj (hno j (f j))

private lemma list_prod_piCoordSingle_apply {I : Type*} {H : I → Type*} [∀ i, Monoid (H i)]
    [DecidableEq I] (f : ∀ i, H i) :
    ∀ (s : List I), s.Nodup → ∀ i : I,
      ((s.map fun j ↦ piCoordSingle j (f j)).prod : ∀ k, H k) i = if i ∈ s then f i else 1
  | [], _, i => by simp
  | j :: t, hnd, i => by
    obtain ⟨hj_not_mem, ht_nd⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.prod_cons, Pi.mul_apply,
      list_prod_piCoordSingle_apply f t ht_nd i, List.mem_cons]
    by_cases hij : i = j
    · subst hij; simp [piCoordSingle_apply_same, hj_not_mem]
    · simp [piCoordSingle_apply_ne hij, hij]

private lemma exists_irreducible_list_piCoordSingle {I : Type*} {H : I → Type*}
    [∀ i, Monoid (H i)] [∀ i, IsAtomicMulMonoid (H i)] [DecidableEq I] (f : ∀ i, H i) :
    ∀ (s : List I), s ≠ [] → (∀ j ∈ s, ¬IsUnit (f j)) →
      ∃ l : List (∀ i, H i), l ≠ [] ∧ (∀ g ∈ l, Irreducible g) ∧
        l.prod = (s.map fun j ↦ piCoordSingle j (f j)).prod
  | [], hs, _ => absurd rfl hs
  | [j], _, hnu => by
    obtain ⟨lj, hlj_ne, hlj_irr, hlj_prod⟩ :=
      (isAtomicMulMonoid_iff_exists_list (H j)).mp inferInstance (f j) (hnu j List.mem_cons_self)
    refine ⟨lj.map (piCoordSingle j), mt List.map_eq_nil_iff.mp hlj_ne, fun g hg ↦ ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
      exact irreducible_piCoordSingle (hlj_irr a ha)
    · simp [← map_list_prod, hlj_prod]
  | j :: k :: t, _, hnu => by
    obtain ⟨lj, hlj_ne, hlj_irr, hlj_prod⟩ :=
      (isAtomicMulMonoid_iff_exists_list (H j)).mp inferInstance (f j) (hnu j List.mem_cons_self)
    obtain ⟨lt, _, hlt_irr, hlt_prod⟩ :=
      exists_irreducible_list_piCoordSingle f (k :: t) (List.cons_ne_nil _ _)
        (fun m hm ↦ hnu m (List.mem_cons_of_mem j hm))
    refine ⟨lj.map (piCoordSingle j) ++ lt,
      List.append_ne_nil_of_left_ne_nil (mt List.map_eq_nil_iff.mp hlj_ne) lt,
      fun g hg ↦ ?_, ?_⟩
    · rcases List.mem_append.mp hg with hgj | hgt
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hgj
        exact irreducible_piCoordSingle (hlj_irr a ha)
      · exact hlt_irr g hgt
    · rw [List.prod_append, ← map_list_prod, hlj_prod, hlt_prod]
      simp [List.map_cons, List.prod_cons]

/-- Every finite direct product of atomic multiplicative monoids is atomic. -/
theorem isAtomicMulMonoid_pi {I : Type*} [Finite I] (H : I → Type*) [∀ i, Monoid (H i)]
    [∀ i, IsAtomicMulMonoid (H i)] : IsAtomicMulMonoid (∀ i, H i) := by
  classical
  cases nonempty_fintype I
  rw [isAtomicMulMonoid_iff_exists_list]
  intro f hf
  have hnot : ¬∀ i : I, IsUnit (f i) := mt Pi.isUnit_iff.mpr hf
  push Not at hnot
  obtain ⟨j₀, hj₀⟩ := hnot
  let S : Finset I := Finset.univ.filter fun j ↦ ¬IsUnit (f j)
  have hs_ne : S.toList ≠ [] := mt Finset.toList_eq_nil.mp
    (Finset.nonempty_iff_ne_empty.mp ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩)
  have hs_nu : ∀ j ∈ S.toList, ¬IsUnit (f j) := fun j hj ↦
    (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
  obtain ⟨lg, hlg_ne, hlg_irr, hlg_prod⟩ :=
    exists_irreducible_list_piCoordSingle f S.toList hs_ne hs_nu
  let u_raw : ∀ i, H i := fun i ↦ if IsUnit (f i) then f i else 1
  have hu_unit : IsUnit u_raw := Pi.isUnit_iff.mpr fun i ↦ by
    dsimp [u_raw]; split_ifs with hi <;> [exact hi; exact isUnit_one]
  obtain ⟨u, hu_eq⟩ := hu_unit
  cases lg with
  | nil => exact absurd rfl hlg_ne
  | cons g₀ gt =>
    refine ⟨((u : ∀ i, H i) * g₀) :: gt, List.cons_ne_nil _ _, fun g hg ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hg with rfl | hgt
      · exact (irreducible_units_mul u).mpr (hlg_irr g₀ List.mem_cons_self)
      · exact hlg_irr g (List.mem_cons_of_mem g₀ hgt)
    · rw [List.prod_cons, mul_assoc, ← List.prod_cons, hlg_prod, hu_eq]
      ext i
      simp only [Pi.mul_apply, list_prod_piCoordSingle_apply f S.toList S.nodup_toList i,
        Finset.mem_toList, u_raw]
      by_cases hi : IsUnit (f i) <;> simp [S, hi]

private lemma exists_mem_lengthSet_le_of_irreducible_or_isUnit {M : Type*} [Monoid M] :
    ∀ (l : List M), (∀ a ∈ l, Irreducible a ∨ IsUnit a) → ¬IsUnit l.prod →
      ∃ m ∈ Monoid.lengthSet l.prod, m ≤ l.length
  | [], _, hnu => absurd isUnit_one hnu
  | a :: t, hall, hnu => by
    have ha : Irreducible a ∨ IsUnit a := hall a List.mem_cons_self
    have ht : ∀ b ∈ t, Irreducible b ∨ IsUnit b :=
      fun b hb ↦ hall b (List.mem_cons_of_mem a hb)
    simp only [List.prod_cons, List.length_cons] at hnu ⊢
    rcases ha with ha_irr | ha_unit
    · by_cases htu : IsUnit t.prod
      · obtain ⟨u, hu⟩ := htu
        have hirr : Irreducible (a * t.prod) := hu ▸ (irreducible_mul_units u).mpr ha_irr
        exact ⟨1, hirr.lengthSet_eq_singleton_one ▸ Set.mem_singleton 1, Nat.succ_pos t.length⟩
      · obtain ⟨m, hm_mem, hm_le⟩ := exists_mem_lengthSet_le_of_irreducible_or_isUnit t ht htu
        have h1 : 1 ∈ Monoid.lengthSet a := ha_irr.lengthSet_eq_singleton_one ▸ Set.mem_singleton 1
        exact ⟨1 + m, Monoid.add_mem_lengthSet_mul h1 hm_mem, by omega⟩
    · have htu : ¬IsUnit t.prod := fun htu ↦ hnu (ha_unit.mul htu)
      obtain ⟨m, hm_mem, hm_le⟩ := exists_mem_lengthSet_le_of_irreducible_or_isUnit t ht htu
      rw [Monoid.lengthSet_isUnit_mul ha_unit htu]
      exact ⟨m, hm_mem, Nat.le_succ_of_le hm_le⟩

/-- If `H : ℕ → Type*` is a sequence of Dedekind-finite monoids and `x : ∀ k, H k` satisfies
`min L(x k) = k` (`IsLeast (Monoid.lengthSet (x k)) k`) for every `k : ℕ`, then `x` is a non-unit
in `∀ k, H k` that admits no finite factorization into irreducible elements. -/
theorem not_exists_atom_list_prod_eq_of_isLeast_lengthSet {H : ℕ → Type*}
    [∀ k, Monoid (H k)] [∀ k, IsDedekindFiniteMonoid (H k)] (x : ∀ k, H k)
    (hx : ∀ k : ℕ, IsLeast (Monoid.lengthSet (x k)) k) :
    ¬IsUnit x ∧ ¬∃ l : List (∀ k, H k), (∀ g ∈ l, Irreducible g) ∧ l.prod = x := by
  have hnu_pos : ∀ k : ℕ, 1 ≤ k → ¬IsUnit (x k) := fun k hk hu ↦ by
    have hk_mem : k ∈ Monoid.lengthSet (x k) := (hx k).1
    by_cases hx1 : x k = 1
    · rw [hx1, Monoid.lengthSet_one, Set.mem_singleton_iff] at hk_mem; omega
    · rw [hu.lengthSet_eq_empty_of_ne_one hx1] at hk_mem; exact hk_mem
  refine ⟨fun hu ↦ hnu_pos 1 le_rfl (Pi.isUnit_iff.mp hu 1), ?_⟩
  rintro ⟨l, hl_irr, hl_prod⟩
  let k : ℕ := l.length + 1
  let lk : List (H k) := l.map (Pi.evalMonoidHom H k)
  have hlk_prod : lk.prod = x k := by rw [← map_list_prod, hl_prod]; rfl
  have hlk_all : ∀ a ∈ lk, Irreducible a ∨ IsUnit a := by
    intro a ha
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hgj, hother⟩ := irreducible_pi_iff.mp (hl_irr g hg)
    by_cases hkj : k = j
    · subst hkj; exact Or.inl hgj
    · exact Or.inr (hother k hkj)
  obtain ⟨m, hm_mem, hm_le⟩ := exists_mem_lengthSet_le_of_irreducible_or_isUnit lk hlk_all
    (hlk_prod ▸ hnu_pos k (Nat.le_add_left 1 l.length))
  rw [hlk_prod] at hm_mem
  have hk_le_m : k ≤ m := (hx k).2 hm_mem
  have hlen : lk.length = l.length := List.length_map _
  omega

/-- If `H : ℕ → Type*` is a sequence of monoids admitting elements `x k : H k` with minimal
factorization length `k` (`IsLeast (Monoid.lengthSet (x k)) k`) for every `k : ℕ`, then the
infinite direct product `∀ k, H k` is not atomic. -/
theorem not_isAtomicMulMonoid_pi_of_isLeast_lengthSet {H : ℕ → Type*} [∀ k, Monoid (H k)]
    (x : ∀ k, H k) (hx : ∀ k : ℕ, IsLeast (Monoid.lengthSet (x k)) k)
    [∀ k, IsDedekindFiniteMonoid (H k)] : ¬IsAtomicMulMonoid (∀ k, H k) := by
  intro hatom
  obtain ⟨hnu, hno_list⟩ := not_exists_atom_list_prod_eq_of_isLeast_lengthSet x hx
  obtain ⟨l, _, hl_irr, hl_prod⟩ := (isAtomicMulMonoid_iff_exists_list _).mp hatom x hnu
  exact hno_list ⟨l, hl_irr, hl_prod⟩

private lemma lengthSet_multNat (k : ℕ) :
    Monoid.lengthSet (Multiplicative.ofAdd k) = {k} := by
  have h1_irr : Irreducible (Multiplicative.ofAdd (1 : ℕ)) :=
    (irreducible_multNat_iff _).mpr rfl
  have hmap_len : ∀ z : Monoid.AtomicFactorization (Multiplicative ℕ),
      Monoid.atomicFactorizationMap (Multiplicative ℕ) z =
        Multiplicative.ofAdd z.toList.length := by
    intro z
    induction z using FreeMonoid.inductionOn' with
    | one => rfl
    | of_mul a w ih =>
      have ha1 : (a : Multiplicative ℕ) = Multiplicative.ofAdd 1 :=
        (irreducible_multNat_iff a.1).mp a.2
      rw [map_mul, Monoid.atomicFactorizationMap_of, ha1, ih, FreeMonoid.toList_mul,
        FreeMonoid.toList_of]
      simp [← ofAdd_add, Nat.add_comm]
  ext m
  rw [Monoid.mem_lengthSet_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    rw [Monoid.mem_atomicFactorizationsOf_iff, hmap_len] at hz
    exact Multiplicative.ofAdd.injective hz
  · rintro rfl
    let z : Monoid.AtomicFactorization (Multiplicative ℕ) :=
      FreeMonoid.ofList (List.replicate m ⟨Multiplicative.ofAdd 1, h1_irr⟩)
    have hz_len : z.toList.length = m := by simp [z]
    exact ⟨z, Monoid.mem_atomicFactorizationsOf_iff.mpr (by rw [hmap_len, hz_len]), hz_len⟩

/-- The countable direct power `∀ _ : ℕ, Multiplicative ℕ` is not an atomic monoid, even though
each factor `Multiplicative ℕ` is atomic. -/
theorem not_isAtomicMulMonoid_pi_multNat :
    ¬IsAtomicMulMonoid (∀ _ : ℕ, Multiplicative ℕ) :=
  not_isAtomicMulMonoid_pi_of_isLeast_lengthSet (fun k : ℕ ↦ Multiplicative.ofAdd k) fun k ↦ by
    rw [lengthSet_multNat k]; exact isLeast_singleton

end DirectProduct

/-! ### The Product Submonoid `prodSubmonoid` and Its Units and Atoms -/

section ProdSubmonoid

variable {I : Type*} (H : I → Type*) [∀ i, Monoid (H i)]

/-- The set of componentwise unit tuples in the direct product `∀ i, H i`. -/
def prodUnitGenSet : Set (∀ i, H i) := {f | ∀ i, IsUnit (f i)}

/-- Definitional unfolding of `prodUnitGenSet`. -/
theorem prodUnitGenSet_def : prodUnitGenSet H = {f | ∀ i, IsUnit (f i)} := by rfl

variable {H} in
/-- Membership criterion for `prodUnitGenSet H`. -/
@[simp, grind =]
theorem mem_prodUnitGenSet_iff {f : ∀ i, H i} :
    f ∈ prodUnitGenSet H ↔ ∀ i, IsUnit (f i) := by rfl

variable {H} in
/-- A tuple belongs to `prodUnitGenSet H` if and only if it is a unit of `∀ i, H i`. -/
theorem mem_prodUnitGenSet_iff_isUnit {f : ∀ i, H i} :
    f ∈ prodUnitGenSet H ↔ IsUnit f := Pi.isUnit_iff.symm

/-- The set of componentwise irreducible tuples in the direct product `∀ i, H i`. -/
def prodAtomGenSet : Set (∀ i, H i) := {f | ∀ i, Irreducible (f i)}

/-- Definitional unfolding of `prodAtomGenSet`. -/
theorem prodAtomGenSet_def : prodAtomGenSet H = {f | ∀ i, Irreducible (f i)} := by rfl

variable {H} in
/-- Membership criterion for `prodAtomGenSet H`. -/
@[simp, grind =]
theorem mem_prodAtomGenSet_iff {f : ∀ i, H i} :
    f ∈ prodAtomGenSet H ↔ ∀ i, Irreducible (f i) := by rfl

/-- Two-sided absorption of componentwise unit tuples into componentwise atom tuples:
`prodUnitGenSet H * prodAtomGenSet H * prodUnitGenSet H = prodAtomGenSet H`. -/
theorem prodUnitGenSet_mul_prodAtomGenSet_mul_prodUnitGenSet :
    prodUnitGenSet H * prodAtomGenSet H * prodUnitGenSet H = prodAtomGenSet H := by
  refine Set.Subset.antisymm ?_ fun a ha ↦ ?_
  · rintro _ ⟨_, ⟨u, hu, a, ha, rfl⟩, v, hv, rfl⟩ i
    obtain ⟨ui, hui⟩ := hu i; obtain ⟨vi, hvi⟩ := hv i
    change Irreducible (u i * a i * v i)
    rw [← hui, ← hvi]
    exact irreducible_units_mul_units_iff.mp (ha i) ui vi
  · have h1 : (1 : ∀ i, H i) ∈ prodUnitGenSet H := fun _ ↦ isUnit_one
    simpa using Set.mul_mem_mul (Set.mul_mem_mul h1 ha) h1

/-- The submonoid of `∀ i, H i` generated by `prodAtomGenSet H ∪ prodUnitGenSet H`, which forms
the underlying carrier of nonempty products in `AtoMon`. -/
def prodSubmonoid : Submonoid (∀ i, H i) :=
  Submonoid.closure (prodAtomGenSet H ∪ prodUnitGenSet H)

/-- Definitional unfolding of `prodSubmonoid`. -/
theorem prodSubmonoid_def :
    prodSubmonoid H = Submonoid.closure (prodAtomGenSet H ∪ prodUnitGenSet H) := by rfl

/-- Equivalent presentation of `prodSubmonoid H` with `prodUnitGenSet H` listed first. -/
theorem prodSubmonoid_eq_closure_unit_union_atom :
    prodSubmonoid H = Submonoid.closure (prodUnitGenSet H ∪ prodAtomGenSet H) := by
  rw [prodSubmonoid_def, Set.union_comm]

variable {H} in
/-- Every componentwise atom tuple belongs to `prodSubmonoid H`. -/
theorem subset_prodSubmonoid_atom :
    prodAtomGenSet H ⊆ (prodSubmonoid H : Set (∀ i, H i)) :=
  fun _ hf ↦ Submonoid.subset_closure (Or.inl hf)

variable {H} in
/-- Every componentwise unit tuple belongs to `prodSubmonoid H`. -/
theorem subset_prodSubmonoid_unit :
    prodUnitGenSet H ⊆ (prodSubmonoid H : Set (∀ i, H i)) :=
  fun _ hf ↦ Submonoid.subset_closure (Or.inr hf)

private lemma prodUnitGenSet_one_mem : (1 : ∀ i, H i) ∈ prodUnitGenSet H := fun _ ↦ isUnit_one

private lemma prodUnitGenSet_mul_mem {u v : ∀ i, H i} (hu : u ∈ prodUnitGenSet H)
    (hv : v ∈ prodUnitGenSet H) : u * v ∈ prodUnitGenSet H := fun i ↦ (hu i).mul (hv i)

private lemma prodUnitGenSet_inv_exists {u : ∀ i, H i} (hu : u ∈ prodUnitGenSet H) :
    ∃ v ∈ prodUnitGenSet H, u * v = 1 ∧ v * u = 1 := by
  obtain ⟨u₀, rfl⟩ := Pi.isUnit_iff.mpr hu
  exact ⟨((u₀⁻¹ : (∀ i, H i)ˣ) : ∀ i, H i), Pi.isUnit_iff.mp (u₀⁻¹).isUnit,
    Units.mul_inv u₀, Units.inv_mul u₀⟩

private lemma prodUnitGenSet_mul_atom_mem {u a : ∀ i, H i} (hu : u ∈ prodUnitGenSet H)
    (ha : a ∈ prodAtomGenSet H) : u * a ∈ prodAtomGenSet H := fun i ↦ by
  obtain ⟨ui, hui⟩ := hu i
  change Irreducible (u i * a i); rw [← hui]; exact (irreducible_units_mul ui).mpr (ha i)

private lemma prodAtomGenSet_mul_unit_mem {a u : ∀ i, H i} (ha : a ∈ prodAtomGenSet H)
    (hu : u ∈ prodUnitGenSet H) : a * u ∈ prodAtomGenSet H := fun i ↦ by
  obtain ⟨ui, hui⟩ := hu i
  change Irreducible (a i * u i); rw [← hui]; exact (irreducible_mul_units ui).mpr (ha i)

variable {H} in
/-- An element `f : prodSubmonoid H` is a unit of `prodSubmonoid H` if and only if its underlying
tuple lies in `prodUnitGenSet H`. -/
@[simp]
theorem isUnit_prodSubmonoid_iff {f : prodSubmonoid H} :
    IsUnit f ↔ (f : ∀ i, H i) ∈ prodUnitGenSet H := by
  refine ⟨fun hf i ↦ (hf.map (prodSubmonoid H).subtype).map (Pi.evalMonoidHom H i), fun hf ↦ ?_⟩
  obtain ⟨v, hv, hfv, hvf⟩ := prodUnitGenSet_inv_exists H hf
  exact isUnit_iff_exists.mpr ⟨⟨v, subset_prodSubmonoid_unit hv⟩, Subtype.ext hfv, Subtype.ext hvf⟩

variable {H} in
/-- An element `f : ∀ i, H i` of the direct product belongs to `prodSubmonoid H` as a unit if and
only if `f ∈ prodUnitGenSet H`. -/
theorem exists_mem_isUnit_prodSubmonoid_iff {f : ∀ i, H i} :
    (∃ hf : f ∈ prodSubmonoid H, IsUnit (⟨f, hf⟩ : prodSubmonoid H)) ↔ f ∈ prodUnitGenSet H :=
  ⟨fun ⟨_, hu⟩ ↦ isUnit_prodSubmonoid_iff.mp hu,
    fun hf ↦ ⟨subset_prodSubmonoid_unit hf, isUnit_prodSubmonoid_iff.mpr hf⟩⟩

/-- Whenever every `H i` is Dedekind-finite, `prodSubmonoid H` is Dedekind-finite. -/
theorem isDedekindFiniteMonoid_prodSubmonoid [∀ i, IsDedekindFiniteMonoid (H i)] :
    IsDedekindFiniteMonoid (prodSubmonoid H) where
  mul_eq_one_symm {_ _} hxy := Subtype.ext <| funext fun i ↦
    mul_eq_one_symm (congr_fun (congrArg Subtype.val hxy) i)

variable {H} in
/-- Over a nonempty index type `I` of atomic monoids, `f : prodSubmonoid H` is a non-unit if and
only if its underlying tuple is a nonempty finite product of elements of `prodAtomGenSet H`. -/
theorem not_isUnit_prodSubmonoid_iff [Nonempty I] [∀ i, IsAtomicMulMonoid (H i)]
    {f : prodSubmonoid H} :
    ¬IsUnit f ↔
      ∃ l : List (∀ i, H i), l ≠ [] ∧ (∀ a ∈ l, a ∈ prodAtomGenSet H) ∧
        l.prod = (f : ∀ i, H i) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  exact Monoid.not_isUnit_submonoidClosure_union_iff (Pi.evalMonoidHom H i₀)
    (prodUnitGenSet_one_mem H) (fun _ hu _ hv ↦ prodUnitGenSet_mul_mem H hu hv)
    (fun _ hu ↦ prodUnitGenSet_inv_exists H hu)
    (fun _ hu _ ha ↦ prodUnitGenSet_mul_atom_mem H hu ha)
    (fun _ ha _ hu ↦ prodAtomGenSet_mul_unit_mem H ha hu) (fun _ ha ↦ ha i₀)

variable {H} in
/-- Internal list version of `not_isUnit_prodSubmonoid_iff`: `f : prodSubmonoid H` is a non-unit if
and only if `f` is a nonempty finite product in `prodSubmonoid H` of elements from
`prodAtomGenSet H`. -/
theorem not_isUnit_prodSubmonoid_iff_exists_submonoid_list [Nonempty I]
    [∀ i, IsAtomicMulMonoid (H i)] {f : prodSubmonoid H} :
    ¬IsUnit f ↔ ∃ l : List (prodSubmonoid H),
      l ≠ [] ∧ (∀ a ∈ l, (a : ∀ i, H i) ∈ prodAtomGenSet H) ∧ l.prod = f := by
  rw [not_isUnit_prodSubmonoid_iff]
  constructor
  · rintro ⟨l, hl_ne, hlA, hprod⟩
    let ls : List (prodSubmonoid H) :=
      l.pmap (fun a ha ↦ ⟨a, subset_prodSubmonoid_atom ha⟩) hlA
    refine ⟨ls, by simpa [ls] using hl_ne, fun g hg ↦ ?_, Subtype.ext ?_⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_pmap.mp hg; exact hlA a ha
    · simpa [ls, Submonoid.coe_list_prod, List.map_pmap] using hprod
  · rintro ⟨ls, hls_ne, hlsA, rfl⟩
    refine ⟨ls.map Subtype.val, mt List.map_eq_nil_iff.mp hls_ne, fun a ha ↦ ?_,
      ((prodSubmonoid H).coe_list_prod ls).symm⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    exact hlsA g hg

variable {H} in
/-- Over a nonempty index type `I` of atomic monoids, an ambient tuple `f : ∀ i, H i` belongs to
`prodSubmonoid H` as a non-unit if and only if it is a nonempty finite product of elements of
`prodAtomGenSet H`. -/
theorem exists_mem_not_isUnit_prodSubmonoid_iff [Nonempty I] [∀ i, IsAtomicMulMonoid (H i)]
    {f : ∀ i, H i} :
    (∃ hf : f ∈ prodSubmonoid H, ¬IsUnit (⟨f, hf⟩ : prodSubmonoid H)) ↔
      ∃ l : List (∀ i, H i), l ≠ [] ∧ (∀ a ∈ l, a ∈ prodAtomGenSet H) ∧ l.prod = f := by
  refine ⟨fun ⟨_, hnu⟩ ↦ not_isUnit_prodSubmonoid_iff.mp hnu, ?_⟩
  rintro ⟨l, hl_ne, hlA, rfl⟩
  exact ⟨(prodSubmonoid H).list_prod_mem fun a ha ↦ subset_prodSubmonoid_atom (hlA a ha),
    not_isUnit_prodSubmonoid_iff.mpr ⟨l, hl_ne, hlA, rfl⟩⟩

variable {H} in
/-- Over a nonempty index type `I` of atomic monoids, `f : prodSubmonoid H` is irreducible if and
only if its underlying tuple lies in `prodAtomGenSet H`. -/
@[simp]
theorem irreducible_prodSubmonoid_iff [Nonempty I] [∀ i, IsAtomicMulMonoid (H i)]
    {f : prodSubmonoid H} :
    Irreducible f ↔ (f : ∀ i, H i) ∈ prodAtomGenSet H := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  exact Monoid.irreducible_submonoidClosure_union_iff (Pi.evalMonoidHom H i₀)
    (prodUnitGenSet_one_mem H) (fun _ hu _ hv ↦ prodUnitGenSet_mul_mem H hu hv)
    (fun _ hu ↦ prodUnitGenSet_inv_exists H hu)
    (fun _ hu _ ha ↦ prodUnitGenSet_mul_atom_mem H hu ha)
    (fun _ ha _ hu ↦ prodAtomGenSet_mul_unit_mem H ha hu)
    (fun _ hu ↦ hu i₀) (fun _ ha ↦ ha i₀)

variable {H} in
/-- Over a nonempty index type `I` of atomic monoids, an ambient tuple `f : ∀ i, H i` belongs to
`prodSubmonoid H` as an irreducible element if and only if `f ∈ prodAtomGenSet H`. -/
theorem exists_mem_irreducible_prodSubmonoid_iff [Nonempty I] [∀ i, IsAtomicMulMonoid (H i)]
    {f : ∀ i, H i} :
    (∃ hf : f ∈ prodSubmonoid H, Irreducible (⟨f, hf⟩ : prodSubmonoid H)) ↔
      f ∈ prodAtomGenSet H :=
  ⟨fun ⟨_, hirr⟩ ↦ irreducible_prodSubmonoid_iff.mp hirr,
    fun hf ↦ ⟨subset_prodSubmonoid_atom hf, irreducible_prodSubmonoid_iff.mpr hf⟩⟩

/-- Over a nonempty index type `I` of atomic monoids, `prodSubmonoid H` is an atomic monoid. -/
theorem isAtomicMulMonoid_prodSubmonoid [Nonempty I] [∀ i, IsAtomicMulMonoid (H i)] :
    IsAtomicMulMonoid (prodSubmonoid H) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  exact Monoid.isAtomicMulMonoid_submonoidClosure_union (Pi.evalMonoidHom H i₀)
    (prodUnitGenSet_one_mem H) (fun _ hu _ hv ↦ prodUnitGenSet_mul_mem H hu hv)
    (fun _ hu ↦ prodUnitGenSet_inv_exists H hu)
    (fun _ hu _ ha ↦ prodUnitGenSet_mul_atom_mem H hu ha)
    (fun _ ha _ hu ↦ prodAtomGenSet_mul_unit_mem H ha hu)
    (fun _ hu ↦ hu i₀) (fun _ ha ↦ ha i₀)

/-- Scoped `IsAtomicMulMonoid` instance on `prodSubmonoid H` for nonempty `I`. -/
scoped instance instIsAtomicMulMonoidProdSubmonoid [Nonempty I] [∀ i, IsAtomicMulMonoid (H i)] :
    IsAtomicMulMonoid (prodSubmonoid H) := isAtomicMulMonoid_prodSubmonoid H

end ProdSubmonoid

/-! ### Categorical Products in `AtoMon` -/

namespace AtoMon

section Products

variable {I : Type u} (H : I → AtoMon.{u}) [Nonempty I]

/-- The product object of a nonempty family `H : I → AtoMon.{u}` in `AtoMon`, with underlying
carrier `prodSubmonoid (fun i ↦ H i)`. -/
@[expose] def prodObj : AtoMon.{u} where
  carrier := prodSubmonoid fun i ↦ H i
  atomic := isAtomicMulMonoid_prodSubmonoid fun i ↦ H i

/-- Definitional unfolding of `AtoMon.prodObj`. -/
theorem prodObj_def :
    prodObj H =
      { carrier := prodSubmonoid fun i ↦ H i
        atomic := isAtomicMulMonoid_prodSubmonoid fun i ↦ H i } := by rfl

/-- The underlying carrier type of `AtoMon.prodObj H` is `prodSubmonoid (fun i ↦ H i)`. -/
theorem coe_prodObj : (prodObj H : Type u) = ↥(prodSubmonoid fun i ↦ (H i : Type u)) := by rfl

/-- The `i`-th canonical projection `prodObj H ⟶ H i` in `AtoMon`. -/
def prodProj (i : I) : prodObj H ⟶ H i where
  hom' := (Pi.evalMonoidHom (fun j ↦ (H j : Type u)) i).comp
    (prodSubmonoid fun j ↦ (H j : Type u)).subtype
  map_irreducible' {_} hf := (irreducible_prodSubmonoid_iff.mp hf) i

/-- Definitional characterization of the underlying `MonoidHom` of `AtoMon.prodProj`. -/
theorem prodProj_hom_def (i : I) :
    (prodProj H i).hom = (Pi.evalMonoidHom (fun j ↦ (H j : Type u)) i).comp
      (prodSubmonoid fun j ↦ (H j : Type u)).subtype := by rfl

/-- Evaluation of `AtoMon.prodProj H i` on an element `f : prodObj H`. -/
@[simp, grind =]
theorem prodProj_apply (i : I) (f : prodObj H) : prodProj H i f = f.1 i := by rfl

omit [Nonempty I] in
private lemma tuple_mem_prodSubmonoid {X : AtoMon.{u}} (φ : ∀ i, X ⟶ H i) (x : X) :
    (fun i ↦ φ i x) ∈ prodSubmonoid fun i ↦ (H i : Type u) := by
  by_cases hx : IsUnit x
  · exact subset_prodSubmonoid_unit fun i ↦ (φ i).isUnit_map_iff.mpr hx
  · have hprod : ∀ w : List X, (fun i ↦ φ i w.prod) = (w.map fun a i ↦ φ i a).prod := by
      intro w; ext i
      induction w with
      | nil => simp
      | cons a t ih => simp [Hom.map_mul, ih]
    obtain ⟨l, _, hl_irr, rfl⟩ := (isAtomicMulMonoid_iff_exists_list X).mp inferInstance x hx
    rw [hprod l]
    refine (prodSubmonoid fun i ↦ (H i : Type u)).list_prod_mem fun g hg ↦ ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    exact subset_prodSubmonoid_atom fun i ↦ (φ i).map_irreducible (hl_irr a ha)

variable {H} in
/-- The universal cone morphism `X ⟶ prodObj H` induced by a family `φ : ∀ i, X ⟶ H i` of
morphisms in `AtoMon`. -/
def prodLift {X : AtoMon.{u}} (φ : ∀ i, X ⟶ H i) : X ⟶ prodObj H where
  hom' :=
    { toFun := fun x ↦ ⟨fun i ↦ φ i x, tuple_mem_prodSubmonoid H φ x⟩
      map_one' := Subtype.ext <| funext fun i ↦ (φ i).map_one
      map_mul' := fun x y ↦ Subtype.ext <| funext fun i ↦ (φ i).map_mul x y }
  map_irreducible' {_} ha :=
    irreducible_prodSubmonoid_iff.mpr fun i ↦ (φ i).map_irreducible ha

variable {H} in
/-- Coordinate evaluation of `AtoMon.prodLift φ x`. -/
@[simp]
theorem coe_prodLift_apply {X : AtoMon.{u}} (φ : ∀ i, X ⟶ H i) (x : X) (i : I) :
    (prodLift φ x).1 i = φ i x := by rfl

variable {H} in
/-- Definitional unfolding of `AtoMon.prodLift φ x` as a subtype element. -/
theorem prodLift_def {X : AtoMon.{u}} (φ : ∀ i, X ⟶ H i) (x : X) :
    (prodLift φ x).1 = fun i ↦ φ i x := by rfl

variable {H} in
/-- Composing `AtoMon.prodLift φ` with the `i`-th projection recovers `φ i`. -/
@[simp]
theorem prodLift_comp_prodProj {X : AtoMon.{u}} (φ : ∀ i, X ⟶ H i) (i : I) :
    prodLift φ ≫ prodProj H i = φ i := by ext x; rfl

/-- The canonical limit fan for a nonempty family `H : I → AtoMon.{u}`. -/
@[expose] def prodFan : Fan H := Fan.mk (prodObj H) (prodProj H)

/-- Definitional unfolding of `AtoMon.prodFan`. -/
theorem prodFan_def : prodFan H = Fan.mk (prodObj H) (prodProj H) := by rfl

/-- The apex of `AtoMon.prodFan H` is `AtoMon.prodObj H`. -/
@[simp] theorem prodFan_pt : (prodFan H).pt = prodObj H := by rfl

/-- The `i`-th projection of `AtoMon.prodFan H` is `AtoMon.prodProj H i`. -/
@[simp] theorem prodFan_proj (i : I) : (prodFan H).proj i = prodProj H i := by rfl

/-- `AtoMon.prodFan H` exhibits `AtoMon.prodObj H` as the categorical product of the nonempty
family `H` in `AtoMon`. -/
def prodFanIsLimit : IsLimit (prodFan H) :=
  Fan.IsLimit.mk (prodFan H)
    (fun s ↦ prodLift s.proj)
    (fun s j ↦ prodLift_comp_prodProj s.proj j)
    (fun _ m hm ↦ AtoMon.ext fun x ↦ Subtype.ext <| funext fun j ↦
      (prodProj_apply H j (m x)).symm.trans (ConcreteCategory.congr_hom (hm j) x))

end Products

private noncomputable def arbitraryFan {J : Type u} (f : J → AtoMon.{u}) : Fan f := by
  classical
  exact if hJ : Nonempty J then @prodFan J f hJ else
    Fan.mk terminalObj.{u} fun j ↦ (not_nonempty_iff.mp hJ).elim j

private noncomputable def arbitraryFanIsLimit {J : Type u} (f : J → AtoMon.{u}) :
    IsLimit (arbitraryFan f) := by
  classical
  dsimp [arbitraryFan]
  split_ifs with hJ
  · exact @prodFanIsLimit J f hJ
  · have : IsEmpty J := not_nonempty_iff.mp hJ
    exact Fan.IsLimit.mk _ (fun s ↦ terminalObjIsTerminal.from s.pt) (fun _ j ↦ isEmptyElim j)
      (fun _ m _ ↦ terminalObjIsTerminal.hom_ext m _)

/-- The category `AtoMon` admits all small products (nonempty families via `prodObj` and empty
families via `terminalObj`). -/
instance instHasProducts : HasProducts.{u} AtoMon.{u} :=
  hasProducts_of_limit_fans arbitraryFan arbitraryFanIsLimit

end AtoMon

/-! ### Preservation of Cancellation Properties by Products -/

section PreservedProperties

variable {I : Type*} (H : I → Type*) [∀ i, Monoid (H i)]

/-- If every monoid `H i` is acyclic, then `prodSubmonoid H` is acyclic. -/
theorem isAcyclicMonoid_prodSubmonoid [∀ i, IsAcyclicMonoid (H i)] :
    IsAcyclicMonoid (prodSubmonoid H) where
  isUnit_of_mul_eq_self x y z hxyz := by
    have hcoord : ∀ i : I, IsUnit ((y : ∀ j, H j) i) ∧ IsUnit ((z : ∀ j, H j) i) := fun i ↦
      IsAcyclicMonoid.isUnit_of_mul_eq_self (x.1 i) (y.1 i) (z.1 i)
        (congr_fun (congrArg Subtype.val hxyz) i)
    exact ⟨isUnit_prodSubmonoid_iff.mpr fun i ↦ (hcoord i).1,
      isUnit_prodSubmonoid_iff.mpr fun i ↦ (hcoord i).2⟩

/-- Scoped `IsAcyclicMonoid` instance on `prodSubmonoid H`. -/
scoped instance instIsAcyclicMonoidProdSubmonoid [∀ i, IsAcyclicMonoid (H i)] :
    IsAcyclicMonoid (prodSubmonoid H) := isAcyclicMonoid_prodSubmonoid H

/-- If every monoid `H i` is unit-cancellative, then `prodSubmonoid H` is unit-cancellative. -/
theorem isUnitCancellativeMonoid_prodSubmonoid [∀ i, IsUnitCancellativeMonoid (H i)] :
    IsUnitCancellativeMonoid (prodSubmonoid H) where
  isUnit_of_mul_eq_left x y hxy := isUnit_prodSubmonoid_iff.mpr fun i ↦
    IsUnitCancellativeMonoid.isUnit_of_mul_eq_left (x.1 i) (y.1 i)
      (congr_fun (congrArg Subtype.val hxy) i)
  isUnit_of_mul_eq_right x y hyx := isUnit_prodSubmonoid_iff.mpr fun i ↦
    IsUnitCancellativeMonoid.isUnit_of_mul_eq_right (x.1 i) (y.1 i)
      (congr_fun (congrArg Subtype.val hyx) i)

/-- Scoped `IsUnitCancellativeMonoid` instance on `prodSubmonoid H`. -/
scoped instance instIsUnitCancellativeMonoidProdSubmonoid
    [∀ i, IsUnitCancellativeMonoid (H i)] :
    IsUnitCancellativeMonoid (prodSubmonoid H) := isUnitCancellativeMonoid_prodSubmonoid H

/-- If every monoid `H i` is cancellative, then `prodSubmonoid H` is cancellative. -/
theorem isCancelMul_prodSubmonoid [∀ i, IsCancelMul (H i)] :
    IsCancelMul (prodSubmonoid H) where
  mul_left_cancel _ _ _ habc := Subtype.ext <| funext fun i ↦
    mul_left_cancel (congr_fun (congrArg Subtype.val habc) i)
  mul_right_cancel _ _ _ habc := Subtype.ext <| funext fun i ↦
    mul_right_cancel (congr_fun (congrArg Subtype.val habc) i)

namespace AtoMon

/-- Nonempty products in `AtoMon` preserve acyclicity. -/
theorem isAcyclicMonoid_prodObj {J : Type u} (F : J → AtoMon.{u}) [Nonempty J]
    [∀ j, IsAcyclicMonoid (F j)] : IsAcyclicMonoid (prodObj F) :=
  isAcyclicMonoid_prodSubmonoid fun j ↦ F j

/-- Nonempty products in `AtoMon` preserve unit-cancellativity. -/
theorem isUnitCancellativeMonoid_prodObj {J : Type u} (F : J → AtoMon.{u}) [Nonempty J]
    [∀ j, IsUnitCancellativeMonoid (F j)] : IsUnitCancellativeMonoid (prodObj F) :=
  isUnitCancellativeMonoid_prodSubmonoid fun j ↦ F j

/-- Nonempty products in `AtoMon` preserve cancellativity. -/
theorem isCancelMul_prodObj {J : Type u} (F : J → AtoMon.{u}) [Nonempty J]
    [∀ j, IsCancelMul (F j)] : IsCancelMul (prodObj F) :=
  isCancelMul_prodSubmonoid fun j ↦ F j

end AtoMon

end PreservedProperties

/-! ### Arithmetical Invariants of Products -/

section LengthInvariants

variable {I : Type*} {H : I → Type*} [Nonempty I] [∀ i, Monoid (H i)]
  [∀ i, IsAtomicMulMonoid (H i)]

private lemma mem_prodSubmonoid_and_mem_lengthSet_of_forall_mem
    (x : ∀ i, H i) (n : ℕ) (hn : ∀ i : I, n ∈ Monoid.lengthSet (x i)) :
    ∃ hx : x ∈ prodSubmonoid H, n ∈ Monoid.lengthSet (⟨x, hx⟩ : prodSubmonoid H) := by
  classical
  have hex : ∀ i : I, ∃ z : Monoid.AtomicFactorization (H i),
      Monoid.atomicFactorizationMap (H i) z = x i ∧ z.toList.length = n := fun i ↦ by
    obtain ⟨z, hz, hlen⟩ := Monoid.mem_lengthSet_iff.mp (hn i)
    exact ⟨z, Monoid.mem_atomicFactorizationsOf_iff.mp hz, hlen⟩
  choose z hz_eval hz_len using hex
  let α_raw : Fin n → ∀ i, H i := fun k i ↦ ((z i).toList[k.1]'(by rw [hz_len i]; exact k.2)).1
  have hα_mem : ∀ k : Fin n, α_raw k ∈ prodAtomGenSet H :=
    fun k i ↦ ((z i).toList[k.1]'(by rw [hz_len i]; exact k.2)).2
  have hprod_eq : (List.ofFn α_raw).prod = x := by
    ext i
    have hi_prod : ((List.ofFn α_raw).prod : ∀ j, H j) i =
        (List.ofFn fun k : Fin n ↦ α_raw k i).prod := by
      change Pi.evalMonoidHom H i (List.ofFn α_raw).prod =
        (List.ofFn fun k : Fin n ↦ α_raw k i).prod
      rw [map_list_prod, List.map_ofFn]; rfl
    have hcast : (List.ofFn fun k : Fin n ↦ α_raw k i) = (z i).toList.map Subtype.val := by
      have hlen_i : (z i).toList.length = n := hz_len i
      subst hlen_i; exact List.ofFn_getElem_eq_map (z i).toList Subtype.val
    rw [hi_prod, hcast, ← Monoid.atomicFactorizationMap_apply, hz_eval i]
  have hx_mem : x ∈ prodSubmonoid H := by
    rw [← hprod_eq]
    exact (prodSubmonoid H).list_prod_mem fun g hg ↦ by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hg; exact subset_prodSubmonoid_atom (hα_mem k)
  let α : Fin n → {g : prodSubmonoid H // Irreducible g} := fun k ↦
    ⟨⟨α_raw k, subset_prodSubmonoid_atom (hα_mem k)⟩, irreducible_prodSubmonoid_iff.mpr (hα_mem k)⟩
  let w : Monoid.AtomicFactorization (prodSubmonoid H) := FreeMonoid.ofList (List.ofFn α)
  refine ⟨hx_mem, w, ?_, by simp [w]⟩
  rw [Monoid.mem_atomicFactorizationsOf_iff, Monoid.atomicFactorizationMap_apply]
  apply Subtype.ext
  have hcoe : (((w.toList.map Subtype.val).prod : prodSubmonoid H) : ∀ i, H i) =
      (List.ofFn α_raw).prod := by simp only [w, Submonoid.coe_list_prod, List.map_ofFn]; rfl
  rw [hcoe, hprod_eq]

/-- For every `f : prodSubmonoid H`, the length set of `f` in `prodSubmonoid H` equals the
intersection of the componentwise length sets `Monoid.lengthSet ((f : ∀ i, H i) i)`. -/
theorem lengthSet_prodSubmonoid (f : prodSubmonoid H) :
    Monoid.lengthSet f = ⋂ i : I, Monoid.lengthSet ((f : ∀ i, H i) i) := by
  ext n
  rw [Set.mem_iInter]
  constructor
  · rintro ⟨z, hz, rfl⟩ i
    rw [Monoid.mem_atomicFactorizationsOf_iff] at hz
    let projAtom : {g : prodSubmonoid H // Irreducible g} → {a : H i // Irreducible a} :=
      fun g ↦ ⟨(g.1 : ∀ j, H j) i, irreducible_prodSubmonoid_iff.mp g.2 i⟩
    have hmap_eval : ∀ w : Monoid.AtomicFactorization (prodSubmonoid H),
        Monoid.atomicFactorizationMap (H i) (FreeMonoid.map projAtom w) =
          (Monoid.atomicFactorizationMap (prodSubmonoid H) w).1 i := by
      intro w
      induction w using FreeMonoid.inductionOn' with
      | one => rfl
      | of_mul g v ih =>
        simp only [map_mul, FreeMonoid.map_of, Monoid.atomicFactorizationMap_of,
          Submonoid.coe_mul, Pi.mul_apply, projAtom]
        rw [ih]
    exact ⟨FreeMonoid.map projAtom z,
      Monoid.mem_atomicFactorizationsOf_iff.mpr (hz ▸ hmap_eval z), by simp⟩
  · intro hn
    exact (mem_prodSubmonoid_and_mem_lengthSet_of_forall_mem (f : ∀ i, H i) n hn).2

variable (H) in
/-- The system of length sets of `prodSubmonoid H` consists of all nonempty intersections
`⋂ i, L_fam i` of families `L_fam i ∈ Monoid.lengthSetSystem (H i)`. -/
theorem lengthSetSystem_prodSubmonoid :
    Monoid.lengthSetSystem (prodSubmonoid H) =
      {L : Set ℕ | ∃ L_fam : I → Set ℕ,
        (∀ i : I, L_fam i ∈ Monoid.lengthSetSystem (H i)) ∧ L = ⋂ i : I, L_fam i} \ {∅} := by
  classical
  ext L
  simp only [Monoid.mem_lengthSetSystem_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, ← Set.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨⟨f, rfl⟩, hne⟩
    refine ⟨⟨fun i ↦ Monoid.lengthSet ((f : ∀ j, H j) i), fun i ↦ ?_,
      lengthSet_prodSubmonoid f⟩, hne⟩
    obtain ⟨n, hn⟩ := hne
    rw [lengthSet_prodSubmonoid, Set.mem_iInter] at hn
    exact ⟨⟨(f : ∀ j, H j) i, rfl⟩, ⟨n, hn i⟩⟩
  · rintro ⟨⟨L_fam, hL_fam, rfl⟩, ⟨n₀, hn₀⟩⟩
    choose x hx using fun i : I ↦ (hL_fam i).1
    have hn₀_all : ∀ i : I, n₀ ∈ Monoid.lengthSet (x i) :=
      fun i ↦ hx i ▸ Set.mem_iInter.mp hn₀ i
    obtain ⟨hx_mem, _⟩ := mem_prodSubmonoid_and_mem_lengthSet_of_forall_mem x n₀ hn₀_all
    exact ⟨⟨⟨x, hx_mem⟩, (Set.iInter_congr hx).trans (lengthSet_prodSubmonoid ⟨x, hx_mem⟩).symm⟩,
      ⟨n₀, hn₀⟩⟩

variable (H) in
/-- For every `k : ℕ`, the union of length sets containing `k` in `prodSubmonoid H` equals the
intersection of the corresponding unions `Monoid.unionOfLengthSets (H i) k`. -/
theorem unionOfLengthSets_prodSubmonoid (k : ℕ) :
    Monoid.unionOfLengthSets (prodSubmonoid H) k =
      ⋂ i : I, Monoid.unionOfLengthSets (H i) k := by
  classical
  ext n
  simp only [Monoid.mem_unionOfLengthSets_iff, Set.mem_iInter,
    lengthSetSystem_prodSubmonoid H, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨⟨L_fam, hL_fam, rfl⟩, _⟩, hk, hn⟩ i
    exact ⟨L_fam i, hL_fam i, Set.mem_iInter.mp hk i, Set.mem_iInter.mp hn i⟩
  · intro hall
    choose L_fam hL_fam hk_mem hn_mem using hall
    have hk_inter : k ∈ ⋂ i : I, L_fam i := Set.mem_iInter.mpr hk_mem
    have hn_inter : n ∈ ⋂ i : I, L_fam i := Set.mem_iInter.mpr hn_mem
    exact ⟨⋂ i : I, L_fam i,
      ⟨⟨L_fam, hL_fam, rfl⟩, Set.nonempty_iff_ne_empty.mp ⟨k, hk_inter⟩⟩, hk_inter, hn_inter⟩

end LengthInvariants

namespace AtoMon

section ProdObjLengthInvariants

variable {I : Type u} (H : I → AtoMon.{u}) [Nonempty I]

/-- Length-set intersection formula for elements of `AtoMon.prodObj H`. -/
theorem lengthSet_prodObj (f : prodObj H) :
    Monoid.lengthSet f = ⋂ i : I, Monoid.lengthSet (prodProj H i f) :=
  lengthSet_prodSubmonoid f

/-- System of length sets of `AtoMon.prodObj H`. -/
theorem lengthSetSystem_prodObj :
    Monoid.lengthSetSystem (prodObj H) =
      {L : Set ℕ | ∃ L_fam : I → Set ℕ,
        (∀ i : I, L_fam i ∈ Monoid.lengthSetSystem (H i)) ∧ L = ⋂ i : I, L_fam i} \ {∅} :=
  lengthSetSystem_prodSubmonoid fun i ↦ H i

/-- Unions of length sets containing `k` in `AtoMon.prodObj H`. -/
theorem unionOfLengthSets_prodObj (k : ℕ) :
    Monoid.unionOfLengthSets (prodObj H) k =
      ⋂ i : I, Monoid.unionOfLengthSets (H i) k :=
  unionOfLengthSets_prodSubmonoid (fun i ↦ H i) k

end ProdObjLengthInvariants

end AtoMon

end Papers.arxiv_2502_06610
