module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Heering, Vladislav Taranchuk,
   "Line-parallelisms of PG$(n, 2)$ from Preparata-like codes", arXiv:2508.19901,
   https://arxiv.org/abs/2508.19901. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.CrookedFunction
public import PaperLib.LinearAlgebra.Projectivization.Parallelism

/-!
# Explicit Crooked Coloring and Induced Line-Parallelisms

This module formalizes Section 4 of Philipp Heering and Vladislav Taranchuk, *Line-parallelisms of
$\mathrm{PG}(n, 2)$ from Preparata-like codes* (`arXiv:2508.19901`):

1. **Crooked coloring function (`Papers.arxiv_2508_19901.crookedColoring`)**: for a function
   $f : F \to F$ on a finite field $F$ of characteristic $2$, the symmetric map
   $c_f((x, x_1), (y, y_1)) = f(x + y) + f(x) + f(y) + f(x_1 y + y_1 x)$ on the product
   $(F \times \mathbb{F}_2) \times (F \times \mathbb{F}_2)$
   (Definition 1.6 `\label{D: coloring via f}`).
2. **Zero characterization and well-defined line coloring (`crookedColoring_eq_zero_iff`,
   `crookedLineColoring`)**: $c_f((x, x_1), (y, y_1)) = 0$ if and only if $(x, x_1) = 0$,
   $(y, y_1) = 0$, or $(x, x_1) = (y, y_1)$, so $c_f$ descends to a
   well-defined coloring of `Projectivization.Line (ZMod 2) (F × ZMod 2)` taking values in
   $F \setminus \{0\}$.
3. **Induced line-parallelism (`crookedParallelism`, `isLineParallelism_crookedParallelism`)**:
   distinct intersecting lines receive distinct $c_f$-colors, so the color classes form a
   `Projectivization.IsLineParallelism` $\Pi_f$ of $\mathbb{P}(F \times \mathbb{F}_2)$
   (Theorem 1.7 `\label{T: c_f is parallelism}`).

## Main declarations

* `Papers.arxiv_2508_19901.crookedColoring`: explicit coloring function $c_f$.
* `Papers.arxiv_2508_19901.crookedColoring_eq_zero_iff`: Lemma 4.1 `\label{L: c_f is 0}`.
* `Papers.arxiv_2508_19901.crookedLineColoring`: Lemma 4.2 `\label{L: c_f is coloring of lines}`.
* `Papers.arxiv_2508_19901.crookedParallelism`: color-class parallelism $\Pi_f$.
* `Papers.arxiv_2508_19901.isLineParallelism_crookedParallelism`: Theorem 1.7.

## Source correspondence

* Definition 1.6 `\label{D: coloring via f}` (lines 251–255, 480–482): `crookedColoring`.
* Lemma 4.1 `\label{L: c_f is 0}` (lines 487–501): `crookedColoring_eq_zero_iff`.
* Lemma 4.2 `\label{L: c_f is coloring of lines}` (lines 503–516): `crookedColoring_add_left`,
  `crookedLineColoring`.
* Notation 4.3 `\HH` (lines 522–524): `specialHyperplane`.
* Theorem 1.7 `\label{T: c_f is parallelism}` (lines 259–261, 530–566): `crookedParallelism`,
  `isLineParallelism_crookedParallelism`.

## Formalization Notes

None for the results in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2508_19901

open Projectivization
open scoped LinearAlgebra.Projectivization

section Coloring

variable {F : Type*} [Field F] [CharP F 2]

private lemma zmodTwo_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

private lemma two_eq_zero_field : (2 : F) = 0 :=
  CharTwo.two_eq_zero

/-- The crooked coloring map $c_f((x, x_1), (y, y_1)) = f(x + y) + f(x) + f(y) + f(x_1 y + y_1 x)$
on $(F \times \mathbb{F}_2) \times (F \times \mathbb{F}_2)$. -/
@[expose]
def crookedColoring (f : F → F) (p q : F × ZMod 2) : F :=
  f (p.1 + q.1) + f p.1 + f q.1 + f ((if p.2 = 0 then 0 else q.1) + (if q.2 = 0 then 0 else p.1))

omit [CharP F 2] in
/-- Definitional unfolding of `crookedColoring`. -/
lemma crookedColoring_def (f : F → F) (p q : F × ZMod 2) :
    crookedColoring f p q =
      f (p.1 + q.1) + f p.1 + f q.1 +
        f ((if p.2 = 0 then 0 else q.1) + (if q.2 = 0 then 0 else p.1)) :=
  rfl

omit [CharP F 2] in
/-- Evaluation of `crookedColoring f (x, x₁) (y, y₁)`. -/
lemma crookedColoring_apply (f : F → F) (x y : F) (x₁ y₁ : ZMod 2) :
    crookedColoring f (x, x₁) (y, y₁) =
      f (x + y) + f x + f y + f ((if x₁ = 0 then 0 else y) + (if y₁ = 0 then 0 else x)) :=
  rfl

omit [CharP F 2] in
/-- Symmetry of `crookedColoring`: $c_f(p, q) = c_f(q, p)$. -/
lemma crookedColoring_symm (f : F → F) (p q : F × ZMod 2) :
    crookedColoring f p q = crookedColoring f q p := by
  simp only [crookedColoring_def]
  rw [add_comm p.1 q.1, add_comm (f (q.1 + p.1) + f p.1) (f q.1)]
  congr 1
  · ring
  · rw [add_comm (if p.2 = 0 then 0 else q.1)]

omit [CharP F 2] in
/-- On the special hyperplane $F \times \{0\}$, `crookedColoring` reduces to
`FiniteField.crookedBilin` when $f(0) = 0$. -/
@[simp]
lemma crookedColoring_zero_zero {f : F → F} (hf0 : f 0 = 0) (x y : F) :
    crookedColoring f (x, 0) (y, 0) = FiniteField.crookedBilin f x y := by
  simp [crookedColoring_apply, FiniteField.crookedBilin_apply, hf0]
  ring

/-- Between $(x, 0)$ and $(y, 1)$, `crookedColoring` evaluates to $D_x f(y) = f(y + x) + f(y)$. -/
@[simp]
lemma crookedColoring_zero_one (f : F → F) (x y : F) :
    crookedColoring f (x, 0) (y, 1) = f (x + y) + f y := by
  simp only [crookedColoring_apply, ↓reduceIte, one_ne_zero, zero_add]
  linear_combination f x * two_eq_zero_field (F := F)

/-- Between $(x, 1)$ and $(y, 0)$, `crookedColoring` evaluates to $f(x + y) + f(x)$. -/
@[simp]
lemma crookedColoring_one_zero (f : F → F) (x y : F) :
    crookedColoring f (x, 1) (y, 0) = f (x + y) + f x := by
  rw [crookedColoring_symm, crookedColoring_zero_one, add_comm x y]

/-- Between $(x, 1)$ and $(y, 1)$, `crookedColoring` evaluates to $f(x) + f(y)$. -/
@[simp]
lemma crookedColoring_one_one (f : F → F) (x y : F) :
    crookedColoring f (x, 1) (y, 1) = f x + f y := by
  simp only [crookedColoring_apply, one_ne_zero, ↓reduceIte]
  have hxy : y + x = x + y := add_comm y x
  rw [hxy]
  linear_combination f (x + y) * two_eq_zero_field (F := F)

/-- Collinear invariance of `crookedColoring`: $c_f(p, p + q) = c_f(p, q)$. -/
lemma crookedColoring_add_right (f : F → F) (p q : F × ZMod 2) :
    crookedColoring f p (p + q) = crookedColoring f p q := by
  rcases p with ⟨x, x₁⟩
  rcases q with ⟨y, y₁⟩
  rcases zmodTwo_cases x₁ with rfl | rfl <;> rcases zmodTwo_cases y₁ with rfl | rfl <;>
    simp only [Prod.mk_add_mk, crookedColoring_apply]
  · simp [CharTwo.add_cancel_left]
    ring
  · have h01 : (0 : ZMod 2) + 1 = 1 := by decide
    simp [h01, CharTwo.add_cancel_left]
    ring
  · have h10 : (1 : ZMod 2) + 0 = 1 := by decide
    simp only [h10, CharTwo.add_cancel_left, one_ne_zero, ↓reduceIte, add_zero]
    have h2 : x + y + x = y := by
      rw [add_comm (x + y) x]
      exact CharTwo.add_cancel_left x y
    rw [h2]
    ring
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h11, CharTwo.add_cancel_left]
    ring

/-- Collinear invariance in the first argument: $c_f(p + q, q) = c_f(p, q)$. -/
lemma crookedColoring_add_left (f : F → F) (p q : F × ZMod 2) :
    crookedColoring f (p + q) q = crookedColoring f p q := by
  rw [crookedColoring_symm f (p + q) q, add_comm p q, crookedColoring_add_right,
    crookedColoring_symm]

/-- **Zero characterization of `crookedColoring`**: for a crooked function $f : F \to F$ over a
finite field of characteristic $2$, $c_f(p, q) = 0$ if and only if $p = 0$, $q = 0$, or
$p = q$. -/
theorem crookedColoring_eq_zero_iff [Finite F] {f : F → F} (hf : FiniteField.IsCrooked f)
    (p q : F × ZMod 2) :
    crookedColoring f p q = 0 ↔ p = 0 ∨ q = 0 ∨ p = q := by
  rcases p with ⟨x, x₁⟩
  rcases q with ⟨y, y₁⟩
  constructor
  · intro h
    rcases zmodTwo_cases x₁ with rfl | rfl <;> rcases zmodTwo_cases y₁ with rfl | rfl
    · rw [crookedColoring_zero_zero hf.map_zero, FiniteField.crookedBilin_apply] at h
      by_cases hx : x = 0
      · exact Or.inl (Prod.ext hx rfl)
      · by_cases hy : y = 0
        · exact Or.inr (Or.inl (Prod.ext hy rfl))
        · by_cases hxy : x = y
          · exact Or.inr (Or.inr (Prod.ext hxy rfl))
          · exfalso
            have hapn := (FiniteField.isAPN_iff_forall_ne f).mp hf.isAPN y hy x 0
            have hdiff : f (x + y) + f x = f (0 + y) + f 0 := by
              rw [zero_add, hf.map_zero, add_zero]
              linear_combination h - f y * two_eq_zero_field (F := F)
            rcases hapn hdiff with hx0 | hxy'
            · exact hx hx0.symm
            · have hxy0 : x + y = 0 := by simpa using hxy'.symm
              exact hxy (CharTwo.add_eq_zero.mp hxy0)
    · rw [crookedColoring_zero_one] at h
      have hxy : x + y = y := hf.injective (CharTwo.add_eq_zero.mp h)
      have hx : x = 0 := by simpa using congrArg (· - y) hxy
      exact Or.inl (Prod.ext hx rfl)
    · rw [crookedColoring_one_zero] at h
      have hxy : x + y = x := hf.injective (CharTwo.add_eq_zero.mp h)
      have hy : y = 0 := by simpa using congrArg (· - x) hxy
      exact Or.inr (Or.inl (Prod.ext hy rfl))
    · rw [crookedColoring_one_one] at h
      exact Or.inr (Or.inr (Prod.ext (hf.injective (CharTwo.add_eq_zero.mp h)) rfl))
  · rintro (h | h | h)
    · rw [h]
      simp [crookedColoring_def, hf.map_zero, CharTwo.add_self_eq_zero]
    · rw [h]
      simp [crookedColoring_def, hf.map_zero, CharTwo.add_self_eq_zero]
    · rw [h]
      simp [crookedColoring_def, hf.map_zero, CharTwo.add_self_eq_zero]

end Coloring

section LineParallelism

variable {F : Type*} [Field F] [CharP F 2] [Module (ZMod 2) F]

omit [Module (ZMod 2) F] in
private lemma prod_add_self (p : F × ZMod 2) : p + p = 0 := by
  rcases p with ⟨x, b⟩
  ext
  · exact CharTwo.add_self_eq_zero x
  · dsimp; revert b; decide

/-- Exact evaluation of `crookedColoring` on any two distinct points of a projective line
$L \in \mathrm{PG}(\mathbb{F}_2, F \times \mathbb{F}_2)$: independent of the chosen pair
of distinct nonzero vectors on $L$. -/
lemma crookedColoring_eq_of_mem_line {f : F → F}
    {L : Projectivization.Line (ZMod 2) (F × ZMod 2)}
    {p q p' q' : F × ZMod 2} {hp : p ≠ 0} {hq : q ≠ 0} {hp' : p' ≠ 0} {hq' : q' ≠ 0}
    (hpL : Projectivization.mk (ZMod 2) p hp ∈ L)
    (hqL : Projectivization.mk (ZMod 2) q hq ∈ L)
    (hp'L : Projectivization.mk (ZMod 2) p' hp' ∈ L)
    (hq'L : Projectivization.mk (ZMod 2) q' hq' ∈ L)
    (hpq : p ≠ q) (hp'q' : p' ≠ q') :
    crookedColoring f p q = crookedColoring f p' q' := by
  have hmk : Projectivization.mk (ZMod 2) p hp ≠ Projectivization.mk (ZMod 2) q hq :=
    mt (zmodTwo_mk_eq_mk_iff p q hp hq).mp hpq
  have hL : L = lineOfPoints hmk := lineOfPoints_unique hmk hpL hqL
  have hp'_mem : p' = p ∨ p' = q ∨ p' = p + q := by
    rw [hL] at hp'L
    exact (zmodTwo_mem_lineOfPoints_iff hp hq hp' hmk).mp hp'L
  have hq'_mem : q' = p ∨ q' = q ∨ q' = p + q := by
    rw [hL] at hq'L
    exact (zmodTwo_mem_lineOfPoints_iff hp hq hq' hmk).mp hq'L
  rcases hp'_mem with hpp | hpq' | hpadd <;> rcases hq'_mem with hqp | hqq | hqadd
  · exact absurd (hpp.trans hqp.symm) hp'q'
  · rw [hpp, hqq]
  · rw [hpp, hqadd]; exact (crookedColoring_add_right f p q).symm
  · rw [hpq', hqp]; exact (crookedColoring_symm f q p).symm
  · exact absurd (hpq'.trans hqq.symm) hp'q'
  · rw [hpq', hqadd, add_comm p q, crookedColoring_add_right, crookedColoring_symm f q p]
  · rw [hpadd, hqp, add_comm p q, crookedColoring_add_left, crookedColoring_symm f q p]
  · rw [hpadd, hqq, crookedColoring_add_left]
  · exact absurd (hpadd.trans hqadd.symm) hp'q'

/-- For a crooked function $f : F \to F$, `crookedColoring f` descends to a well-defined map from
`Projectivization.Line (ZMod 2) (F × ZMod 2)` to `{ c : F // c ≠ 0 }`. -/
noncomputable def crookedLineColoring [Finite F] {f : F → F} (hf : FiniteField.IsCrooked f)
    (L : Projectivization.Line (ZMod 2) (F × ZMod 2)) : { c : F // c ≠ 0 } := by
  classical
  have hfin : Module.Finite (ZMod 2) L.1.submodule :=
    Module.finite_of_finrank_eq_succ L.isLine'
  let b : Module.Basis (Fin 2) (ZMod 2) L.1.submodule :=
    Module.finBasisOfFinrankEq (ZMod 2) L.1.submodule L.isLine'
  let p : F × ZMod 2 := (b 0 : F × ZMod 2)
  let q : F × ZMod 2 := (b 1 : F × ZMod 2)
  have hp : p ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 0)
  have hq : q ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 1)
  have hpq : p ≠ q := Subtype.coe_injective.ne (b.injective.ne (by decide))
  refine ⟨crookedColoring f p q, fun h0 ↦ ?_⟩
  rcases (crookedColoring_eq_zero_iff hf p q).mp h0 with hp0 | hq0 | hpq0
  · exact hp hp0
  · exact hq hq0
  · exact hpq hpq0

/-- Evaluation of `crookedLineColoring` on any two distinct nonzero vectors lying on $L$. -/
@[simp]
lemma crookedLineColoring_coe_of_mem [Finite F] {f : F → F} (hf : FiniteField.IsCrooked f)
    {L : Projectivization.Line (ZMod 2) (F × ZMod 2)}
    {p q : F × ZMod 2} {hp : p ≠ 0} {hq : q ≠ 0}
    (hpL : Projectivization.mk (ZMod 2) p hp ∈ L)
    (hqL : Projectivization.mk (ZMod 2) q hq ∈ L)
    (hpq : p ≠ q) :
    (crookedLineColoring hf L).1 = crookedColoring f p q := by
  classical
  dsimp only [crookedLineColoring]
  have hfin : Module.Finite (ZMod 2) L.1.submodule :=
    Module.finite_of_finrank_eq_succ L.isLine'
  let b : Module.Basis (Fin 2) (ZMod 2) L.1.submodule :=
    Module.finBasisOfFinrankEq (ZMod 2) L.1.submodule L.isLine'
  let p₀ : F × ZMod 2 := (b 0 : F × ZMod 2)
  let q₀ : F × ZMod 2 := (b 1 : F × ZMod 2)
  have hp₀ : p₀ ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 0)
  have hq₀ : q₀ ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 1)
  have hp₀q₀ : p₀ ≠ q₀ := Subtype.coe_injective.ne (b.injective.ne (by decide))
  have hp₀L : Projectivization.mk (ZMod 2) p₀ hp₀ ∈ L :=
    (Subspace.mem_submodule_iff L.1 hp₀).mp (b 0).2
  have hq₀L : Projectivization.mk (ZMod 2) q₀ hq₀ ∈ L :=
    (Subspace.mem_submodule_iff L.1 hq₀).mp (b 1).2
  exact crookedColoring_eq_of_mem_line hp₀L hq₀L hpL hqL hp₀q₀ hpq

/-- Evaluation of `crookedLineColoring` on `lineOfPoints hpq`. -/
@[simp]
lemma crookedLineColoring_coe_lineOfPoints [Finite F] {f : F → F}
    (hf : FiniteField.IsCrooked f) {p q : F × ZMod 2} {hp : p ≠ 0} {hq : q ≠ 0}
    (hpq : Projectivization.mk (ZMod 2) p hp ≠ Projectivization.mk (ZMod 2) q hq) :
    (crookedLineColoring hf (lineOfPoints hpq)).1 = crookedColoring f p q := by
  refine crookedLineColoring_coe_of_mem hf (mem_lineOfPoints_left hpq)
    (mem_lineOfPoints_right hpq) ?_
  intro heq
  exact hpq ((zmodTwo_mk_eq_mk_iff p q hp hq).mpr heq)

end LineParallelism

/-- The special hyperplane $\mathcal{H} \subset \mathbb{P}(\mathbb{F}_2, F \times \mathbb{F}_2)$
consisting of projective points represented by vectors $(x, 0) \in F \times \{0\}$. -/
@[expose]
noncomputable def specialHyperplane (F : Type*) [AddCommGroup F] [Module (ZMod 2) F] :
    Projectivization.Subspace (ZMod 2) (F × ZMod 2) :=
  (LinearMap.snd (ZMod 2) F (ZMod 2)).ker.projectivization

/-- Definitional unfolding of `specialHyperplane`. -/
lemma specialHyperplane_def (F : Type*) [AddCommGroup F] [Module (ZMod 2) F] :
    specialHyperplane F = (LinearMap.snd (ZMod 2) F (ZMod 2)).ker.projectivization :=
  rfl

section SpecialHyperplane

variable {F : Type*} [Field F] [CharP F 2] [Module (ZMod 2) F]

omit [CharP F 2] in
/-- Membership in `specialHyperplane` characterizes vectors with second coordinate `0`. -/
@[simp]
lemma mem_specialHyperplane_iff (p : F × ZMod 2) (hp : p ≠ 0) :
    Projectivization.mk (ZMod 2) p hp ∈ specialHyperplane F ↔ p.2 = 0 := by
  rw [specialHyperplane, mem_projectivization_iff, LinearMap.mem_ker, LinearMap.snd_apply]

omit [CharP F 2] in
/-- `specialHyperplane` is a hyperplane of `ℙ (ZMod 2) (F × ZMod 2)`. -/
lemma isHyperplane_specialHyperplane [Finite F] :
    IsHyperplane (specialHyperplane F) := by
  rw [isHyperplane_iff, specialHyperplane, Subspace.submodule.apply_symm_apply]
  have hsurj : Function.Surjective (LinearMap.snd (ZMod 2) F (ZMod 2)) := fun y ↦ ⟨(0, y), rfl⟩
  have hker := LinearMap.finrank_range_add_finrank_ker (LinearMap.snd (ZMod 2) F (ZMod 2))
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self (ZMod 2)] at hker
  omega

private lemma ne_of_crookedLineColoring_eq [Finite F] {f : F → F} (hf : FiniteField.IsCrooked f)
    {L₁ L₂ : Projectivization.Line (ZMod 2) (F × ZMod 2)} (hne : L₁ ≠ L₂)
    (hint : ∃ p : ℙ (ZMod 2) (F × ZMod 2), p ∈ L₁.1 ∧ p ∈ L₂.1) :
    crookedLineColoring hf L₁ ≠ crookedLineColoring hf L₂ := by
  intro heq
  obtain ⟨r, hr1, hr2⟩ := hint
  have heq_val : (crookedLineColoring hf L₁).1 = (crookedLineColoring hf L₂).1 :=
    congrArg Subtype.val heq
  have hline_pt : ∀ (L : Projectivization.Line (ZMod 2) (F × ZMod 2)), r ∈ L.1 →
      ∃ q : F × ZMod 2, ∃ hq : q ≠ 0,
        Projectivization.mk (ZMod 2) q hq ∈ L ∧ r.rep ≠ q := by
    intro L _
    have hfin : Module.Finite (ZMod 2) L.1.submodule :=
      Module.finite_of_finrank_eq_succ L.isLine'
    let b : Module.Basis (Fin 2) (ZMod 2) L.1.submodule :=
      Module.finBasisOfFinrankEq (ZMod 2) L.1.submodule L.isLine'
    let u : F × ZMod 2 := (b 0 : F × ZMod 2)
    let v : F × ZMod 2 := (b 1 : F × ZMod 2)
    have hu : u ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 0)
    have hv : v ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 1)
    have huv : u ≠ v := Subtype.coe_injective.ne (b.injective.ne (by decide))
    by_cases hru : r.rep = u
    · exact ⟨v, hv, (Subspace.mem_submodule_iff L.1 hv).mp (b 1).2, hru.symm ▸ huv⟩
    · exact ⟨u, hu, (Subspace.mem_submodule_iff L.1 hu).mp (b 0).2, hru⟩
  obtain ⟨p₁, hp₁, hp₁L, hrp₁⟩ := hline_pt L₁ hr1
  obtain ⟨p₂, hp₂, hp₂L, hrp₂⟩ := hline_pt L₂ hr2
  have hmk_r : Projectivization.mk (ZMod 2) r.rep r.rep_ne_zero = r := mk_rep r
  have hr1' : Projectivization.mk (ZMod 2) r.rep r.rep_ne_zero ∈ L₁ := by rwa [hmk_r]
  have hr2' : Projectivization.mk (ZMod 2) r.rep r.rep_ne_zero ∈ L₂ := by rwa [hmk_r]
  have hc1 := crookedLineColoring_coe_of_mem hf hr1' hp₁L hrp₁
  have hc2 := crookedLineColoring_coe_of_mem hf hr2' hp₂L hrp₂
  have hce : crookedColoring f r.rep p₁ = crookedColoring f r.rep p₂ :=
    hc1.symm.trans (heq_val.trans hc2)
  have hp1_not_L2 : Projectivization.mk (ZMod 2) p₁ hp₁ ∉ L₂ := by
    intro hp1_L2
    have hmk1 : Projectivization.mk (ZMod 2) r.rep r.rep_ne_zero ≠
        Projectivization.mk (ZMod 2) p₁ hp₁ :=
      mt (zmodTwo_mk_eq_mk_iff r.rep p₁ r.rep_ne_zero hp₁).mp hrp₁
    exact hne ((lineOfPoints_unique hmk1 hr1' hp₁L).trans
      (lineOfPoints_unique hmk1 hr2' hp1_L2).symm)
  rcases hr_eq : r.rep with ⟨x, x₁⟩
  rcases p₁ with ⟨y, y₁⟩
  rcases p₂ with ⟨z, z₁⟩
  have hmk_r' : Projectivization.mk (ZMod 2) (x, x₁) (hr_eq ▸ r.rep_ne_zero) = r := by
    have : Projectivization.mk (ZMod 2) (x, x₁) (hr_eq ▸ r.rep_ne_zero) =
        Projectivization.mk (ZMod 2) r.rep r.rep_ne_zero := by
      congr 1; exact hr_eq.symm
    exact this.trans hmk_r
  have hrx0 : (x, x₁) ≠ 0 := hr_eq ▸ r.rep_ne_zero
  have hrp₁' : (x, x₁) ≠ (y, y₁) := hr_eq ▸ hrp₁
  have hrp₂' : (x, x₁) ≠ (z, z₁) := hr_eq ▸ hrp₂
  have hce' : crookedColoring f (x, x₁) (y, y₁) = crookedColoring f (x, x₁) (z, z₁) := by
    simpa [hr_eq] using hce
  have hline_L2 : ∀ u hu, Projectivization.mk (ZMod 2) u hu ∈ L₂ ↔
      u = (x, x₁) ∨ u = (z, z₁) ∨ u = (x, x₁) + (z, z₁) := fun u hu ↦ by
    have hmk2 : Projectivization.mk (ZMod 2) (x, x₁) hrx0 ≠
        Projectivization.mk (ZMod 2) (z, z₁) hp₂ :=
      mt (zmodTwo_mk_eq_mk_iff _ _ hrx0 hp₂).mp hrp₂'
    have hr2'' : Projectivization.mk (ZMod 2) (x, x₁) hrx0 ∈ L₂ := by rwa [hmk_r']
    have hL2_eq := lineOfPoints_unique hmk2 hr2'' hp₂L
    rw [hL2_eq, ← mem_coe_line, zmodTwo_mem_lineOfPoints_iff hrx0 hp₂ hu hmk2]
  have hy_not : (y, y₁) ≠ (x, x₁) ∧ (y, y₁) ≠ (z, z₁) ∧ (y, y₁) ≠ (x, x₁) + (z, z₁) := by
    refine ⟨hrp₁'.symm, fun h ↦ hp1_not_L2 ((hline_L2 _ hp₁).mpr (Or.inr (Or.inl h))),
      fun h ↦ hp1_not_L2 ((hline_L2 _ hp₁).mpr (Or.inr (Or.inr h)))⟩
  rcases zmodTwo_cases x₁ with rfl | rfl
  · -- Intersection point `(x, 0)` lies on `specialHyperplane F`
    have hx0 : x ≠ 0 := fun hx ↦ hrx0 (Prod.ext hx rfl)
    rcases zmodTwo_cases y₁ with rfl | rfl <;> rcases zmodTwo_cases z₁ with rfl | rfl
    · -- Case 4: `L₁, L₂ ⊆ H`
      rw [crookedColoring_zero_zero hf.map_zero, crookedColoring_zero_zero hf.map_zero,
        FiniteField.crookedBilin_apply, FiniteField.crookedBilin_apply] at hce'
      have hdiff : f (y + x) + f y = f (z + x) + f z := by
        rw [add_comm y x, add_comm z x]
        linear_combination hce'
      have hapn := (FiniteField.isAPN_iff_forall_ne f).mp hf.isAPN x hx0 z y hdiff.symm
      rcases hapn with hyz | hyxz
      · exact hy_not.2.1 (Prod.ext hyz rfl)
      · exact hy_not.2.2 (Prod.ext (hyxz.trans (add_comm z x)) rfl)
    · -- Case 3: `L₁ ⊆ H`, `L₂ ⊈ H`
      rw [crookedColoring_zero_zero hf.map_zero, crookedColoring_zero_one,
        FiniteField.crookedBilin_apply] at hce'
      have ht := hf.triple_diff_ne_zero hx0 y z 0
      rw [zero_add, add_comm y x, add_comm z x] at ht
      apply ht
      linear_combination hce' + f (x + z) * two_eq_zero_field (F := F) +
        hf.map_zero + f z * two_eq_zero_field (F := F)
    · -- Symmetric Case 3: `L₁ ⊈ H`, `L₂ ⊆ H`
      rw [crookedColoring_zero_one, crookedColoring_zero_zero hf.map_zero,
        FiniteField.crookedBilin_apply] at hce'
      have ht := hf.triple_diff_ne_zero hx0 y z 0
      rw [zero_add, add_comm y x, add_comm z x] at ht
      apply ht
      linear_combination -hce' + f (x + y) * two_eq_zero_field (F := F) +
        hf.map_zero + f y * two_eq_zero_field (F := F)
    · -- Case 1: `L₁, L₂ ⊈ H`, `L₁ ∩ L₂ ∈ H`
      rw [crookedColoring_zero_one, crookedColoring_zero_one] at hce'
      have hapn := (FiniteField.isAPN_iff_forall_ne f).mp hf.isAPN x hx0 z y
        (by rw [add_comm z x, add_comm y x]; exact hce'.symm)
      rcases hapn with hyz | hyxz
      · exact hy_not.2.1 (Prod.ext hyz rfl)
      · exact hy_not.2.2 (Prod.ext (hyxz.trans (add_comm z x)) (by simp))
  · -- Case 2: `L₁ ∩ L₂ = (x, 1) ∉ H`
    have hr1'' : Projectivization.mk (ZMod 2) (x, 1) hrx0 ∈ L₁ := by rwa [hmk_r']
    have hr2'' : Projectivization.mk (ZMod 2) (x, 1) hrx0 ∈ L₂ := by rwa [hmk_r']
    have h01 : (1 : ZMod 2) + 0 = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h0ne1 : (0 : ZMod 2) ≠ 1 := by decide
    have hp1_pair : ∃ y' : F, ∃ hy' : (y', (0 : ZMod 2)) ≠ 0,
        Projectivization.mk (ZMod 2) (y', 0) hy' ∈ L₁ ∧
        (crookedLineColoring hf L₁).1 = f (x + y') + f x := by
      rcases zmodTwo_cases y₁ with rfl | rfl
      · refine ⟨y, hp₁, hp₁L, ?_⟩
        rw [hc1, hr_eq, crookedColoring_one_zero]
      · have hxy0 : (x + y, (0 : ZMod 2)) ≠ 0 := fun h ↦ by
          have h1 : x + y = 0 := congrArg Prod.fst h
          exact hrp₁' (Prod.ext (CharTwo.add_eq_zero.mp h1) rfl)
        have hsum_mem : Projectivization.mk (ZMod 2) (x + y, 0) hxy0 ∈ L₁ := by
          have hmk1 : Projectivization.mk (ZMod 2) (x, 1) hrx0 ≠
              Projectivization.mk (ZMod 2) (y, 1) hp₁ :=
            mt (zmodTwo_mk_eq_mk_iff _ _ hrx0 hp₁).mp hrp₁'
          rw [lineOfPoints_unique hmk1 hr1'' hp₁L, ← mem_coe_line,
            zmodTwo_mem_lineOfPoints_iff hrx0 hp₁ hxy0 hmk1]
          exact Or.inr (Or.inr (Prod.ext rfl h11.symm))
        refine ⟨x + y, hxy0, hsum_mem, ?_⟩
        have hne_pt : (x, (1 : ZMod 2)) ≠ (x + y, (0 : ZMod 2)) :=
          fun h ↦ h0ne1 (congrArg Prod.snd h).symm
        rw [crookedLineColoring_coe_of_mem hf hr1'' hsum_mem hne_pt, crookedColoring_one_zero]
    have hp2_pair : ∃ z' : F, ∃ hz' : (z', (0 : ZMod 2)) ≠ 0,
        Projectivization.mk (ZMod 2) (z', 0) hz' ∈ L₂ ∧
        (crookedLineColoring hf L₂).1 = f (x + z') + f x := by
      rcases zmodTwo_cases z₁ with rfl | rfl
      · refine ⟨z, hp₂, hp₂L, ?_⟩
        rw [hc2, hr_eq, crookedColoring_one_zero]
      · have hxz0 : (x + z, (0 : ZMod 2)) ≠ 0 := fun h ↦ by
          have h1 : x + z = 0 := congrArg Prod.fst h
          exact hrp₂' (Prod.ext (CharTwo.add_eq_zero.mp h1) rfl)
        have hsum_mem : Projectivization.mk (ZMod 2) (x + z, 0) hxz0 ∈ L₂ := by
          have hmk2 : Projectivization.mk (ZMod 2) (x, 1) hrx0 ≠
              Projectivization.mk (ZMod 2) (z, 1) hp₂ :=
            mt (zmodTwo_mk_eq_mk_iff _ _ hrx0 hp₂).mp hrp₂'
          rw [lineOfPoints_unique hmk2 hr2'' hp₂L, ← mem_coe_line,
            zmodTwo_mem_lineOfPoints_iff hrx0 hp₂ hxz0 hmk2]
          exact Or.inr (Or.inr (Prod.ext rfl h11.symm))
        refine ⟨x + z, hxz0, hsum_mem, ?_⟩
        have hne_pt : (x, (1 : ZMod 2)) ≠ (x + z, (0 : ZMod 2)) :=
          fun h ↦ h0ne1 (congrArg Prod.snd h).symm
        rw [crookedLineColoring_coe_of_mem hf hr2'' hsum_mem hne_pt, crookedColoring_one_zero]
    obtain ⟨y', hy'0, hy'L1, hcy'⟩ := hp1_pair
    obtain ⟨z', hz'0, hz'L2, hcz'⟩ := hp2_pair
    have hfx_eq : f (x + y') + f x = f (x + z') + f x := hcy'.symm.trans (heq_val.trans hcz')
    have hy'z' : y' = z' := add_left_cancel (hf.injective (add_right_cancel hfx_eq))
    subst hy'z'
    have hmk1 : Projectivization.mk (ZMod 2) (x, (1 : ZMod 2)) hrx0 ≠
        Projectivization.mk (ZMod 2) (y', (0 : ZMod 2)) hy'0 := fun h ↦ by
      have hsnd := congrArg Prod.snd ((zmodTwo_mk_eq_mk_iff _ _ _ _).mp h)
      exact one_ne_zero hsnd
    have hz'_eq : Projectivization.mk (ZMod 2) (y', 0) hz'0 =
        Projectivization.mk (ZMod 2) (y', 0) hy'0 := rfl
    exact hne ((lineOfPoints_unique hmk1 hr1'' hy'L1).trans
      (lineOfPoints_unique hmk1 hr2'' (hz'_eq ▸ hz'L2)).symm)

/-- The parallelism $\Pi_f$ of $\mathbb{P}(\mathbb{F}_2, F \times \mathbb{F}_2)$ whose
line-spreads are the nonzero color classes of `crookedLineColoring`. -/
@[expose]
noncomputable def crookedParallelism [Finite F] {f : F → F} (hf : FiniteField.IsCrooked f) :
    Set (Set (Projectivization.Subspace (ZMod 2) (F × ZMod 2))) :=
  Set.range fun c : { c : F // c ≠ 0 } ↦
    { L : Projectivization.Subspace (ZMod 2) (F × ZMod 2) |
      ∃ hL : IsLine L, crookedLineColoring hf ⟨L, hL⟩ = c }

/-- Definitional unfolding of `crookedParallelism`. -/
lemma crookedParallelism_def [Finite F] {f : F → F} (hf : FiniteField.IsCrooked f) :
    crookedParallelism hf =
      Set.range fun c : { c : F // c ≠ 0 } ↦
        { L : Projectivization.Subspace (ZMod 2) (F × ZMod 2) |
          ∃ hL : IsLine L, crookedLineColoring hf ⟨L, hL⟩ = c } :=
  rfl

/-- Membership characterization for spreads in `crookedParallelism`. -/
@[simp]
lemma mem_crookedParallelism_iff [Finite F] {f : F → F} (hf : FiniteField.IsCrooked f)
    {S : Set (Projectivization.Subspace (ZMod 2) (F × ZMod 2))} :
    S ∈ crookedParallelism hf ↔
      ∃ c : { c : F // c ≠ 0 },
        { L : Projectivization.Subspace (ZMod 2) (F × ZMod 2) |
          ∃ hL : IsLine L, crookedLineColoring hf ⟨L, hL⟩ = c } = S :=
  Iff.rfl

/-- For any crooked function $f : F \to F$ over a finite field $F$ of characteristic $2$, the
color classes of `crookedLineColoring hf` form a `Projectivization.IsLineParallelism` of
`ℙ (ZMod 2) (F × ZMod 2)`. -/
theorem isLineParallelism_crookedParallelism [Finite F] {f : F → F}
    (hf : FiniteField.IsCrooked f) :
    IsLineParallelism (crookedParallelism hf) ∧
      Function.Injective (fun c : { c : F // c ≠ 0 } ↦
        { L : Projectivization.Subspace (ZMod 2) (F × ZMod 2) |
          ∃ hL : IsLine L, crookedLineColoring hf ⟨L, hL⟩ = c }) := by
  let n := Module.finrank (ZMod 2) F
  have hn : Module.finrank (ZMod 2) (F × ZMod 2) = n + 1 := by
    rw [Module.finrank_prod, Module.finrank_self (ZMod 2)]
  have hn1 : 1 ≤ n := Module.finrank_pos (R := ZMod 2) (M := F)
  have hcard_nz : Nat.card { c : F // c ≠ 0 } = qBinom (Nat.card (ZMod 2)) n 1 := by
    classical
    let _ : Fintype F := Fintype.ofFinite F
    let e : F ≃ Option { c : F // c ≠ 0 } :=
      { toFun := fun x ↦ if h : x = 0 then none else some ⟨x, h⟩
        invFun := fun o ↦ match o with | none => 0 | some c => c.1
        left_inv := fun x ↦ by by_cases h : x = 0 <;> simp [h]
        right_inv := fun o ↦ by
          cases o with
          | none => simp
          | some c => simp [c.2] }
    have hcardF : Nat.card F = 2 ^ n := by
      have : Module.Finite (ZMod 2) F := Module.Finite.of_finite
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
    have hcard_opt : Nat.card (Option { c : F // c ≠ 0 }) =
        Nat.card { c : F // c ≠ 0 } + 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
    have hq : qBinom (Nat.card (ZMod 2)) n 1 = 2 ^ n - 1 := by
      rw [qBinom_one_right, Nat.card_zmod]
      clear hn1
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        omega
    rw [Nat.card_congr e, hcard_opt] at hcardF
    rw [hq]
    omega
  exact isLineParallelism_of_lineColoring hn hn1 hcard_nz (crookedLineColoring hf)
    fun _ _ hne hint ↦ ne_of_crookedLineColoring_eq hf hne hint

end SpecialHyperplane

end Papers.arxiv_2508_19901
