module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming Hsuan Kang, Yu Hsuan Hsieh, "De Bruijn
   Tori Without Zeros: A Field-Theoretic Perspective", arXiv:2506.19605 (v1),
   https://arxiv.org/abs/2506.19605v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19605.DeBruijnStrip
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.AlgebraTower

/-!
# Sampling Patterns, Kronecker Construction, and Recursive Pattern Extension

Formalizes Sections 3.2 and 3.3 of Ming Hsuan Kang and Yu Hsuan Hsieh,
*De Bruijn Tori Without Zeros: A Field-Theoretic Perspective* (`arXiv:2506.19605v1`):
patterns and Theorem 3.1 (sampling patterns as basis patterns), the Kronecker basis and
pattern, Lemma 3.1 (disjoint subspaces), Theorem 3.2 (extension of independent patterns),
and Corollary 3.1 (recursive repetition construction).

## Source correspondence

* `DeBruijn_Torus.tex` (`arXiv:2506.19605v1`), Sec. 3.2--3.3.
-/

public section

namespace Papers.arxiv_2506_19605

open Polynomial FiniteField

/-! ### 1. Patterns, Value Patterns, Basis Patterns, and Sampling Patterns -/

section Patterns

/-- Toroidal translation of a pattern `S ⊆ ZMod s × ZMod t` by `ab`: $T_{a,b}(S)$. -/
def torusShiftFinset {s t : ℕ} (ab : ZMod s × ZMod t) (S : Finset (ZMod s × ZMod t)) :
    Finset (ZMod s × ZMod t) := S.image (torusShift ab)
theorem torusShiftFinset_def {s t : ℕ} (ab : ZMod s × ZMod t) (S : Finset (ZMod s × ZMod t)) :
    torusShiftFinset ab S = S.image (torusShift ab) := by rfl
@[simp] theorem mem_torusShiftFinset {s t : ℕ} {ab ij : ZMod s × ZMod t}
    {S : Finset (ZMod s × ZMod t)} : ij ∈ torusShiftFinset ab S ↔ ij - ab ∈ S := by
  rw [torusShiftFinset_def, Finset.mem_image]
  exact ⟨fun ⟨_, hxy, h⟩ ↦ by simpa [← h] using hxy, fun h ↦ ⟨ij - ab, h, by simp⟩⟩
/-- Translating a pattern preserves its cardinality. -/
@[simp] theorem card_torusShiftFinset {s t : ℕ} (ab : ZMod s × ZMod t)
    (S : Finset (ZMod s × ZMod t)) : (torusShiftFinset ab S).card = S.card := by
  rw [torusShiftFinset_def, Finset.card_image_of_injective S (bijective_torusShift ab).injective]
/-- Translating a pattern by `(0, 0)` leaves it unchanged. -/
@[simp] theorem torusShiftFinset_zero {s t : ℕ} (S : Finset (ZMod s × ZMod t)) :
    torusShiftFinset 0 S = S := by ext ij; simp
/-- Composing two toroidal pattern translations adds their shift vectors. -/
@[simp] theorem torusShiftFinset_torusShift {s t : ℕ} (ab₁ ab₂ : ZMod s × ZMod t)
    (S : Finset (ZMod s × ZMod t)) :
    torusShiftFinset ab₁ (torusShiftFinset ab₂ S) = torusShiftFinset (ab₁ + ab₂) S := by
  ext ij; simp [sub_sub, add_comm ab₁ ab₂]

/-- Value pattern $B|_{T_{a,b}(S)}$ extracted at shift `ab` along the pattern `S`. -/
def valuePattern {F : Type*} {s t : ℕ} (B : ZMod s × ZMod t → F)
    (S : Finset (ZMod s × ZMod t)) (ab : ZMod s × ZMod t) : ↑S → F :=
  fun ij ↦ B (torusShift ab ij.1)
theorem valuePattern_def {F : Type*} {s t : ℕ} (B : ZMod s × ZMod t → F)
    (S : Finset (ZMod s × ZMod t)) (ab : ZMod s × ZMod t) :
    valuePattern B S ab = fun ij ↦ B (torusShift ab ij.1) := by rfl
@[simp, grind =] theorem valuePattern_apply {F : Type*} {s t : ℕ} (B : ZMod s × ZMod t → F)
    (S : Finset (ZMod s × ZMod t)) (ab : ZMod s × ZMod t) (ij : ↑S) :
    valuePattern B S ab ij = B (torusShift ab ij.1) := by rfl

/-- Ambient field elements $A|_S$ indexed by `↑S`. -/
def torusPatternElem {E : Type*} [Monoid E] {s t : ℕ} (β γ : E)
    (S : Finset (ZMod s × ZMod t)) : ↑S → E := fun ij ↦ deBruijnTorusElem β γ ij.1
theorem torusPatternElem_def {E : Type*} [Monoid E] {s t : ℕ} (β γ : E)
    (S : Finset (ZMod s × ZMod t)) :
    torusPatternElem β γ S = fun ij ↦ deBruijnTorusElem β γ ij.1 := by rfl
@[simp, grind =] theorem torusPatternElem_apply {E : Type*} [Monoid E] {s t : ℕ} (β γ : E)
    (S : Finset (ZMod s × ZMod t)) (ij : ↑S) :
    torusPatternElem β γ S ij = deBruijnTorusElem β γ ij.1 := by rfl

section FieldPatterns
variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
/-- `S` is `F`-linearly independent if `torusPatternElem β γ S` is linearly independent. -/
def IsLinearlyIndependentPattern {s t : ℕ} (β γ : E) (S : Finset (ZMod s × ZMod t)) : Prop :=
  LinearIndependent F (torusPatternElem β γ S)
theorem isLinearlyIndependentPattern_def {s t : ℕ} (β γ : E) (S : Finset (ZMod s × ZMod t)) :
    IsLinearlyIndependentPattern F β γ S =
      LinearIndependent F (torusPatternElem β γ S) := by rfl
@[grind =] theorem isLinearlyIndependentPattern_iff {s t : ℕ} (β γ : E)
    (S : Finset (ZMod s × ZMod t)) :
    IsLinearlyIndependentPattern F β γ S ↔
      LinearIndependent F (torusPatternElem β γ S) := by rfl
/-- `S` is an `F`-basis pattern if `torusPatternElem β γ S` is `F`-linearly independent and
spans `E`. -/
def IsBasisPattern {s t : ℕ} (β γ : E) (S : Finset (ZMod s × ZMod t)) : Prop :=
  IsLinearlyIndependentPattern F β γ S ∧
    Submodule.span F (Set.range (torusPatternElem β γ S)) = ⊤
theorem isBasisPattern_def {s t : ℕ} (β γ : E) (S : Finset (ZMod s × ZMod t)) :
    IsBasisPattern F β γ S = (IsLinearlyIndependentPattern F β γ S ∧
      Submodule.span F (Set.range (torusPatternElem β γ S)) = ⊤) := by rfl
@[grind =] theorem isBasisPattern_iff {s t : ℕ} (β γ : E) (S : Finset (ZMod s × ZMod t)) :
    IsBasisPattern F β γ S ↔ (IsLinearlyIndependentPattern F β γ S ∧
      Submodule.span F (Set.range (torusPatternElem β γ S)) = ⊤) := by rfl
end FieldPatterns

section PatternLemmas
variable {F E : Type*} [Field F] [Field E] [Algebra F E]
/-- A linearly independent pattern has cardinality at most `Module.finrank F E`. -/
theorem IsLinearlyIndependentPattern.card_le_finrank [Finite E] {s t : ℕ} {β γ : E}
    {S : Finset (ZMod s × ZMod t)} (h : IsLinearlyIndependentPattern F β γ S) :
    S.card ≤ Module.finrank F E := by
  have : Module.Finite F E := Module.Finite.of_finite; simpa using h.fintype_card_le_finrank
/-- The `Module.Basis` of `E` over `F` indexed by `↑S` attached to a basis pattern `S`. -/
noncomputable def IsBasisPattern.basis {s t : ℕ} {β γ : E} {S : Finset (ZMod s × ZMod t)}
    (h : IsBasisPattern F β γ S) : Module.Basis ↑S F E := Module.Basis.mk h.1 h.2.ge
@[simp] theorem IsBasisPattern.coe_basis {s t : ℕ} {β γ : E} {S : Finset (ZMod s × ZMod t)}
    (h : IsBasisPattern F β γ S) : ⇑h.basis = torusPatternElem β γ S :=
  Module.Basis.coe_mk h.1 h.2.ge
/-- Every basis pattern has cardinality equal to `Module.finrank F E`. -/
theorem IsBasisPattern.card_eq_finrank {s t : ℕ} {β γ : E}
    {S : Finset (ZMod s × ZMod t)} (h : IsBasisPattern F β γ S) :
    S.card = Module.finrank F E := by
  simpa using (Module.finrank_eq_card_basis h.basis).symm
/-- A linearly independent pattern is a basis pattern iff `S.card = Module.finrank F E`. -/
theorem isBasisPattern_iff_card_eq_finrank [Finite E] {s t : ℕ} {β γ : E}
    {S : Finset (ZMod s × ZMod t)} (hli : IsLinearlyIndependentPattern F β γ S) :
    IsBasisPattern F β γ S ↔ S.card = Module.finrank F E := by
  refine ⟨fun h ↦ h.card_eq_finrank, fun hcard ↦ ⟨hli, ?_⟩⟩
  have : Module.Finite F E := Module.Finite.of_finite
  apply Submodule.eq_top_of_finrank_eq; rw [finrank_span_eq_card hli, Fintype.card_coe, hcard]
end PatternLemmas

/-- `S` is a sampling pattern for `B` if its shifted value patterns are nonzero, pairwise
distinct, and cover every nonzero vector in `↑S → F`. -/
def IsSamplingPattern {F : Type*} [Zero F] {s t : ℕ} (B : ZMod s × ZMod t → F)
    (S : Finset (ZMod s × ZMod t)) : Prop :=
  (∀ ab, valuePattern B S ab ≠ 0) ∧ Function.Injective (valuePattern B S) ∧
    ∀ v : ↑S → F, v ≠ 0 → ∃ ab : ZMod s × ZMod t, valuePattern B S ab = v
theorem isSamplingPattern_def {F : Type*} [Zero F] {s t : ℕ} (B : ZMod s × ZMod t → F)
    (S : Finset (ZMod s × ZMod t)) :
    IsSamplingPattern B S = ((∀ ab, valuePattern B S ab ≠ 0) ∧
      Function.Injective (valuePattern B S) ∧
      ∀ v : ↑S → F, v ≠ 0 → ∃ ab : ZMod s × ZMod t, valuePattern B S ab = v) := by rfl
@[grind =] theorem isSamplingPattern_iff {F : Type*} [Zero F] {s t : ℕ}
    (B : ZMod s × ZMod t → F) (S : Finset (ZMod s × ZMod t)) :
    IsSamplingPattern B S ↔ ((∀ ab, valuePattern B S ab ≠ 0) ∧
      Function.Injective (valuePattern B S) ∧
      ∀ v : ↑S → F, v ≠ 0 → ∃ ab : ZMod s × ZMod t, valuePattern B S ab = v) := by rfl
/-- Every nonzero tuple on `↑S` occurs at a unique toroidal shift of a sampling pattern. -/
theorem IsSamplingPattern.existsUnique {F : Type*} [Zero F] {s t : ℕ} {B : ZMod s × ZMod t → F}
    {S : Finset (ZMod s × ZMod t)} (h : IsSamplingPattern B S) {v : ↑S → F} (hv : v ≠ 0) :
    ∃! ab : ZMod s × ZMod t, valuePattern B S ab = v :=
  let ⟨ab, hab⟩ := h.2.2 v hv; ⟨ab, hab, fun _ hab' ↦ h.2.1 (hab'.trans hab.symm)⟩

end Patterns

/-! ### 2. Characterization of Sampling Patterns (Theorem 3.1) -/

section SamplingCharacterization
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The `F`-linear sampling coordinate map $\Phi : E \to (\uparrow S \to F)$ sending `z` to
`ij ↦ ψ (β^i γ^j * z)`. -/
def torusSamplingCoordMap {s t : ℕ} (ψ : E →ₗ[F] F) (β γ : E)
    (S : Finset (ZMod s × ZMod t)) : E →ₗ[F] (↑S → F) where
  toFun z ij := ψ (deBruijnTorusElem β γ ij.1 * z)
  map_add' z₁ z₂ := by ext ij; simp [mul_add]
  map_smul' c z := by ext ij; simp
theorem torusSamplingCoordMap_def {s t : ℕ} (ψ : E →ₗ[F] F) (β γ : E)
    (S : Finset (ZMod s × ZMod t)) (z : E) :
    torusSamplingCoordMap ψ β γ S z = fun ij ↦ ψ (deBruijnTorusElem β γ ij.1 * z) := by rfl
@[simp, grind =] theorem torusSamplingCoordMap_apply {s t : ℕ} (ψ : E →ₗ[F] F) (β γ : E)
    (S : Finset (ZMod s × ZMod t)) (z : E) (ij : ↑S) :
    torusSamplingCoordMap ψ β γ S z ij = ψ (deBruijnTorusElem β γ ij.1 * z) := by rfl

/-- Shifted value pattern of `deBruijnTorus ψ β γ` via `torusSamplingCoordMap`. -/
theorem valuePattern_deBruijnTorus_eq {s t : ℕ} [NeZero s] [NeZero t] {β γ : E}
    (hβ : β ^ s = 1) (hγ : γ ^ t = 1) (ψ : E →ₗ[F] F) (S : Finset (ZMod s × ZMod t))
    (ab : ZMod s × ZMod t) :
    valuePattern (deBruijnTorus ψ β γ) S ab =
      torusSamplingCoordMap ψ β γ S (deBruijnTorusElem β γ ab) := by
  ext ij; rw [valuePattern_apply, deBruijnTorus_apply, deBruijnTorusElem_torusShift hβ hγ,
    torusSamplingCoordMap_apply]

/-- Theorem 3.1 (coordinate-map form): `torusSamplingCoordMap ψ β γ S` is bijective iff `S` is
an `F`-basis pattern when `ψ ≠ 0` and `S.card = Module.finrank F E`. -/
theorem bijective_torusSamplingCoordMap_iff_isBasisPattern [Finite E] {s t : ℕ}
    {ψ : E →ₗ[F] F} (hψ : ψ ≠ 0) (β γ : E) {S : Finset (ZMod s × ZMod t)}
    (hcard : S.card = Module.finrank F E) :
    Function.Bijective (torusSamplingCoordMap ψ β γ S) ↔ IsBasisPattern F β γ S := by
  classical
  have : Module.Finite F E := Module.Finite.of_finite
  refine ⟨fun hbij ↦ ?_, fun hB ↦ ?_⟩
  · let coord : ↑S → Module.Dual F E := fun ij ↦
      ψ.comp (LinearMap.mulLeft F (torusPatternElem β γ S ij))
    have hcoord_li : LinearIndependent F coord := by
      rw [Fintype.linearIndependent_iff]; intro a ha ij₀
      obtain ⟨z, hz⟩ := hbij.2 (Pi.single ij₀ (1 : F))
      have h0 : (∑ ij : ↑S, a ij • coord ij) z = 0 := by rw [ha]; rfl
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h0
      have hce (ij : ↑S) : a ij * coord ij z = a ij * (Pi.single ij₀ (1 : F) : ↑S → F) ij :=
        congrArg (a ij * ·) (congrFun hz ij)
      simp_rw [hce] at h0
      rwa [Fintype.sum_eq_single ij₀ (fun j hj ↦ by simp [Pi.single_eq_of_ne hj]),
        Pi.single_eq_same, mul_one] at h0
    have hli : IsLinearlyIndependentPattern F β γ S := by
      rw [isLinearlyIndependentPattern_iff, Fintype.linearIndependent_iff]; intro a ha
      refine (Fintype.linearIndependent_iff.mp hcoord_li) a (LinearMap.ext fun z ↦ ?_)
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply, coord, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        torusPatternElem_apply]
      rw [show ∑ ij : ↑S, a ij * ψ (deBruijnTorusElem β γ ij.1 * z) =
          ψ ((∑ ij : ↑S, a ij • torusPatternElem β γ S ij) * z) by
        rw [Finset.sum_mul, map_sum]; refine Finset.sum_congr rfl fun ij _ ↦ ?_
        rw [smul_mul_assoc, map_smul, smul_eq_mul, torusPatternElem_apply],
        ha, zero_mul, map_zero]
    exact (isBasisPattern_iff_card_eq_finrank hli).mpr hcard
  · have hinj : Function.Injective (torusSamplingCoordMap ψ β γ S) :=
      (injective_iff_map_eq_zero _).mpr fun z hz ↦ by
        by_contra hz0
        have hvan : ∀ w ∈ Submodule.span F (Set.range (torusPatternElem β γ S)),
            ψ (w * z) = 0 := fun w hw ↦
          Submodule.span_induction (p := fun w _ ↦ ψ (w * z) = 0)
            (by rintro _ ⟨ij, rfl⟩; simpa using congrFun hz ij) (by simp)
            (fun u v _ _ hu hv ↦ by rw [add_mul, map_add, hu, hv, add_zero])
            (fun c u _ hu ↦ by rw [smul_mul_assoc, map_smul, hu, smul_zero]) hw
        apply hψ; ext y
        simpa [inv_mul_cancel_right₀ hz0 y] using hvan (y * z⁻¹) (by rw [hB.2]; trivial)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcard])).mp hinj⟩

/-- Theorem 3.1 (Characterization of Sampling Patterns): for `deBruijnTorus ψ (α ^ t) (α ^ s)`
with `ψ ≠ 0`, a pattern `S` of size `Module.finrank F E` is a sampling pattern iff it is an
`F`-basis pattern. -/
theorem isSamplingPattern_iff_isBasisPattern [Finite E] {s t : ℕ} {α : E}
    (hα : IsPrimitiveElement E α) (hst : s * t = Nat.card E - 1) (hcop : Nat.Coprime s t)
    {ψ : E →ₗ[F] F} (hψ : ψ ≠ 0) {S : Finset (ZMod s × ZMod t)}
    (hcard : S.card = Module.finrank F E) :
    IsSamplingPattern (deBruijnTorus ψ (α ^ t) (α ^ s)) S ↔
      IsBasisPattern F (α ^ t) (α ^ s) S := by
  have : NeZero s := ⟨(pos_left_of_mul_eq_card_sub_one E hst).ne'⟩
  have : NeZero t := ⟨(pos_right_of_mul_eq_card_sub_one E hst).ne'⟩
  let Φ := torusSamplingCoordMap ψ (α ^ t) (α ^ s) S; let e := deBruijnTorusElemEquiv hα hst hcop
  have hval (ab : ZMod s × ZMod t) :
      valuePattern (deBruijnTorus ψ (α ^ t) (α ^ s)) S ab = Φ (e ab : E) := by
    rw [coe_deBruijnTorusElemEquiv_apply]
    exact valuePattern_deBruijnTorus_eq
      (hα.pow_right_pow_left hst) (hα.pow_left_pow_right hst) ψ S ab
  rw [← bijective_torusSamplingCoordMap_iff_isBasisPattern hψ (α ^ t) (α ^ s) hcard]
  refine ⟨fun hsamp ↦ ?_, fun hbij ↦ ⟨fun ab ↦ ?_, fun ab₁ ab₂ hab ↦ ?_, fun v hv ↦ ?_⟩⟩
  · have hinj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).mpr fun x hx ↦ by
      by_contra hx0; obtain ⟨ab, hab⟩ := e.surjective ⟨x, hx0⟩
      exact hsamp.1 ab (by rw [hval ab, congrArg Subtype.val hab, hx])
    have : Module.Finite F E := Module.Finite.of_finite
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcard])).mp hinj⟩
  · rw [hval ab, Ne, map_eq_zero_iff Φ hbij.1]; exact (e ab).2
  · rw [hval ab₁, hval ab₂] at hab; exact e.injective (Subtype.ext (hbij.1 hab))
  · obtain ⟨x, hx⟩ := hbij.2 v
    have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact hv hx.symm
    obtain ⟨ab, hab⟩ := e.surjective ⟨x, hx0⟩
    exact ⟨ab, by rw [hval ab, congrArg Subtype.val hab, hx]⟩

end SamplingCharacterization

/-! ### 3. Kronecker Basis and Kronecker Pattern (Section 3.3) -/

section KroneckerPattern

/-- The rectangular `m × k` Kronecker pattern in `ZMod s × ZMod t`. -/
def kroneckerPattern (s t m k : ℕ) : Finset (ZMod s × ZMod t) :=
  (Finset.univ : Finset (Fin m × Fin k)).image fun ij ↦ ((ij.1.1 : ZMod s), (ij.2.1 : ZMod t))
theorem kroneckerPattern_def (s t m k : ℕ) :
    kroneckerPattern s t m k = (Finset.univ : Finset (Fin m × Fin k)).image
      fun ij ↦ ((ij.1.1 : ZMod s), (ij.2.1 : ZMod t)) := by rfl

/-- Membership in `kroneckerPattern s t m k` when `m ≤ s` and `k ≤ t`. -/
theorem mem_kroneckerPattern_iff {s t m k : ℕ} (hm : m ≤ s) (hk : k ≤ t) {ab : ZMod s × ZMod t} :
    ab ∈ kroneckerPattern s t m k ↔ ab.1.val < m ∧ ab.2.val < k := by
  rw [kroneckerPattern_def, Finset.mem_image]; refine ⟨?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rintro ⟨⟨i, j⟩, _, rfl⟩
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt (i.2.trans_le hm),
      Nat.mod_eq_of_lt (j.2.trans_le hk)]
  · have : NeZero s := ⟨by omega⟩; have : NeZero t := ⟨by omega⟩
    exact ⟨(⟨ab.1.val, h1⟩, ⟨ab.2.val, h2⟩), Finset.mem_univ _,
      Prod.ext (ZMod.natCast_zmod_val ab.1) (ZMod.natCast_zmod_val ab.2)⟩

/-- Cardinality of `kroneckerPattern s t m k` when `m ≤ s` and `k ≤ t`. -/
theorem card_kroneckerPattern {s t m k : ℕ} (hm : m ≤ s) (hk : k ≤ t) :
    (kroneckerPattern s t m k).card = m * k := by
  rw [kroneckerPattern_def, Finset.card_image_of_injective]; · simp
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have h1 := congrArg (fun p : ZMod s × ZMod t ↦ p.1.val) h
  have h2 := congrArg (fun p : ZMod s × ZMod t ↦ p.2.val) h
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (i₁.2.trans_le hm),
    Nat.mod_eq_of_lt (i₂.2.trans_le hm), Nat.mod_eq_of_lt (j₁.2.trans_le hk),
    Nat.mod_eq_of_lt (j₂.2.trans_le hk)] at h1 h2
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

end KroneckerPattern

section Kronecker
variable {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]

private lemma kronecker_div_bounds {m s t : ℕ} (hm_pos : 0 < m) (hm : m ∣ Module.finrank F E)
    (hs : s = Nat.card F ^ m - 1) (ht : t = (Nat.card E - 1) / s) :
    s * t = Nat.card E - 1 ∧ m ≤ s ∧ Module.finrank F E / m ≤ t := by
  have : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have : Module.Finite F E := Module.Finite.of_finite
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hqm : 1 < Nat.card F ^ m := Nat.one_lt_pow hm_pos.ne' hq
  let k := Module.finrank F E / m
  have hcardE : Nat.card E = (Nat.card F ^ m) ^ k := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := E), ← Nat.mul_div_cancel' hm, pow_mul]
  have hgeom : (∑ j ∈ Finset.range k, (Nat.card F ^ m) ^ j) * s = Nat.card E - 1 := by
    rw [hs, hcardE]; exact geom_sum_mul_of_one_le hqm.le k
  have ht_eq : t = ∑ j ∈ Finset.range k, (Nat.card F ^ m) ^ j := by
    rw [ht, ← hgeom, Nat.mul_div_cancel _ (by rw [hs]; omega)]
  have hm_le : m ≤ s := by
    have := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hq m); omega
  refine ⟨by rw [mul_comm, ht_eq, hgeom], hm_le, ?_⟩
  rw [ht_eq]; calc k = ∑ _j ∈ Finset.range k, 1 := by simp
    _ ≤ ∑ j ∈ Finset.range k, (Nat.card F ^ m) ^ j :=
      Finset.sum_le_sum fun j _ ↦ Nat.one_le_pow j _ hqm.le

/-- `s * t = Nat.card E - 1` when `m ∣ Module.finrank F E`, `s = Nat.card F ^ m - 1`, and
`t = (Nat.card E - 1) / s`. -/
theorem mul_div_eq_card_sub_one {m s t : ℕ} (hm_pos : 0 < m) (hm : m ∣ Module.finrank F E)
    (hs : s = Nat.card F ^ m - 1) (ht : t = (Nat.card E - 1) / s) : s * t = Nat.card E - 1 :=
  (kronecker_div_bounds (F := F) (E := E) hm_pos hm hs ht).1

/-- Adjoining `α ^ t` to `F` yields the degree-`m` intermediate field inside `E`. -/
theorem finrank_adjoin_pow_right {m s t : ℕ} {α : E} (hα : IsPrimitiveElement E α)
    (hm_pos : 0 < m) (hm : m ∣ Module.finrank F E) (hs : s = Nat.card F ^ m - 1)
    (ht : t = (Nat.card E - 1) / s) :
    Module.finrank F (IntermediateField.adjoin F {α ^ t}) = m := by
  have hfinF : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let fF := Fintype.ofFinite F
  have hst := mul_div_eq_card_sub_one (F := F) (E := E) hm_pos hm hs ht
  let K : IntermediateField F E := IntermediateField.adjoin F {α ^ t}
  have hfinK : Finite K := Finite.of_injective _ Subtype.val_injective
  let fK := Fintype.ofFinite K; have : Module.Finite F K := Module.Finite.of_finite
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hqm : 1 < Nat.card F ^ m := Nat.one_lt_pow hm_pos.ne' hq
  have hcardK : Nat.card K = Nat.card F ^ Module.finrank F K :=
    Module.natCard_eq_pow_finrank (K := F) (V := K)
  have hm_le : m ≤ Module.finrank F K := by
    let β₀ : K := ⟨α ^ t, IntermediateField.mem_adjoin_simple_self F (α ^ t)⟩
    have hpowE : (α ^ t) ^ (Nat.card K - 1) = 1 := by
      simpa [β₀, Nat.card_eq_fintype_card] using congrArg (fun x : K ↦ (x : E))
        (FiniteField.pow_card_sub_one_eq_one β₀ fun h0 ↦
          pow_ne_zero t hα.ne_zero (congrArg Subtype.val h0))
    have hdvd : s ∣ Nat.card K - 1 := by
      rw [← hα.orderOf_pow_right hst]; exact orderOf_dvd_of_pow_eq_one hpowE
    have hle : Nat.card F ^ m - 1 ≤ Nat.card F ^ Module.finrank F K - 1 := by
      rw [← hs, ← hcardK]; exact Nat.le_of_dvd (Nat.sub_pos_of_lt Finite.one_lt_card) hdvd
    exact (Nat.pow_le_pow_iff_right hq).mp (by omega)
  have hle_m : Module.finrank F K ≤ m := by
    obtain ⟨r, hp, hcardF⟩ := FiniteField.card F (ringChar F)
    have : Fact (ringChar F).Prime := ⟨hp⟩
    have : CharP E (ringChar F) := by rw [Algebra.ringChar_eq F E]; infer_instance
    have hadd (x y : E) : (x + y) ^ (Nat.card F ^ m) =
        x ^ (Nat.card F ^ m) + y ^ (Nat.card F ^ m) := by
      rw [show Nat.card F ^ m = (ringChar F) ^ ((r : ℕ) * m) by
        rw [Nat.card_eq_fintype_card, hcardF, pow_mul]]
      exact add_pow_char_pow x y (ringChar F) ((r : ℕ) * m)
    let K₀ : IntermediateField F E :=
      { carrier := {x : E | x ^ (Nat.card F ^ m) = x}
        mul_mem' := fun {x y} hx hy ↦ show (x * y) ^ _ = _ by rw [mul_pow, hx, hy]
        one_mem' := show (1 : E) ^ _ = 1 by simp
        add_mem' := fun {x y} hx hy ↦ show (x + y) ^ _ = _ by rw [hadd, hx, hy]
        zero_mem' := show (0 : E) ^ _ = 0 by simp
        inv_mem' := fun {x} hx ↦ show x⁻¹ ^ _ = _ by rw [inv_pow, hx]
        algebraMap_mem' := fun c ↦ show (algebraMap F E c) ^ _ = _ by
          rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card_pow m c] }
    have hmem : α ^ t ∈ K₀ := show (α ^ t) ^ (Nat.card F ^ m) = α ^ t by
      rw [show Nat.card F ^ m = s + 1 by rw [hs, Nat.sub_add_cancel hqm.le],
        pow_succ, hα.pow_right_pow_left hst, one_mul]
    have hle_K₀ := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hmem)
    let P : E[X] := X ^ (Nat.card F ^ m) - X
    have hdegP : P.natDegree ≤ Nat.card F ^ m :=
      (natDegree_sub_le_of_le (natDegree_X_pow_le _) (natDegree_X_le.trans hqm.le)).trans
        (max_self _).le
    have hP0 : P ≠ 0 := fun h0 ↦ one_ne_zero <| by
      have hc : P.coeff (Nat.card F ^ m) = 1 := by
        rw [coeff_sub, coeff_X_pow, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
          coeff_X_of_ne_one hqm.ne', sub_zero]
      rw [h0, coeff_zero] at hc; exact hc.symm
    have hcard_le : Fintype.card K ≤ P.natDegree := by
      rw [← Finset.card_univ, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
      exact Polynomial.card_le_degree_of_subset_roots fun y hy ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hy
        rw [mem_roots hP0, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]; exact hle_K₀ x.2
    exact (Nat.pow_le_pow_iff_right hq).mp <| by
      rw [← hcardK, Nat.card_eq_fintype_card]; exact hcard_le.trans hdegP
  exact le_antisymm hle_m hm_le

/-- Over `F⟮α ^ t⟯`, adjoining `α ^ s` spans all of `E` when `gcd(s, t) = 1`. -/
theorem adjoin_pow_left_eq_top {m s t : ℕ} {α : E} (hα : IsPrimitiveElement E α)
    (hm_pos : 0 < m) (hm : m ∣ Module.finrank F E) (hs : s = Nat.card F ^ m - 1)
    (ht : t = (Nat.card E - 1) / s) (hcop : Nat.Coprime s t) :
    IntermediateField.adjoin (IntermediateField.adjoin F {α ^ t}) {α ^ s} = ⊤ := by
  have hst := mul_div_eq_card_sub_one (F := F) (E := E) hm_pos hm hs ht
  let K := IntermediateField.adjoin F {α ^ t}
  ext x; simp only [IntermediateField.mem_top, iff_true]
  by_cases hx0 : x = 0; · exact hx0 ▸ zero_mem _
  obtain ⟨ij, hij⟩ := (deBruijnTorusElemEquiv hα hst hcop).surjective ⟨x, hx0⟩
  have hx : (α ^ t) ^ ij.1.val * (α ^ s) ^ ij.2.val = x := by
    simpa [deBruijnTorusElem_apply] using
      (coe_deBruijnTorusElemEquiv_apply hα hst hcop ij).symm.trans (congrArg Subtype.val hij)
  let β₀ : K := ⟨α ^ t, IntermediateField.mem_adjoin_simple_self F (α ^ t)⟩
  have hβ : (α ^ t) ^ ij.1.val ∈ IntermediateField.adjoin K {α ^ s} :=
    algebraMap_mem (IntermediateField.adjoin K {α ^ s}) (β₀ ^ ij.1.val)
  exact hx ▸ mul_mem hβ (pow_mem (IntermediateField.mem_adjoin_simple_self K (α ^ s)) _)

private lemma finrank_over_adjoin_pow_right {m s t : ℕ} {α : E} (hα : IsPrimitiveElement E α)
    (hm_pos : 0 < m) (hm : m ∣ Module.finrank F E) (hs : s = Nat.card F ^ m - 1)
    (ht : t = (Nat.card E - 1) / s) :
    Module.finrank (IntermediateField.adjoin F {α ^ t}) E = Module.finrank F E / m := by
  have hmul := Module.finrank_mul_finrank F (IntermediateField.adjoin F {α ^ t}) E
  rw [finrank_adjoin_pow_right hα hm_pos hm hs ht] at hmul
  exact Nat.eq_div_of_mul_eq_right hm_pos.ne' hmul

/-- The Kronecker basis `{ (α ^ t) ^ i * (α ^ s) ^ j | 0 ≤ i < m, 0 ≤ j < n / m }` of `E`
over `F`, constructed via `Module.Basis.smulTower`. -/
noncomputable def kroneckerBasis {m s t : ℕ} {α : E} (hm_pos : 0 < m)
    (hm : m ∣ Module.finrank F E) (hs : s = Nat.card F ^ m - 1) (ht : t = (Nat.card E - 1) / s)
    (hcop : Nat.Coprime s t) (hα : IsPrimitiveElement E α) :
    Module.Basis (Fin m × Fin (Module.finrank F E / m)) F E :=
  let pb₁ := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := F) (α ^ t))
  let pb₂ := (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral
    (R := IntermediateField.adjoin F {α ^ t}) (α ^ s))).map ((IntermediateField.equivOfEq
    (adjoin_pow_left_eq_top (F := F) hα hm_pos hm hs ht hcop)).trans IntermediateField.topEquiv)
  (pb₁.basis.reindex <| finCongr <|
    pb₁.finrank.symm.trans (finrank_adjoin_pow_right hα hm_pos hm hs ht)).smulTower
    (pb₂.basis.reindex <| finCongr <|
      pb₂.finrank.symm.trans (finrank_over_adjoin_pow_right hα hm_pos hm hs ht))

/-- Evaluation of `kroneckerBasis` at `(i, j)`. -/
theorem kroneckerBasis_apply {m s t : ℕ} {α : E} (hm_pos : 0 < m)
    (hm : m ∣ Module.finrank F E) (hs : s = Nat.card F ^ m - 1) (ht : t = (Nat.card E - 1) / s)
    (hcop : Nat.Coprime s t) (hα : IsPrimitiveElement E α)
    (ij : Fin m × Fin (Module.finrank F E / m)) :
    kroneckerBasis (F := F) hm_pos hm hs ht hcop hα ij = (α ^ t) ^ ij.1.1 * (α ^ s) ^ ij.2.1 := by
  dsimp only [kroneckerBasis]; rw [Module.Basis.smulTower_apply]
  change ((_ : Module.Basis (Fin m) F (IntermediateField.adjoin F {α ^ t})) ij.1 : E) *
    (_ : Module.Basis (Fin (Module.finrank F E / m))
      (IntermediateField.adjoin F {α ^ t}) E) ij.2 = _
  congr 1
  · rw [Module.Basis.reindex_apply, PowerBasis.coe_basis]; simp
  · rw [Module.Basis.reindex_apply, PowerBasis.coe_basis, PowerBasis.map_gen]; simp

/-- `kroneckerPattern` has cardinality `Module.finrank F E`. -/
theorem card_kroneckerPattern_eq_finrank {m s t : ℕ} (hm_pos : 0 < m)
    (hm : m ∣ Module.finrank F E) (hs : s = Nat.card F ^ m - 1)
    (ht : t = (Nat.card E - 1) / s) :
    (kroneckerPattern s t m (Module.finrank F E / m)).card = Module.finrank F E := by
  obtain ⟨_, hm_le, hk_le⟩ := kronecker_div_bounds (F := F) (E := E) hm_pos hm hs ht
  rw [card_kroneckerPattern hm_le hk_le, Nat.mul_div_cancel' hm]

/-- The Kronecker pattern is an `F`-basis pattern. -/
theorem isBasisPattern_kroneckerPattern {m s t : ℕ} {α : E} (hm_pos : 0 < m)
    (hm : m ∣ Module.finrank F E) (hs : s = Nat.card F ^ m - 1) (ht : t = (Nat.card E - 1) / s)
    (hcop : Nat.Coprime s t) (hα : IsPrimitiveElement E α) :
    IsBasisPattern F (α ^ t) (α ^ s) (kroneckerPattern s t m (Module.finrank F E / m)) := by
  obtain ⟨hst, hm_le, hk_le⟩ := kronecker_div_bounds (F := F) (E := E) hm_pos hm hs ht
  have : NeZero s := ⟨(pos_left_of_mul_eq_card_sub_one E hst).ne'⟩
  have : NeZero t := ⟨(pos_right_of_mul_eq_card_sub_one E hst).ne'⟩
  let S := kroneckerPattern s t m (Module.finrank F E / m)
  let e : Fin m × Fin (Module.finrank F E / m) ≃ ↑S :=
    { toFun := fun ij ↦ ⟨((ij.1.1 : ZMod s), (ij.2.1 : ZMod t)),
        (mem_kroneckerPattern_iff hm_le hk_le).mpr
          ⟨by simp [ZMod.val_natCast, Nat.mod_eq_of_lt (ij.1.2.trans_le hm_le)],
           by simp [ZMod.val_natCast, Nat.mod_eq_of_lt (ij.2.2.trans_le hk_le)]⟩⟩
      invFun := fun ab ↦ ⟨⟨ab.1.1.val, ((mem_kroneckerPattern_iff hm_le hk_le).mp ab.2).1⟩,
        ⟨ab.1.2.val, ((mem_kroneckerPattern_iff hm_le hk_le).mp ab.2).2⟩⟩
      left_inv := fun ⟨i, j⟩ ↦ Prod.ext
        (Fin.ext <| by simp [ZMod.val_natCast, Nat.mod_eq_of_lt (i.2.trans_le hm_le)])
        (Fin.ext <| by simp [ZMod.val_natCast, Nat.mod_eq_of_lt (j.2.trans_le hk_le)])
      right_inv := fun ⟨ab, _⟩ ↦
        Subtype.ext (Prod.ext (ZMod.natCast_zmod_val ab.1) (ZMod.natCast_zmod_val ab.2)) }
  let b' := (kroneckerBasis (F := F) hm_pos hm hs ht hcop hα).reindex e
  have hb' : ⇑b' = torusPatternElem (α ^ t) (α ^ s) S := by
    ext ⟨ab, hab⟩; obtain ⟨ij, hij⟩ := e.surjective ⟨ab, hab⟩
    rw [← hij, Module.Basis.reindex_apply, Equiv.symm_apply_apply, kroneckerBasis_apply]
    simp [e, deBruijnTorusElem_apply, ZMod.val_natCast,
      Nat.mod_eq_of_lt (ij.1.2.trans_le hm_le), Nat.mod_eq_of_lt (ij.2.2.trans_le hk_le)]
  rw [isBasisPattern_iff, isLinearlyIndependentPattern_iff, ← hb']
  exact ⟨b'.linearIndependent, b'.span_eq⟩

/-- The Kronecker pattern is a sampling pattern for `deBruijnTorus ψ (α ^ t) (α ^ s)`. -/
theorem isSamplingPattern_kroneckerPattern {m s t : ℕ} {α : E} {ψ : E →ₗ[F] F} (hψ : ψ ≠ 0)
    (hm_pos : 0 < m) (hm : m ∣ Module.finrank F E) (hs : s = Nat.card F ^ m - 1)
    (ht : t = (Nat.card E - 1) / s) (hcop : Nat.Coprime s t) (hα : IsPrimitiveElement E α) :
    IsSamplingPattern (deBruijnTorus ψ (α ^ t) (α ^ s))
      (kroneckerPattern s t m (Module.finrank F E / m)) := by
  rw [isSamplingPattern_iff_isBasisPattern hα (mul_div_eq_card_sub_one hm_pos hm hs ht)
    hcop hψ (card_kroneckerPattern_eq_finrank hm_pos hm hs ht)]
  exact isBasisPattern_kroneckerPattern hm_pos hm hs ht hcop hα

end Kronecker

/-! ### 4. Disjoint Subspaces Lemma and Recursive Pattern Extension -/

section RecursiveExtension
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma card_erase_zero_finrank {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    [DecidableEq V] [Module.Finite F V] :
    (Finset.univ.erase (0 : V)).card = Nat.card F ^ Module.finrank F V - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card,
    Module.natCard_eq_pow_finrank (K := F) (V := V)]

/-- Lemma 3.1: If `V, W ≤ E` are `F`-subspaces with `finrank F V + finrank F W ≤ finrank F E`,
then there exists `z ≠ 0` in `E` such that `V ⊓ z • W = ⊥`. -/
theorem exists_mul_disjoint_of_finrank_add_le [Finite E] (V W : Submodule F E)
    (hdim : Module.finrank F V + Module.finrank F W ≤ Module.finrank F E) :
    ∃ z : E, z ≠ 0 ∧ V ⊓ Submodule.map (LinearMap.mulLeft F z) W = ⊥ := by
  classical
  have hfinF : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have : Module.Finite F E := Module.Finite.of_finite
  let fE := Fintype.ofFinite E; let fV := Fintype.ofFinite V; let fW := Fintype.ofFinite W
  by_contra hall; push Not at hall
  let q := Nat.card F; let r := Module.finrank F V
  let s := Module.finrank F W; let n := Module.finrank F E
  have hq : 1 < q := Finite.one_lt_card
  let SV : Finset V := Finset.univ.erase 0; let SW : Finset W := Finset.univ.erase 0
  let NZ : Finset E := Finset.univ.erase 0
  let Q : Finset E := (SV ×ˢ SW).image fun vw ↦ (vw.1 : E) * (vw.2 : E)⁻¹
  have hsub : NZ ⊆ Q := fun z hz ↦ by
    obtain ⟨v, ⟨hvV, w, hwW, hwz⟩, hv0⟩ :=
      (Submodule.ne_bot_iff _).mp (hall z (Finset.mem_erase.mp hz).1)
    have hw0 : w ≠ 0 := by
      rintro rfl; simp only [LinearMap.mulLeft_apply, mul_zero] at hwz; exact hv0 hwz.symm
    exact Finset.mem_image.mpr ⟨(⟨v, hvV⟩, ⟨w, hwW⟩), Finset.mem_product.mpr
      ⟨Finset.mem_erase.mpr ⟨by simp [hv0], Finset.mem_univ _⟩,
        Finset.mem_erase.mpr ⟨by simp [hw0], Finset.mem_univ _⟩⟩,
      by dsimp only; rw [← hwz, LinearMap.mulLeft_apply, mul_inv_cancel_right₀ hw0 z]⟩
  have hle : q ^ n - 1 ≤ (q ^ r - 1) * (q ^ s - 1) := by
    calc q ^ n - 1 = NZ.card := (card_erase_zero_finrank (F := F) (V := E)).symm
      _ ≤ Q.card := Finset.card_le_card hsub
      _ ≤ (SV ×ˢ SW).card := Finset.card_image_le
      _ = (q ^ r - 1) * (q ^ s - 1) := by
        rw [Finset.card_product, card_erase_zero_finrank (F := F) (V := V),
          card_erase_zero_finrank (F := F) (V := W)]
  have hqn : 1 < q ^ n := Nat.one_lt_pow Module.finrank_pos.ne' hq
  by_cases hr : r = 0; · simp [hr] at hle; omega
  by_cases hs : s = 0; · simp [hs] at hle; omega
  have hqr := Nat.one_lt_pow hr hq; have hqs := Nat.one_lt_pow hs hq
  have hle_rs : q ^ r * q ^ s ≤ q ^ n := by rw [← pow_add]; exact Nat.pow_le_pow_right hq.le hdim
  have hid : (q ^ r - 1) * (q ^ s - 1) + (q ^ r - 1) + (q ^ s - 1) = q ^ r * q ^ s - 1 := by
    zify [hqr.le, hqs.le, show 1 ≤ q ^ r * q ^ s from Nat.mul_pos hqr.le hqs.le]; ring
  omega

private lemma isLinearlyIndependentPattern_torusShiftFinset {s t : ℕ} [NeZero s] [NeZero t]
    {β γ : E} (hβ : β ^ s = 1) (hγ : γ ^ t = 1) {S : Finset (ZMod s × ZMod t)}
    (hS : IsLinearlyIndependentPattern F β γ S) {ab : ZMod s × ZMod t}
    (hab : deBruijnTorusElem β γ ab ≠ 0) :
    IsLinearlyIndependentPattern F β γ (torusShiftFinset ab S) := by
  let e : ↑(torusShiftFinset ab S) ≃ ↑S :=
    { toFun := fun ij ↦ ⟨ij.1 - ab, mem_torusShiftFinset.mp ij.2⟩
      invFun := fun xy ↦ ⟨torusShift ab xy.1, mem_torusShiftFinset.mpr (by simp [xy.2])⟩
      left_inv := fun ij ↦ Subtype.ext (by simp)
      right_inv := fun xy ↦ Subtype.ext (by simp) }
  have hcomp : torusPatternElem β γ (torusShiftFinset ab S) =
      LinearMap.mulLeft F (deBruijnTorusElem β γ ab) ∘ torusPatternElem β γ S ∘ e := by
    ext ij; have hij : ij.1 = torusShift ab (e ij).1 := by simp [e]
    rw [torusPatternElem_apply, hij, deBruijnTorusElem_torusShift hβ hγ, mul_comm]; rfl
  rw [isLinearlyIndependentPattern_iff, hcomp]
  exact (hS.comp e e.injective).map' _ (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hab))

private lemma span_torusShiftFinset {s t : ℕ} [NeZero s] [NeZero t] {β γ : E}
    (hβ : β ^ s = 1) (hγ : γ ^ t = 1) (ab : ZMod s × ZMod t) (S : Finset (ZMod s × ZMod t)) :
    Submodule.span F (Set.range (torusPatternElem β γ (torusShiftFinset ab S))) =
      Submodule.map (LinearMap.mulLeft F (deBruijnTorusElem β γ ab))
        (Submodule.span F (Set.range (torusPatternElem β γ S))) := by
  rw [Submodule.map_span]; congr 1; ext x
  simp only [Set.mem_range, Set.mem_image, torusPatternElem_apply, Subtype.exists,
    mem_torusShiftFinset, LinearMap.mulLeft_apply]
  refine ⟨fun ⟨ij, hij, h⟩ ↦ ⟨deBruijnTorusElem β γ (ij - ab), ⟨ij - ab, hij, rfl⟩, h ▸ by
      rw [mul_comm, ← deBruijnTorusElem_torusShift hβ hγ, torusShift_apply, sub_add_cancel]⟩,
    fun ⟨_, ⟨xy, hxy, h1⟩, h2⟩ ↦ ⟨torusShift ab xy, by simpa using hxy, h2 ▸ h1 ▸ by
      rw [deBruijnTorusElem_torusShift hβ hγ, mul_comm]⟩⟩

/-- Theorem 3.2 (Extension of Independent Patterns): given linearly independent `S₁`, `S₂` with
`S₁.card + S₂.card ≤ Module.finrank F E`, there exists `ab` such that `torusShiftFinset ab S₂`
is disjoint from `S₁` and `S₁ ∪ torusShiftFinset ab S₂` is linearly independent. -/
theorem exists_torusShift_union_isLinearlyIndependentPattern [Finite E] {s t : ℕ} {α : E}
    (hα : IsPrimitiveElement E α) (hst : s * t = Nat.card E - 1) (hcop : Nat.Coprime s t)
    {S₁ S₂ : Finset (ZMod s × ZMod t)}
    (hS₁ : IsLinearlyIndependentPattern F (α ^ t) (α ^ s) S₁)
    (hS₂ : IsLinearlyIndependentPattern F (α ^ t) (α ^ s) S₂)
    (hcard : S₁.card + S₂.card ≤ Module.finrank F E) :
    ∃ ab : ZMod s × ZMod t, Disjoint S₁ (torusShiftFinset ab S₂) ∧
      IsLinearlyIndependentPattern F (α ^ t) (α ^ s) (S₁ ∪ torusShiftFinset ab S₂) := by
  classical
  have : NeZero s := ⟨(pos_left_of_mul_eq_card_sub_one E hst).ne'⟩
  have : NeZero t := ⟨(pos_right_of_mul_eq_card_sub_one E hst).ne'⟩
  let V₁ := Submodule.span F (Set.range (torusPatternElem (α ^ t) (α ^ s) S₁))
  let V₂ := Submodule.span F (Set.range (torusPatternElem (α ^ t) (α ^ s) S₂))
  have hdim : Module.finrank F V₁ + Module.finrank F V₂ ≤ Module.finrank F E := by
    simpa [V₁, V₂, finrank_span_eq_card hS₁, finrank_span_eq_card hS₂] using hcard
  obtain ⟨z, hz0, hdisj_sub⟩ := exists_mul_disjoint_of_finrank_add_le V₁ V₂ hdim
  obtain ⟨ab, hab⟩ := (deBruijnTorusElemEquiv hα hst hcop).surjective ⟨z, hz0⟩
  have hab_eq : deBruijnTorusElem (α ^ t) (α ^ s) ab = z :=
    (coe_deBruijnTorusElemEquiv_apply hα hst hcop ab).symm.trans (congrArg Subtype.val hab)
  let S₂' := torusShiftFinset ab S₂
  have hβ := hα.pow_right_pow_left hst; have hγ := hα.pow_left_pow_right hst
  have hdisj_fin : Disjoint S₁ S₂' := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    have hbot : deBruijnTorusElem (α ^ t) (α ^ s) p ∈
        V₁ ⊓ Submodule.map (LinearMap.mulLeft F z) V₂ :=
      ⟨Submodule.subset_span ⟨⟨p, hp1⟩, rfl⟩, by
        rw [← hab_eq, ← span_torusShiftFinset hβ hγ]; exact Submodule.subset_span ⟨⟨p, hp2⟩, rfl⟩⟩
    rw [hdisj_sub, Submodule.mem_bot] at hbot; exact deBruijnTorusElem_ne_zero hα p hbot
  have hS₂' := isLinearlyIndependentPattern_torusShiftFinset hβ hγ hS₂
    (deBruijnTorusElem_ne_zero hα ab)
  let eU : ↑S₁ ⊕ ↑S₂' ≃ ↑(S₁ ∪ S₂') :=
    { toFun := Sum.elim (fun p ↦ ⟨p.1, Finset.mem_union_left S₂' p.2⟩)
        (fun p ↦ ⟨p.1, Finset.mem_union_right S₁ p.2⟩)
      invFun := fun p ↦ if h : p.1 ∈ S₁ then Sum.inl ⟨p.1, h⟩
        else Sum.inr ⟨p.1, (Finset.mem_union.mp p.2).resolve_left h⟩
      left_inv := by rintro (p | p) <;> simp [p.2, Finset.disjoint_right.mp hdisj_fin]
      right_inv := fun p ↦ by by_cases h : p.1 ∈ S₁ <;> simp [h] }
  refine ⟨ab, hdisj_fin, ?_⟩
  rw [isLinearlyIndependentPattern_iff, Fintype.linearIndependent_iff]; intro g hg
  let g₁ : ↑S₁ → F := fun p ↦ g ⟨p.1, Finset.mem_union_left S₂' p.2⟩
  let g₂ : ↑S₂' → F := fun p ↦ g ⟨p.1, Finset.mem_union_right S₁ p.2⟩
  rw [← Equiv.sum_comp eU, Fintype.sum_sum_type] at hg
  have hg' : (∑ p : ↑S₁, g₁ p • torusPatternElem (α ^ t) (α ^ s) S₁ p) +
      (∑ p : ↑S₂', g₂ p • torusPatternElem (α ^ t) (α ^ s) S₂' p) = 0 := by
    simpa [eU, g₁, g₂] using hg
  have hmem2 : (∑ p : ↑S₂', g₂ p • torusPatternElem (α ^ t) (α ^ s) S₂' p) ∈
      Submodule.map (LinearMap.mulLeft F z) V₂ := by
    rw [← hab_eq, ← span_torusShiftFinset hβ hγ]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  have hbot : (∑ p : ↑S₁, g₁ p • torusPatternElem (α ^ t) (α ^ s) S₁ p) ∈
      V₁ ⊓ Submodule.map (LinearMap.mulLeft F z) V₂ :=
    ⟨Submodule.sum_mem V₁ fun p _ ↦ Submodule.smul_mem V₁ _ (Submodule.subset_span ⟨p, rfl⟩),
      by rw [eq_neg_of_add_eq_zero_left hg']; exact Submodule.neg_mem _ hmem2⟩
  rw [hdisj_sub, Submodule.mem_bot] at hbot
  have hzero2 : ∑ p : ↑S₂', g₂ p • torusPatternElem (α ^ t) (α ^ s) S₂' p = 0 := by
    rwa [hbot, zero_add] at hg'
  intro ⟨x, hx⟩; rcases Finset.mem_union.mp hx with hx1 | hx2
  · exact Fintype.linearIndependent_iff.mp hS₁ g₁ hbot ⟨x, hx1⟩
  · exact Fintype.linearIndependent_iff.mp hS₂' g₂ hzero2 ⟨x, hx2⟩

/-- Any linearly independent pattern `S₁` extends to an `F`-basis pattern `S ⊇ S₁`. -/
theorem exists_extension_isBasisPattern [Finite E] {s t : ℕ} {α : E}
    (hα : IsPrimitiveElement E α) (hst : s * t = Nat.card E - 1) (hcop : Nat.Coprime s t)
    {S₁ : Finset (ZMod s × ZMod t)}
    (hS₁ : IsLinearlyIndependentPattern F (α ^ t) (α ^ s) S₁) :
    ∃ S : Finset (ZMod s × ZMod t), S₁ ⊆ S ∧ IsBasisPattern F (α ^ t) (α ^ s) S := by
  suffices h : ∀ d : ℕ, ∀ T : Finset (ZMod s × ZMod t),
      IsLinearlyIndependentPattern F (α ^ t) (α ^ s) T → Module.finrank F E - T.card = d →
      ∃ S : Finset (ZMod s × ZMod t), T ⊆ S ∧ IsBasisPattern F (α ^ t) (α ^ s) S from
    h (Module.finrank F E - S₁.card) S₁ hS₁ rfl
  intro d; induction d with
  | zero =>
    intro T hT hd; have hle := hT.card_le_finrank
    exact ⟨T, Finset.Subset.rfl, (isBasisPattern_iff_card_eq_finrank hT).mpr (by omega)⟩
  | succ d ih =>
    intro T hT hd; have hlt : T.card < Module.finrank F E := by omega
    let S₀ : Finset (ZMod s × ZMod t) := {(0, 0)}
    have hS₀ : IsLinearlyIndependentPattern F (α ^ t) (α ^ s) S₀ := by
      rw [isLinearlyIndependentPattern_iff, Fintype.linearIndependent_iff]; intro g hg p
      rw [Fintype.sum_eq_single p fun q hq ↦ absurd (Subtype.ext
        ((Finset.mem_singleton.mp q.2).trans (Finset.mem_singleton.mp p.2).symm)) hq,
        torusPatternElem_apply, Finset.mem_singleton.mp p.2] at hg
      exact (smul_eq_zero.mp hg).resolve_right (deBruijnTorusElem_ne_zero hα (0, 0))
    obtain ⟨ab, hdisj, hTU⟩ := exists_torusShift_union_isLinearlyIndependentPattern hα hst hcop hT
      hS₀ (by rw [Finset.card_singleton]; omega)
    obtain ⟨S, hTS, hSB⟩ := ih (T ∪ torusShiftFinset ab S₀) hTU (by
      rw [Finset.card_union_of_disjoint hdisj, card_torusShiftFinset, Finset.card_singleton]
      omega)
    exact ⟨S, Finset.subset_union_left.trans hTS, hSB⟩

private lemma exists_repetitions_aux [Finite E] {s t : ℕ} {α : E} (hα : IsPrimitiveElement E α)
    (hst : s * t = Nat.card E - 1) (hcop : Nat.Coprime s t) {S₀ : Finset (ZMod s × ZMod t)}
    (hS₀ : IsLinearlyIndependentPattern F (α ^ t) (α ^ s) S₀) :
    ∀ k : ℕ, k * S₀.card ≤ Module.finrank F E →
      ∃ f : Fin k → ZMod s × ZMod t,
        ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
          (fun i ↦ torusShiftFinset (f i) S₀) ∧
        IsLinearlyIndependentPattern F (α ^ t) (α ^ s)
          (Finset.univ.biUnion fun i ↦ torusShiftFinset (f i) S₀) := by
  intro k; induction k with
  | zero =>
    refine fun _ ↦ ⟨Fin.elim0, fun i _ ↦ i.elim0, ?_⟩
    rw [isLinearlyIndependentPattern_iff, Fintype.linearIndependent_iff]
    intro _ _ i; exact absurd i.2 (by simp)
  | succ k ih =>
    intro hk
    obtain ⟨f, hdisj, hli⟩ := ih ((Nat.mul_le_mul_right S₀.card (Nat.le_succ k)).trans hk)
    let U : Finset (ZMod s × ZMod t) := Finset.univ.biUnion fun i ↦ torusShiftFinset (f i) S₀
    have hU_card : U.card = k * S₀.card := by
      rw [Finset.card_biUnion hdisj]; simp [card_torusShiftFinset]
    obtain ⟨ab, hdisj_ab, hli_ab⟩ := exists_torusShift_union_isLinearlyIndependentPattern hα hst
      hcop hli hS₀ (by rw [hU_card, ← Nat.succ_mul]; exact hk)
    let f' : Fin (k + 1) → ZMod s × ZMod t := Fin.snoc f ab
    have hbiU : (Finset.univ : Finset (Fin (k + 1))).biUnion
        (fun i ↦ torusShiftFinset (f' i) S₀) = U ∪ torusShiftFinset ab S₀ := by
      ext xy; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, U]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, hi⟩; induction i using Fin.lastCases with
        | last => right; simpa [f'] using hi
        | cast j => left; exact ⟨j, by simpa [f'] using hi⟩
      · rintro (⟨j, hj⟩ | h)
        · exact ⟨j.castSucc, by simpa [f'] using hj⟩
        · exact ⟨Fin.last k, by simpa [f'] using h⟩
    have hdisj' : ((Finset.univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))).PairwiseDisjoint
        (fun i ↦ torusShiftFinset (f' i) S₀) := fun i _ j _ hij ↦ by
      change Disjoint (torusShiftFinset (f' i) S₀) (torusShiftFinset (f' j) S₀); dsimp only [f']
      induction i using Fin.lastCases with
      | last => induction j using Fin.lastCases with
        | last => exact (hij rfl).elim
        | cast j₀ =>
          rw [Fin.snoc_last, Fin.snoc_castSucc]
          exact (hdisj_ab.mono_left (Finset.subset_biUnion_of_mem
            (fun i ↦ torusShiftFinset (f i) S₀) (Finset.mem_univ j₀))).symm
      | cast i₀ => induction j using Fin.lastCases with
        | last =>
          rw [Fin.snoc_castSucc, Fin.snoc_last]
          exact hdisj_ab.mono_left (Finset.subset_biUnion_of_mem
            (fun i ↦ torusShiftFinset (f i) S₀) (Finset.mem_univ i₀))
        | cast j₀ =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hdisj (Finset.mem_univ i₀) (Finset.mem_univ j₀) fun h ↦ hij (congrArg _ h)
    exact ⟨f', hdisj', hbiU ▸ hli_ab⟩

/-- Corollary 3.1 (Recursive Construction via Repetition, basis form): if `S₀` is linearly
independent with `S₀.card ∣ Module.finrank F E`, then `r = finrank F E / S₀.card` distinct shifts
yield pairwise disjoint translates whose union is an `F`-basis pattern. -/
theorem exists_repetitions_isBasisPattern [Finite E] {s t : ℕ} {α : E}
    (hα : IsPrimitiveElement E α) (hst : s * t = Nat.card E - 1) (hcop : Nat.Coprime s t)
    {S₀ : Finset (ZMod s × ZMod t)}
    (hS₀ : IsLinearlyIndependentPattern F (α ^ t) (α ^ s) S₀)
    (hdvd : S₀.card ∣ Module.finrank F E) :
    ∃ f : Fin (Module.finrank F E / S₀.card) → ZMod s × ZMod t,
      Function.Injective f ∧
      ((Finset.univ : Finset (Fin (Module.finrank F E / S₀.card))) :
        Set (Fin (Module.finrank F E / S₀.card))).PairwiseDisjoint
        (fun k ↦ torusShiftFinset (f k) S₀) ∧
      IsBasisPattern F (α ^ t) (α ^ s)
        (Finset.univ.biUnion fun k ↦ torusShiftFinset (f k) S₀) := by
  have hm_pos : 0 < S₀.card := Nat.pos_of_dvd_of_pos hdvd Module.finrank_pos
  have hmul : (Module.finrank F E / S₀.card) * S₀.card = Module.finrank F E :=
    Nat.div_mul_cancel hdvd
  obtain ⟨f, hdisj, hli⟩ := exists_repetitions_aux hα hst hcop hS₀
    (Module.finrank F E / S₀.card) hmul.le
  have hinj : Function.Injective f := fun k₁ k₂ hk ↦ by
    by_contra hne; obtain ⟨p, hp⟩ := Finset.card_pos.mp hm_pos
    have h1 : torusShift (f k₁) p ∈ torusShiftFinset (f k₁) S₀ :=
      mem_torusShiftFinset.mpr (by simpa using hp)
    have h2 : torusShift (f k₁) p ∈ torusShiftFinset (f k₂) S₀ := by
      rw [hk]; exact mem_torusShiftFinset.mpr (by simpa using hp)
    exact Finset.disjoint_left.mp (hdisj (Finset.mem_univ k₁) (Finset.mem_univ k₂) hne) h1 h2
  have hcard : (Finset.univ.biUnion fun k ↦ torusShiftFinset (f k) S₀).card =
      Module.finrank F E := by
    rw [Finset.card_biUnion hdisj]; simpa [card_torusShiftFinset] using hmul
  exact ⟨f, hinj, hdisj, (isBasisPattern_iff_card_eq_finrank hli).mpr hcard⟩

/-- Corollary 3.1 (Recursive Construction via Repetition, sampling form): if `S₀` is linearly
independent with `S₀.card ∣ Module.finrank F E`, then `r = finrank F E / S₀.card` distinct shifts
yield pairwise disjoint translates whose union is a sampling pattern. -/
theorem exists_repetitions_isSamplingPattern [Finite E] {s t : ℕ} {α : E}
    (hα : IsPrimitiveElement E α) (hst : s * t = Nat.card E - 1) (hcop : Nat.Coprime s t)
    {ψ : E →ₗ[F] F} (hψ : ψ ≠ 0) {S₀ : Finset (ZMod s × ZMod t)}
    (hS₀ : IsLinearlyIndependentPattern F (α ^ t) (α ^ s) S₀)
    (hdvd : S₀.card ∣ Module.finrank F E) :
    ∃ f : Fin (Module.finrank F E / S₀.card) → ZMod s × ZMod t,
      Function.Injective f ∧
      ((Finset.univ : Finset (Fin (Module.finrank F E / S₀.card))) :
        Set (Fin (Module.finrank F E / S₀.card))).PairwiseDisjoint
        (fun k ↦ torusShiftFinset (f k) S₀) ∧
      IsSamplingPattern (deBruijnTorus ψ (α ^ t) (α ^ s))
        (Finset.univ.biUnion fun k ↦ torusShiftFinset (f k) S₀) := by
  obtain ⟨f, hinj, hdisj, hbasis⟩ := exists_repetitions_isBasisPattern hα hst hcop hS₀ hdvd
  exact ⟨f, hinj, hdisj,
    (isSamplingPattern_iff_isBasisPattern hα hst hcop hψ hbasis.card_eq_finrank).mpr hbasis⟩

end RecursiveExtension

end Papers.arxiv_2506_19605
