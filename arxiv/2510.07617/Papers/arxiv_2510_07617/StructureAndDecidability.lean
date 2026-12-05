module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George M. Bergman, "Adjoining universal
   inverses to families of elements of free monoids", arXiv:2510.07617,
   https://arxiv.org/abs/2510.07617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07617.InvertibleElements
public import Papers.arxiv_2510_07617.SingletonAndBicyclic
public import Mathlib.Computability.RE
import Mathlib.Data.Finset.Sort

/-!
# Structural Trichotomy, Computable Word Problem, and Group Decidability

This module formalizes the structural trichotomy for monoids $\langle X : \mathbf{i}(S)\rangle$,
the normal-form and word-problem decision procedures when $X$ has decidable equality and $S$ is
finite, decidability of whether $\langle X : \mathbf{i}(S)\rangle$ is a group, and the strict
inclusion of invertible words into those of the special monoid $\langle X \mid w = 1 \;(w \in
S)\rangle$:

1. **Bicyclic submonoid embedding, non-identity idempotents, and structural trichotomy**:
   whenever an overlap-free set $T \subseteq \langle X\rangle \setminus \{1\}$ contains a word
   $w = w_1 w_2$ of length $> 1$, the elements $x = w_1$ and $y = w_2 \mathbf{i}(w)$ satisfy
   $x y = 1$ and $y x \ne 1$, embed the bicyclic monoid $\mathcal{B} \hookrightarrow \langle X :
   \mathbf{i}(T)\rangle$, exhibit one-sided invertible non-units, and produce a non-identity
   idempotent $y x$. Consequently, every $\langle X : \mathbf{i}(T)\rangle$ (and hence every
   $\langle X : \mathbf{i}(S)\rangle$ with $S$ finite) is either the free group $F(X)$, a monoid
   free product $F(X_0) * \langle X \setminus X_0\rangle$ with $X_0 \subsetneq X$, or contains
   an embedded bicyclic monoid, a non-identity idempotent, and a right-invertible non-unit.
2. **Word problem and group decidability**:
   over any alphabet $X$ with decidable equality and finite $S \subseteq \langle X\rangle$,
   a terminating length-reducing procedure `computeNormalFormFinset` computes canonical normal
   forms when $S$ is overlap-free, yielding `DecidableEq (FreeAdjoinInv X S)` via overlap-free
   reduction `reduceToOverlapFree S` and bounded inverse search. Moreover, $\langle X :
   \mathbf{i}(S)\rangle$ is a group if and only if $X \subseteq \mathrm{reduceToOverlapFree}(S)$,
   giving decidability for finite $X$ and a `ComputablePred` witness over `Fin k`.
3. **Strict inclusion into special monoids**:
   for $T = \{x^2 y^2, x^3 y^4\} \subseteq \langle x, y\rangle$, $T$ is overlap-free and $x$ is
   not invertible in $\langle x, y : \mathbf{i}(T)\rangle$, whereas $x$ becomes a unit in
   $\langle x, y \mid x^2 y^2 = 1,\, x^3 y^4 = 1\rangle$, establishing strictness of the inclusion
   of invertible words. On `Fin k`, undecidability of the group problem for finite special
   monoids forces the existence of finite $S$ for which this inclusion is strict.

All results are proved under standard Lean axioms.

## Main declarations

- Section 4:
  `Papers.arxiv_2510_07617.isNormalFormWord_suffix_invGen_prefix`,
  `Papers.arxiv_2510_07617.bicyclic_of_mem_overlapFree_split`,
  `Papers.arxiv_2510_07617.freeAdjoinInv_trichotomy_of_isOverlapFreeSet`,
  `Papers.arxiv_2510_07617.freeAdjoinInv_trichotomy_of_finite`,
  `Papers.arxiv_2510_07617.freeAdjoinInv_abstract_trichotomy_of_finite`.
- Section 6 (`\label{S.special}`, word & group decidability):
  `Papers.arxiv_2510_07617.computeNormalFormFinset`,
  `Papers.arxiv_2510_07617.isNormalFormWord_computeNormalFormFinset`,
  `Papers.arxiv_2510_07617.mk_computeNormalFormFinset`,
  `Papers.arxiv_2510_07617.computeNormalFormFinset_eq_normalFormWord`,
  `Papers.arxiv_2510_07617.decidableEqFreeAdjoinInvOfOverlapFree`,
  `Papers.arxiv_2510_07617.freeAdjoinInvEquivReduceToOverlapFree`,
  `Papers.arxiv_2510_07617.instDecidableEqFreeAdjoinInvFinset`,
  `Papers.arxiv_2510_07617.forall_isUnit_freeAdjoinInv_of_iff_forall_mem_of_isOverlapFreeSet`,
  `Papers.arxiv_2510_07617.forall_isUnit_freeAdjoinInv_of_iff_forall_mem_reduceToOverlapFree`,
  `Papers.arxiv_2510_07617.instDecidableForallIsUnitFreeAdjoinInvOf`,
  `Papers.arxiv_2510_07617.computablePred_forall_isUnit_freeAdjoinInv_of`.
- Section 6 (`\label{S.special}` & `(6.1)` `\label{d.inclusion}`):
  `Papers.arxiv_2510_07617.xSqYSqAndXCubeYPowFourSet`,
  `Papers.arxiv_2510_07617.isOverlapFreeSet_xSqYSqAndXCubeYPowFourSet`,
  `Papers.arxiv_2510_07617.not_isUnit_xSqYSqAndXCubeYPowFourSet_of_zero`,
  `Papers.arxiv_2510_07617.isUnit_specialMonoid_xSqYSqAndXCubeYPowFourSet_of_zero`,
  `Papers.arxiv_2510_07617.strict_inclusion_invertible_specialMonoid`,
  `Papers.arxiv_2510_07617.not_forall_eq_invertible_specialMonoid_of_undecidable`.

## Source correspondence

- `monoids_and_invs.tex`:
  - Abstract (lines 87–91) and Section 4 (`\label{S.observations}`, lines 736–758):
    `isNormalFormWord_suffix_invGen_prefix`, `bicyclic_of_mem_overlapFree_split`,
    `freeAdjoinInv_trichotomy_of_isOverlapFreeSet`, `freeAdjoinInv_trichotomy_of_finite`,
    `freeAdjoinInv_abstract_trichotomy_of_finite`.
  - Section 6 (`\label{S.special}`, lines 1070–1072, 1098–1122) & display `(6.1)`:
    `computeNormalFormFinset`, `decidableEqFreeAdjoinInvOfOverlapFree`,
    `freeAdjoinInvEquivReduceToOverlapFree`, `instDecidableEqFreeAdjoinInvFinset`,
    `forall_isUnit_freeAdjoinInv_of_iff_forall_mem_reduceToOverlapFree`,
    `instDecidableForallIsUnitFreeAdjoinInvOf`, `computablePred_forall_isUnit_freeAdjoinInv_of`,
    `xSqYSqAndXCubeYPowFourSet`, `strict_inclusion_invertible_specialMonoid`,
    `not_forall_eq_invertible_specialMonoid_of_undecidable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_07617

universe u

/-! ### 1. Bicyclic Embedding, Non-Identity Idempotents, and Structural Trichotomy -/

section StructuralTrichotomy

variable {X : Type u}

private lemma len_pos_of_ne_one' {α : Type*} {w : FreeMonoid α} (hw : w ≠ 1) :
    0 < w.toList.length :=
  Nat.pos_of_ne_zero fun h ↦ hw (FreeMonoid.ext (List.length_eq_zero_iff.mp h))

private lemma unique_inr_split {T : Set (FreeMonoid X)} {a₁ a₂ b₁ b₂ : FreeMonoid X}
    {t₁ t₂ : T}
    (h : embedWord X T a₁ * invGen T t₁ * embedWord X T b₁ =
      embedWord X T a₂ * invGen T t₂ * embedWord X T b₂) :
    a₁ = a₂ ∧ t₁ = t₂ ∧ b₁ = b₂ := by
  have hl : (a₁.toList.map Sum.inl) ++ (Sum.inr t₁ :: b₁.toList.map Sum.inl) =
      (a₂.toList.map Sum.inl) ++ (Sum.inr t₂ :: b₂.toList.map Sum.inl) := by
    simpa only [FreeMonoid.toList_mul, toList_embedWord, toList_invGen, List.singleton_append,
      List.append_assoc] using congrArg FreeMonoid.toList h
  have hlen : a₁.toList.length = a₂.toList.length := by
    by_contra hne
    wlog hlt : a₁.toList.length < a₂.toList.length generalizing a₁ a₂ b₁ b₂ t₁ t₂
    · exact this h.symm hl.symm (Ne.symm hne) (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm hne))
    have hget := congrArg (fun l : List (X ⊕ T) ↦ l[a₁.toList.length]?) hl
    rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simp [hlt])] at hget
    simp only [List.length_map, Nat.sub_self, List.getElem?_cons_zero, List.getElem?_map] at hget
    rcases h2 : a₂.toList[a₁.toList.length]? with - | x <;> rw [h2] at hget <;> cases hget
  rcases List.append_inj hl (by simpa using hlen) with ⟨ha, htail⟩
  injection htail with ht hb
  exact ⟨embedWord_injective X T (FreeMonoid.ext ha), Sum.inr.inj ht,
    embedWord_injective X T (FreeMonoid.ext hb)⟩

/-- If $w = w_1 w_2 \in T$ with $w_1 \ne 1$ and $w_2 \ne 1$, then the formal word
$w_2 \, \mathbf{i}(w) \, w_1 \in \langle X \oplus T\rangle$ is in normal form. -/
theorem isNormalFormWord_suffix_invGen_prefix {T : Set (FreeMonoid X)} {w w₁ w₂ : FreeMonoid X}
    (hw : w ∈ T) (hw₁₂ : w = w₁ * w₂) (hw₁ : w₁ ≠ 1) (hw₂ : w₂ ≠ 1) :
    IsNormalFormWord T (embedWord X T w₂ * invGen T ⟨w, hw⟩ * embedWord X T w₁) := by
  rw [isNormalFormWord_iff]; intro p q s
  have h_inr0 : ∀ z : FreeMonoid (X ⊕ T),
      Multiplicative.toAdd (inrCount z) = 0 → ∃ c : FreeMonoid X, z = embedWord X T c :=
    fun _ ↦ eq_embedWord_of_toAdd_inrCount_eq_zero
  have hsplit : ∀ {u v : FreeMonoid (X ⊕ T)},
      embedWord X T w₂ * invGen T ⟨w, hw⟩ * embedWord X T w₁ = u * invGen T s * v →
      ∃ a b : FreeMonoid X, u = embedWord X T a ∧ v = embedWord X T b := by
    intro u v h
    have hc := congrArg (fun z ↦ Multiplicative.toAdd (inrCount z)) h
    simp only [toAdd_inrCount_mul, toAdd_inrCount_embedWord, toAdd_inrCount_invGen] at hc
    rcases h_inr0 u (by omega) with ⟨a, rfl⟩; rcases h_inr0 v (by omega) with ⟨b, rfl⟩
    exact ⟨a, b, rfl, rfl⟩
  have hw_len := congrArg (fun z : FreeMonoid X ↦ z.toList.length) hw₁₂
  simp only [FreeMonoid.toList_mul, List.length_append] at hw_len
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h_assoc : embedWord X T w₂ * invGen T ⟨w, hw⟩ * embedWord X T w₁ =
        (p * embedWord X T s.1) * invGen T s * q := by simpa only [mul_assoc] using h
    rcases hsplit h_assoc with ⟨a, b, ha_eq, rfl⟩
    rcases unique_inr_split (a₁ := w₂) (a₂ := a) (b₁ := w₁) (b₂ := b) (t₁ := ⟨w, hw⟩) (t₂ := s)
        (by rw [ha_eq] at h_assoc; exact h_assoc) with ⟨hw₂_eq, rfl, _⟩
    have hc0 := congrArg (fun z ↦ Multiplicative.toAdd (inrCount z)) ha_eq
    simp only [toAdd_inrCount_mul, toAdd_inrCount_embedWord, add_zero] at hc0
    rcases h_inr0 p hc0 with ⟨c, rfl⟩
    have hca : c * w = a := embedWord_injective X T (by simpa only [map_mul] using ha_eq)
    have hlen := congrArg (fun z : FreeMonoid X ↦ z.toList.length) (hw₂_eq.trans hca.symm)
    have := len_pos_of_ne_one' hw₁
    simp only [FreeMonoid.toList_mul, List.length_append] at hlen; omega
  · have h_assoc : embedWord X T w₂ * invGen T ⟨w, hw⟩ * embedWord X T w₁ =
        p * invGen T s * (embedWord X T s.1 * q) := by simpa only [mul_assoc] using h
    rcases hsplit h_assoc with ⟨a, b, rfl, hb_eq⟩
    rcases unique_inr_split (a₁ := w₂) (a₂ := a) (b₁ := w₁) (b₂ := b) (t₁ := ⟨w, hw⟩) (t₂ := s)
        (by rw [hb_eq] at h_assoc; exact h_assoc) with ⟨_, rfl, hw₁_eq⟩
    have hc0 := congrArg (fun z ↦ Multiplicative.toAdd (inrCount z)) hb_eq
    simp only [toAdd_inrCount_mul, toAdd_inrCount_embedWord, zero_add] at hc0
    rcases h_inr0 q hc0 with ⟨d, rfl⟩
    have hdb : w * d = b := embedWord_injective X T (by simpa only [map_mul] using hb_eq)
    have hlen := congrArg (fun z : FreeMonoid X ↦ z.toList.length) (hw₁_eq.trans hdb.symm)
    have := len_pos_of_ne_one' hw₂
    simp only [FreeMonoid.toList_mul, List.length_append] at hlen; omega

/-- When $T \subseteq \langle X\rangle \setminus \{1\}$ is overlap-free and contains a nontrivial
factorization $w = w_1 w_2$ ($w_1, w_2 \ne 1$), the elements $x = w_1$ and $y = w_2 \mathbf{i}(w)$
in $\langle X : \mathbf{i}(T)\rangle$ satisfy $x y = 1$ and $y x \ne 1$, embed the bicyclic
monoid $\mathcal{B}$, yield one-sided invertible non-units, and produce a non-identity idempotent
$y x$. -/
theorem bicyclic_of_mem_overlapFree_split {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T)
    {w w₁ w₂ : FreeMonoid X} (hw : w ∈ T) (hw₁₂ : w = w₁ * w₂) (hw₁ : w₁ ≠ 1) (hw₂ : w₂ ≠ 1) :
    let x : FreeAdjoinInv X T := FreeAdjoinInv.of T w₁
    let y : FreeAdjoinInv X T := FreeAdjoinInv.of T w₂ * FreeAdjoinInv.inv T ⟨w, hw⟩
    ∃ hxy : x * y = 1,
      y * x ≠ 1 ∧
      (IsRightInvertible x ∧ ¬ IsLeftInvertible x ∧ ¬ IsUnit x) ∧
      (IsLeftInvertible y ∧ ¬ IsRightInvertible y ∧ ¬ IsUnit y) ∧
      ((y * x) * (y * x) = y * x ∧ y * x ≠ 1) ∧
      Function.Injective (bicyclicSubmonoidHom x y hxy) := by
  intro x y
  have hxy : x * y = 1 := freeAdjoinInv_of_mul_right_inv hw hw₁₂
  have hyx : y * x ≠ 1 := by
    intro hyx1
    let u : FreeMonoid (X ⊕ T) := embedWord X T w₂ * invGen T ⟨w, hw⟩ * embedWord X T w₁
    have hnf_eq := (mk_eq_mk_iff_normalFormWord_eq hT).mp (by
      simpa only [u, map_mul, FreeAdjoinInv.mk_embedWord, FreeAdjoinInv.mk_invGen, map_one]
        using hyx1 : FreeAdjoinInv.mk T u = FreeAdjoinInv.mk T 1)
    rw [normalFormWord_mk_of_isNormalFormWord hT
        (isNormalFormWord_suffix_invGen_prefix hw hw₁₂ hw₁ hw₂),
      normalFormWord_mk_of_isNormalFormWord hT (isNormalFormWord_one T)] at hnf_eq
    have hlen := congrArg (fun z : FreeMonoid (X ⊕ T) ↦ z.toList.length) hnf_eq
    simp only [FreeMonoid.toList_mul, List.length_append, toList_invGen,
      List.length_singleton, FreeMonoid.toList_one, List.length_nil] at hlen; omega
  have hx_not_li : ¬ IsLeftInvertible x := fun ⟨l, hl⟩ ↦
    hyx (eq_of_left_inv_of_right_inv hl hxy ▸ hl)
  have hy_not_ri : ¬ IsRightInvertible y := fun ⟨r, hr⟩ ↦
    hyx (eq_of_left_inv_of_right_inv hxy hr ▸ hr)
  have hb := bicyclicSubmonoidHom_injective_iff hxy
  exact ⟨hxy, hyx, ⟨⟨y, hxy⟩, hx_not_li, fun ⟨u, hu⟩ ↦ hx_not_li ⟨↑u⁻¹, hu ▸ u.inv_mul⟩⟩,
    ⟨⟨x, hxy⟩, hy_not_ri, fun ⟨u, hu⟩ ↦ hy_not_ri ⟨↑u⁻¹, hu ▸ u.mul_inv⟩⟩,
    ⟨hb.2, hyx⟩, hb.1.mpr hyx⟩

private lemma exists_split_of_not_subset_range_of {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T)
    (hnot : ¬ (T ⊆ Set.range FreeMonoid.of)) :
    ∃ (w w₁ w₂ : FreeMonoid X), w ∈ T ∧ w = w₁ * w₂ ∧ w₁ ≠ 1 ∧ w₂ ≠ 1 := by
  rcases Set.not_subset.mp hnot with ⟨w, hwT, hw_not_gen⟩
  cases hl : w.toList with
  | nil => exact False.elim (hT.ne_one hwT (FreeMonoid.ext hl))
  | cons a tl => cases tl with
    | nil => exact False.elim (hw_not_gen ⟨a, FreeMonoid.ext hl.symm⟩)
    | cons b rest =>
      refine ⟨w, FreeMonoid.of a, FreeMonoid.ofList (b :: rest), hwT,
        FreeMonoid.ext (by simp [hl]), FreeMonoid.of_ne_one a, fun h0 ↦ ?_⟩
      have := congrArg FreeMonoid.toList h0; simp at this

/-- **Structural trichotomy for overlap-free $\langle X : \mathbf{i}(T)\rangle$**:
for any overlap-free subset $T \subseteq \langle X\rangle \setminus \{1\}$, either:
1. $T = \mathrm{range}(\mathrm{of})$ and $\langle X : \mathbf{i}(T)\rangle \simeq^* F(X)$;
2. $T \subsetneq \mathrm{range}(\mathrm{of})$ and $\langle X : \mathbf{i}(T)\rangle \simeq^*
   F(X_0) * \langle X \setminus X_0\rangle$ for $X_0 = \mathrm{of}^{-1}(T) \subsetneq X$; or
3. $T \not\subseteq \mathrm{range}(\mathrm{of})$ and $\langle X : \mathbf{i}(T)\rangle$ admits an
   injective homomorphism from the bicyclic monoid $\mathcal{B}$, contains a non-identity
   idempotent, and contains a right-invertible element that is not a two-sided unit. -/
theorem freeAdjoinInv_trichotomy_of_isOverlapFreeSet {T : Set (FreeMonoid X)}
    (hT : IsOverlapFreeSet T) :
    (T = Set.range FreeMonoid.of ∧ Nonempty (FreeAdjoinInv X T ≃* FreeGroup X)) ∨
    (T ⊂ Set.range FreeMonoid.of ∧
      ∃ X₀ : Set X, X₀ ≠ Set.univ ∧
        Nonempty (FreeAdjoinInv X T ≃*
          Monoid.Coprod (FreeGroup X₀) (FreeMonoid (X₀ᶜ : Set X)))) ∨
    (¬ (T ⊆ Set.range FreeMonoid.of) ∧
      (∃ (x y : FreeAdjoinInv X T) (hxy : x * y = 1),
        Function.Injective (bicyclicSubmonoidHom x y hxy)) ∧
      (∃ e : FreeAdjoinInv X T, e * e = e ∧ e ≠ 1) ∧
      (∃ x : FreeAdjoinInv X T, IsRightInvertible x ∧ ¬ IsUnit x)) := by
  by_cases hsub : T ⊆ Set.range FreeMonoid.of
  · by_cases heq : T = Set.range FreeMonoid.of
    · subst heq; exact Or.inl ⟨rfl, ⟨freeAdjoinInvRangeOfMulEquivFreeGroup X⟩⟩
    · refine Or.inr (Or.inl ⟨ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩, FreeMonoid.of ⁻¹' T,
        fun huniv ↦ heq ?_, ⟨freeAdjoinInvSubsetRangeOfMulEquivCoprod T hsub⟩⟩)
      have himg := Set.image_preimage_eq_of_subset hsub; rw [huniv, Set.image_univ] at himg
      exact himg.symm
  · rcases exists_split_of_not_subset_range_of hT hsub with ⟨w, w₁, w₂, hwT, hw₁₂, hw₁, hw₂⟩
    rcases bicyclic_of_mem_overlapFree_split hT hwT hw₁₂ hw₁ hw₂ with
      ⟨hxy, _, ⟨hx_ri, _, hx_nu⟩, _, ⟨hidemp_sq, hidemp_ne⟩, hinj⟩
    exact Or.inr (Or.inr ⟨hsub, ⟨_, _, hxy, hinj⟩, ⟨_, hidemp_sq, hidemp_ne⟩, ⟨_, hx_ri, hx_nu⟩⟩)

/-- **Structural trichotomy for finitely presented $\langle X : \mathbf{i}(S)\rangle$**:
for any finite subset $S \subseteq \langle X\rangle$, passing to its unique overlap-free
inverse-equivalent representative $T$ yields the three structural cases: free group $F(X)$,
monoid free product $F(X_0) * \langle X \setminus X_0\rangle$ with $X_0 \subsetneq X$, or
embedding of the bicyclic monoid with a non-identity idempotent and a right-invertible non-unit. -/
theorem freeAdjoinInv_trichotomy_of_finite {S : Set (FreeMonoid X)} (hS : S.Finite) :
    ∃ T : Set (FreeMonoid X), T.Finite ∧ IsOverlapFreeSet T ∧ IsInverseEquiv T S ∧
      ((T = Set.range FreeMonoid.of ∧ Nonempty (FreeAdjoinInv X S ≃* FreeGroup X)) ∨
       (T ⊂ Set.range FreeMonoid.of ∧
         ∃ X₀ : Set X, X₀ ≠ Set.univ ∧
           Nonempty (FreeAdjoinInv X S ≃*
             Monoid.Coprod (FreeGroup X₀) (FreeMonoid (X₀ᶜ : Set X)))) ∨
       (¬ (T ⊆ Set.range FreeMonoid.of) ∧
         (∃ (x y : FreeAdjoinInv X S) (hxy : x * y = 1),
           Function.Injective (bicyclicSubmonoidHom x y hxy)) ∧
         (∃ e : FreeAdjoinInv X S, e * e = e ∧ e ≠ 1) ∧
         (∃ x : FreeAdjoinInv X S, IsRightInvertible x ∧ ¬ IsUnit x))) := by
  rcases exists_finite_overlapFree_isInverseEquiv hS with ⟨T, hT_fin, hT_of, hTS⟩
  let e : FreeAdjoinInv X T ≃* FreeAdjoinInv X S := hTS.freeAdjoinInvMulEquiv
  refine ⟨T, hT_fin, hT_of, hTS, ?_⟩
  rcases freeAdjoinInv_trichotomy_of_isOverlapFreeSet hT_of with
    ⟨h1, ⟨iso1⟩⟩ | ⟨h2, X₀, hX₀, ⟨iso2⟩⟩ | ⟨h3, ⟨x, y, hxy, hinj⟩, ⟨idemp, hid_sq, hid_ne⟩,
      ⟨u, hu_ri, hu_nu⟩⟩
  · exact Or.inl ⟨h1, ⟨e.symm.trans iso1⟩⟩
  · exact Or.inr (Or.inl ⟨h2, X₀, hX₀, ⟨e.symm.trans iso2⟩⟩)
  · have hexy : e x * e y = 1 := by rw [← map_mul, hxy, map_one]
    have hcomp : bicyclicSubmonoidHom (e x) (e y) hexy =
        e.toMonoidHom.comp (bicyclicSubmonoidHom x y hxy) := by
      ext z; simp only [bicyclicSubmonoidHom_apply, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, map_mul, map_pow]
    refine Or.inr (Or.inr ⟨h3, ⟨e x, e y, hexy, hcomp ▸ e.injective.comp hinj⟩,
      ⟨e idemp, by rw [← map_mul, hid_sq],
        fun h0 ↦ hid_ne (e.injective (h0.trans (map_one e).symm))⟩,
      ⟨e u, hu_ri.map e.toMonoidHom, fun h0 ↦ hu_nu ((MulEquiv.isUnit_map e).mp h0)⟩⟩)

/-- Abstract-statement trichotomy for $\langle X : \mathbf{i}(S)\rangle$ with $S$ finite:
either $\langle X : \mathbf{i}(S)\rangle \simeq^* F(X)$, or $\langle X : \mathbf{i}(S)\rangle
\simeq^* F(X_0) * \langle X \setminus X_0\rangle$ for some proper subset $X_0 \subsetneq X$,
or $\langle X : \mathbf{i}(S)\rangle$ contains a one-sided invertible element that is not
two-sided invertible. -/
theorem freeAdjoinInv_abstract_trichotomy_of_finite {S : Set (FreeMonoid X)} (hS : S.Finite) :
    Nonempty (FreeAdjoinInv X S ≃* FreeGroup X) ∨
    (∃ X₀ : Set X, X₀ ≠ Set.univ ∧
      Nonempty (FreeAdjoinInv X S ≃*
        Monoid.Coprod (FreeGroup X₀) (FreeMonoid (X₀ᶜ : Set X)))) ∨
    (∃ x : FreeAdjoinInv X S, IsOneSidedInvertible x ∧ ¬ IsUnit x) := by
  rcases freeAdjoinInv_trichotomy_of_finite hS with
    ⟨_, _, _, _, ⟨_, h1⟩ | ⟨_, X₀, hX₀, h2⟩ | ⟨_, _, _, ⟨x, hx_ri, hx_nu⟩⟩⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨X₀, hX₀, h2⟩)
  · exact Or.inr (Or.inr ⟨x, Or.inl hx_ri, hx_nu⟩)

end StructuralTrichotomy

/-! ### 2. Normal Forms, Word Problem, and Group Decidability -/

section ComputableWordProblem

private def decEqFreeMonoid' {α : Type*} [DecidableEq α] : DecidableEq (FreeMonoid α) :=
  fun u v ↦ decidable_of_iff (u.toList = v.toList) FreeMonoid.ext_iff.symm

private noncomputable def reduceHeadList {X : Type u} [DecidableEq X]
    (T : Finset (FreeMonoid X)) (L : List (X ⊕ (T : Set (FreeMonoid X)))) :
    Option (List (X ⊕ (T : Set (FreeMonoid X)))) :=
  let _ : DecidableEq (FreeMonoid X) := decEqFreeMonoid'
  T.attach.toList.findSome? fun t ↦
    let pref₁ : List (X ⊕ (T : Set (FreeMonoid X))) := t.1.toList.map Sum.inl ++ [Sum.inr t]
    let pref₂ : List (X ⊕ (T : Set (FreeMonoid X))) := Sum.inr t :: t.1.toList.map Sum.inl
    if L.take pref₁.length = pref₁ then some (L.drop pref₁.length)
    else if L.take pref₂.length = pref₂ then some (L.drop pref₂.length)
    else none

private def firstInr? {α β : Type*} : List (α ⊕ β) → Option β
  | [] => none | .inl _ :: xs => firstInr? xs | .inr b :: _ => some b

private lemma firstInr?_map_inl_append {α β : Type*} (l : List α) (b : β) (rest : List (α ⊕ β)) :
    firstInr? (l.map Sum.inl ++ Sum.inr b :: rest) = some b := by
  induction l <;> simp [firstInr?, *]

private lemma firstInr?_eq_of_take {α β : Type*} {L pref : List (α ⊕ β)} {b : β}
    (hp : firstInr? pref = some b) (ht : L.take pref.length = pref) : firstInr? L = some b := by
  induction pref generalizing L with
  | nil => simp [firstInr?] at hp
  | cons x xs ih =>
    cases L with
    | nil => simp at ht
    | cons y ys =>
      simp only [List.length_cons, List.take_succ_cons, List.cons.injEq] at ht
      rcases ht with ⟨rfl, ht'⟩
      cases y with
      | inl _ => simpa [firstInr?] using ih hp ht'
      | inr _ => simpa [firstInr?] using hp

private lemma reduceHeadList_some_iff {X : Type u} [DecidableEq X] (T : Finset (FreeMonoid X))
    (L L' : List (X ⊕ (T : Set (FreeMonoid X)))) :
    reduceHeadList T L = some L' ↔
      ∃ t : (T : Set (FreeMonoid X)),
        (L = (t.1.toList.map Sum.inl ++ [Sum.inr t]) ++ L' ∨
         L = (Sum.inr t :: t.1.toList.map Sum.inl) ++ L') := by
  let _ : DecidableEq (FreeMonoid X) := decEqFreeMonoid'
  unfold reduceHeadList; rw [List.findSome?_eq_some_iff]
  have huniq : ∀ (s t : (T : Set (FreeMonoid X))), firstInr? L = some t →
      (have pref₁ : List (X ⊕ (T : Set (FreeMonoid X))) := s.1.toList.map Sum.inl ++ [Sum.inr s]
       have pref₂ : List (X ⊕ (T : Set (FreeMonoid X))) := Sum.inr s :: s.1.toList.map Sum.inl
       if L.take pref₁.length = pref₁ then some (L.drop pref₁.length)
       else if L.take pref₂.length = pref₂ then some (L.drop pref₂.length)
       else none) = none ∨ s = t := by
    intro s t hLt; dsimp only; split_ifs with h1 h2
    · have hLs := firstInr?_eq_of_take (by simpa using firstInr?_map_inl_append s.1.toList s []) h1
      rw [hLt] at hLs; exact Or.inr (Option.some.inj hLs.symm)
    · have hLs := firstInr?_eq_of_take rfl h2
      rw [hLt] at hLs; exact Or.inr (Option.some.inj hLs.symm)
    · exact Or.inl rfl
  refine ⟨fun ⟨l₁, t, l₂, _, hstep, _⟩ ↦ ?_, fun ⟨t, hL⟩ ↦ ?_⟩
  · dsimp only at hstep; split_ifs at hstep with h1 h2
    · injection hstep with hL'
      have htake := List.take_append_drop (t.1.toList.map Sum.inl ++ [Sum.inr t]).length L
      rw [h1, hL'] at htake; exact ⟨t, Or.inl htake.symm⟩
    · injection hstep with hL'
      have htake := List.take_append_drop (Sum.inr t :: t.1.toList.map Sum.inl).length L
      rw [h2, hL'] at htake; exact ⟨t, Or.inr htake.symm⟩
  · rcases List.mem_iff_append.mp (Finset.mem_toList.mpr (Finset.mem_attach T t)) with
      ⟨l₁, l₂, hattach⟩
    have hnotmem : ∀ s ∈ l₁, s ≠ t := fun s hs hst ↦ by
      subst hst; have hnd := Finset.nodup_toList T.attach
      rw [hattach, List.nodup_append] at hnd; exact hnd.2.2 s hs s (List.mem_cons_self ..) rfl
    cases hL with
    | inl hL1 =>
      have hLt : firstInr? L = some t := by
        rw [hL1, List.append_assoc, List.singleton_append]; exact firstInr?_map_inl_append _ _ _
      refine ⟨l₁, t, l₂, hattach, ?_, fun s hs ↦ (huniq s t hLt).resolve_right (hnotmem s hs)⟩
      dsimp only
      rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn (by rw [hL1, List.take_left]))),
        hL1, List.drop_left]
    | inr hL2 =>
      let pref₁ : List (X ⊕ (T : Set (FreeMonoid X))) := t.1.toList.map Sum.inl ++ [Sum.inr t]
      refine ⟨l₁, t, l₂, hattach, ?_, fun s hs ↦
        (huniq s t (hL2 ▸ rfl)).resolve_right (hnotmem s hs)⟩
      dsimp only
      by_cases h1 : L.take pref₁.length = pref₁
      · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h1))]
        have hlen : pref₁.length = (Sum.inr t :: t.1.toList.map Sum.inl).length := by simp [pref₁]
        rw [hlen, hL2, List.drop_left]
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
          ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn (by rw [hL2, List.take_left]))),
          hL2, List.drop_left]

private lemma reduceHeadList_none_iff {X : Type u} [DecidableEq X] (T : Finset (FreeMonoid X))
    (L : List (X ⊕ (T : Set (FreeMonoid X)))) :
    reduceHeadList T L = none ↔
      ∀ (t : (T : Set (FreeMonoid X))) (q : List (X ⊕ (T : Set (FreeMonoid X)))),
        L ≠ (t.1.toList.map Sum.inl ++ [Sum.inr t]) ++ q ∧
        L ≠ (Sum.inr t :: t.1.toList.map Sum.inl) ++ q := by
  refine ⟨fun hnone t q ↦ ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩, fun hall ↦ ?_⟩
  · have := (reduceHeadList_some_iff T L q).mpr ⟨t, Or.inl h1⟩; rw [hnone] at this; cases this
  · have := (reduceHeadList_some_iff T L q).mpr ⟨t, Or.inr h2⟩; rw [hnone] at this; cases this
  · cases h : reduceHeadList T L with
    | none => rfl
    | some L' =>
      rcases (reduceHeadList_some_iff T L L').mp h with ⟨t, h1 | h2⟩
      · exact False.elim ((hall t L').1 h1)
      · exact False.elim ((hall t L').2 h2)

private noncomputable def reduceStepList {X : Type u} [DecidableEq X]
    (T : Finset (FreeMonoid X)) :
    List (X ⊕ (T : Set (FreeMonoid X))) → Option (List (X ⊕ (T : Set (FreeMonoid X))))
  | [] => reduceHeadList T []
  | a :: as => match reduceHeadList T (a :: as) with
    | some L' => some L' | none => (reduceStepList T as).map (a :: ·)

private lemma length_lt_of_reduceStepList {X : Type u} [DecidableEq X] {T : Finset (FreeMonoid X)}
    {L L' : List (X ⊕ (T : Set (FreeMonoid X)))} (h : reduceStepList T L = some L') :
    L'.length < L.length := by
  induction L generalizing L' with
  | nil =>
    unfold reduceStepList at h
    rcases (reduceHeadList_some_iff T [] L').mp h with ⟨_, h1 | h2⟩ <;>
      (have := congrArg List.length ‹_›; simp at this)
  | cons a as ih =>
    unfold reduceStepList at h
    cases hh : reduceHeadList T (a :: as) with
    | some M =>
      rw [hh] at h; injection h with hM; subst hM
      rcases (reduceHeadList_some_iff T (a :: as) M).mp hh with ⟨_, h1 | h2⟩ <;>
        (have := congrArg List.length ‹_›
         simp only [List.length_cons, List.length_append, List.length_map] at this ⊢; omega)
    | none =>
      rw [hh, Option.map_eq_some_iff] at h; rcases h with ⟨M, hM, rfl⟩; have := ih hM; simp; omega

private lemma mk_ofList_eq_of_reduceStepList {X : Type u} [DecidableEq X]
    {T : Finset (FreeMonoid X)} {L L' : List (X ⊕ (T : Set (FreeMonoid X)))}
    (h : reduceStepList T L = some L') :
    FreeAdjoinInv.mk (T : Set (FreeMonoid X)) (FreeMonoid.ofList L) =
      FreeAdjoinInv.mk (T : Set (FreeMonoid X)) (FreeMonoid.ofList L') := by
  induction L generalizing L' with
  | nil =>
    unfold reduceStepList at h
    rcases (reduceHeadList_some_iff T [] L').mp h with ⟨_, h1 | h2⟩ <;>
      (have := congrArg List.length ‹_›; simp at this)
  | cons a as ih =>
    unfold reduceStepList at h
    cases hh : reduceHeadList T (a :: as) with
    | some M =>
      rw [hh] at h; injection h with hM; subst hM
      rcases (reduceHeadList_some_iff T (a :: as) M).mp hh with ⟨t, h1 | h2⟩
      · rw [show FreeMonoid.ofList (a :: as) =
            (embedWord X (T : Set (FreeMonoid X)) t.1 * invGen (T : Set (FreeMonoid X)) t) *
              FreeMonoid.ofList M from FreeMonoid.ext (by
            simpa only [FreeMonoid.toList_ofList, FreeMonoid.toList_mul, toList_embedWord,
              toList_invGen, List.singleton_append, List.append_assoc] using h1),
          map_mul, map_mul, FreeAdjoinInv.mk_embedWord, FreeAdjoinInv.mk_invGen,
          FreeAdjoinInv.of_mul_inv, one_mul]
      · rw [show FreeMonoid.ofList (a :: as) =
            (invGen (T : Set (FreeMonoid X)) t * embedWord X (T : Set (FreeMonoid X)) t.1) *
              FreeMonoid.ofList M from FreeMonoid.ext (by
            simpa only [FreeMonoid.toList_ofList, FreeMonoid.toList_mul, toList_embedWord,
              toList_invGen, List.singleton_append, List.append_assoc] using h2),
          map_mul, map_mul, FreeAdjoinInv.mk_embedWord, FreeAdjoinInv.mk_invGen,
          FreeAdjoinInv.inv_mul_of, one_mul]
    | none =>
      rw [hh, Option.map_eq_some_iff] at h; rcases h with ⟨M, hM, rfl⟩
      rw [FreeMonoid.ofList_cons, FreeMonoid.ofList_cons, map_mul, map_mul, ih hM]

private lemma reduceStepList_none_iff {X : Type u} [DecidableEq X] (T : Finset (FreeMonoid X))
    (L : List (X ⊕ (T : Set (FreeMonoid X)))) :
    reduceStepList T L = none ↔
      IsNormalFormWord (T : Set (FreeMonoid X)) (FreeMonoid.ofList L) := by
  rw [isNormalFormWord_iff]
  induction L with
  | nil =>
    unfold reduceStepList; rw [reduceHeadList_none_iff]
    refine ⟨fun _ p q t ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun _ t q ↦ ⟨by simp, by simp⟩⟩ <;>
      (have := congrArg (fun z : FreeMonoid (X ⊕ (T : Set (FreeMonoid X))) ↦ z.toList.length) h
       simp at this)
  | cons a as ih =>
    unfold reduceStepList
    cases hh : reduceHeadList T (a :: as) with
    | some L' =>
      simp only [reduceCtorEq, false_iff, not_forall, not_and_or, not_ne_iff]
      rcases (reduceHeadList_some_iff T (a :: as) L').mp hh with ⟨t, h1 | h2⟩
      · refine ⟨1, FreeMonoid.ofList L', t, Or.inl (FreeMonoid.ext ?_)⟩
        simpa only [FreeMonoid.toList_ofList, one_mul, FreeMonoid.toList_mul, toList_embedWord,
          toList_invGen, List.singleton_append, List.append_assoc] using h1
      · refine ⟨1, FreeMonoid.ofList L', t, Or.inr (FreeMonoid.ext ?_)⟩
        simpa only [FreeMonoid.toList_ofList, one_mul, FreeMonoid.toList_mul, toList_embedWord,
          toList_invGen, List.singleton_append, List.append_assoc] using h2
    | none =>
      simp only [Option.map_eq_none_iff, ih]
      have hhead := (reduceHeadList_none_iff T (a :: as)).mp hh
      refine ⟨fun has p q t ↦ ?_, fun hall p q t ↦ ?_⟩
      · cases hp : p.toList with
        | nil =>
          have hp1 : p = 1 := FreeMonoid.ext hp; subst hp1
          refine ⟨fun h ↦ (hhead t q.toList).1 ?_, fun h ↦ (hhead t q.toList).2 ?_⟩ <;>
            simpa only [FreeMonoid.toList_ofList, one_mul, FreeMonoid.toList_mul, toList_embedWord,
              toList_invGen, List.singleton_append, List.append_assoc] using
              congrArg FreeMonoid.toList h
        | cons b bs =>
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
            (have hl := congrArg FreeMonoid.toList h
             simp only [hp, FreeMonoid.toList_mul, List.cons_append] at hl
             injection hl with _ htail)
          · exact (has (FreeMonoid.ofList bs) q t).1
              (FreeMonoid.ext (by simpa [FreeMonoid.toList_mul] using htail))
          · exact (has (FreeMonoid.ofList bs) q t).2
              (FreeMonoid.ext (by simpa [FreeMonoid.toList_mul] using htail))
      · exact ⟨fun h ↦ (hall (FreeMonoid.of a * p) q t).1
            (by rw [FreeMonoid.ofList_cons, h]; simp only [mul_assoc]),
          fun h ↦ (hall (FreeMonoid.of a * p) q t).2
            (by rw [FreeMonoid.ofList_cons, h]; simp only [mul_assoc])⟩

private noncomputable def computeNormalFormList {X : Type u} [DecidableEq X]
    (T : Finset (FreeMonoid X))
    (L : List (X ⊕ (T : Set (FreeMonoid X)))) : List (X ⊕ (T : Set (FreeMonoid X))) :=
  match h : reduceStepList T L with
  | none => L
  | some L' =>
    have : L'.length < L.length := length_lt_of_reduceStepList h
    computeNormalFormList T L'
termination_by L.length

private lemma computeNormalFormList_spec {X : Type u} [DecidableEq X] (T : Finset (FreeMonoid X))
    (L : List (X ⊕ (T : Set (FreeMonoid X)))) :
    IsNormalFormWord (T : Set (FreeMonoid X)) (FreeMonoid.ofList (computeNormalFormList T L)) ∧
      FreeAdjoinInv.mk (T : Set (FreeMonoid X)) (FreeMonoid.ofList (computeNormalFormList T L)) =
        FreeAdjoinInv.mk (T : Set (FreeMonoid X)) (FreeMonoid.ofList L) := by
  induction L using computeNormalFormList.induct T with
  | case1 L hnone =>
    rw [computeNormalFormList]; split
    · exact ⟨(reduceStepList_none_iff T L).mp hnone, rfl⟩
    · next L' hsome => rw [hnone] at hsome; cases hsome
  | case2 L L' hsome _ ih =>
    rw [computeNormalFormList]; split
    · next hnone => rw [hsome] at hnone; cases hnone
    · next L'' hsome' =>
      rw [hsome] at hsome'; injection hsome' with hL; subst hL
      exact ⟨ih.1, ih.2.trans (mk_ofList_eq_of_reduceStepList hsome).symm⟩

/-- Normal-form reduction on formal words in $\langle X \oplus T\rangle$ for a finite subset $T$
over an alphabet $X$ with decidable equality, iteratively cancelling adjacent pairs
$t \cdot \mathbf{i}(t)$ and $\mathbf{i}(t) \cdot t$ ($t \in T$). -/
noncomputable def computeNormalFormFinset {X : Type u} [DecidableEq X]
    (T : Finset (FreeMonoid X)) (u : FreeMonoid (X ⊕ (T : Set (FreeMonoid X)))) :
    FreeMonoid (X ⊕ (T : Set (FreeMonoid X))) :=
  FreeMonoid.ofList (computeNormalFormList T u.toList)

/-- `computeNormalFormFinset T u` is always in normal form relative to $T$. -/
theorem isNormalFormWord_computeNormalFormFinset {X : Type u} [DecidableEq X]
    (T : Finset (FreeMonoid X)) (u : FreeMonoid (X ⊕ (T : Set (FreeMonoid X)))) :
    IsNormalFormWord (T : Set (FreeMonoid X)) (computeNormalFormFinset T u) :=
  (computeNormalFormList_spec T u.toList).1

/-- `computeNormalFormFinset T u` represents the same element of $\langle X : \mathbf{i}(T)\rangle$
as $u$. -/
@[grind =] theorem mk_computeNormalFormFinset {X : Type u} [DecidableEq X]
    (T : Finset (FreeMonoid X)) (u : FreeMonoid (X ⊕ T)) :
    FreeAdjoinInv.mk (T : Set (FreeMonoid X)) (computeNormalFormFinset T u) =
      FreeAdjoinInv.mk (T : Set (FreeMonoid X)) u := by
  simpa only [computeNormalFormFinset, FreeMonoid.ofList_toList] using
    (computeNormalFormList_spec T u.toList).2

/-- When $T$ is finite and overlap-free over `[DecidableEq X]`, `computeNormalFormFinset T u`
coincides with the canonical normal form `normalFormWord hT (FreeAdjoinInv.mk T u)`. -/
theorem computeNormalFormFinset_eq_normalFormWord {X : Type u} [DecidableEq X]
    {T : Finset (FreeMonoid X)} (hT : IsOverlapFreeSet (T : Set (FreeMonoid X)))
    (u : FreeMonoid (X ⊕ (T : Set (FreeMonoid X)))) :
    computeNormalFormFinset T u =
      normalFormWord hT (FreeAdjoinInv.mk (T : Set (FreeMonoid X)) u) := by
  have h := (mk_eq_mk_iff_normalFormWord_eq hT).mp (mk_computeNormalFormFinset T u)
  rwa [normalFormWord_mk_of_isNormalFormWord hT (isNormalFormWord_computeNormalFormFinset T u)] at h

/-- Decidable equality on $\langle X : \mathbf{i}(T)\rangle$ when $T$ is a finite overlap-free
subset over an alphabet $X$ with decidable equality. -/
noncomputable def decidableEqFreeAdjoinInvOfOverlapFree {X : Type u} [DecidableEq X]
    {T : Finset (FreeMonoid X)} (hT : IsOverlapFreeSet (T : Set (FreeMonoid X))) :
    DecidableEq (FreeAdjoinInv X (T : Set (FreeMonoid X))) :=
  let _ : DecidableEq (FreeMonoid X) := decEqFreeMonoid'
  let _ : DecidableEq (FreeMonoid (X ⊕ (T : Set (FreeMonoid X)))) := decEqFreeMonoid'
  Function.Injective.decidableEq
    (f := (Quotient.lift (computeNormalFormFinset T) fun u₁ u₂ hu ↦ by
      have hu' : FreeAdjoinInv.mk (T : Set (FreeMonoid X)) u₁ =
          FreeAdjoinInv.mk (T : Set (FreeMonoid X)) u₂ := Quotient.sound hu
      rw [computeNormalFormFinset_eq_normalFormWord hT,
        computeNormalFormFinset_eq_normalFormWord hT, hu'] :
      FreeAdjoinInv X (T : Set (FreeMonoid X)) → FreeMonoid (X ⊕ (T : Set (FreeMonoid X)))))
    fun a b hab ↦ by
      induction a using Quotient.inductionOn with | h u =>
        induction b using Quotient.inductionOn with | h v =>
          change computeNormalFormFinset T u = computeNormalFormFinset T v at hab
          rw [computeNormalFormFinset_eq_normalFormWord hT,
            computeNormalFormFinset_eq_normalFormWord hT,
            ← mk_eq_mk_iff_normalFormWord_eq hT] at hab
          exact hab

private noncomputable def finiteAlphaListWith {X : Type u} (S : Finset (FreeMonoid X))
    (w : FreeMonoid X) : List (X ⊕ (S : Set (FreeMonoid X))) :=
  (w.toList.map Sum.inl) ++
    (S.attach.toList.flatMap fun s ↦ (s.1.toList.map Sum.inl) ++ [Sum.inr s])

private def wordsOfLength {α : Type*} (alpha : List α) : ℕ → List (List α)
  | 0 => [[]] | n + 1 => (wordsOfLength alpha n).flatMap fun l ↦ alpha.map (· :: l)

private lemma mem_wordsOfLength_iff {α : Type*} (alpha : List α) :
    ∀ (n : ℕ) (l : List α),
      l ∈ wordsOfLength alpha n ↔ l.length = n ∧ ∀ a ∈ l, a ∈ alpha
  | 0, l => by cases l <;> simp [wordsOfLength]
  | n + 1, l => by
    simp only [wordsOfLength, List.mem_flatMap, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨m, hm, a, ha, rfl⟩
      rcases (mem_wordsOfLength_iff alpha n m).mp hm with ⟨hlen, hmem⟩
      exact ⟨by simp [hlen], fun b hb ↦ (List.mem_cons.mp hb).elim (· ▸ ha) (hmem b)⟩
    · rintro ⟨hlen, hmem⟩; cases l with
      | nil => simp at hlen
      | cons a m =>
        exact ⟨m, (mem_wordsOfLength_iff alpha n m).mpr
          ⟨Nat.succ.inj hlen, fun b hb ↦ hmem b (List.mem_cons_of_mem a hb)⟩,
          a, hmem a (List.mem_cons_self ..), rfl⟩

private def retractWord {X : Type u} [DecidableEq X] (S : Finset (FreeMonoid X))
    (w : FreeMonoid X) :
    FreeMonoid (X ⊕ (S : Set (FreeMonoid X))) →* FreeMonoid (X ⊕ (S : Set (FreeMonoid X))) :=
  FreeMonoid.lift (Sum.elim
    (fun x ↦ if x ∈ w.toList ∨ ∃ s ∈ S, x ∈ s.toList then FreeMonoid.of (.inl x) else 1)
    (fun s ↦ FreeMonoid.of (.inr s)))

private lemma retractWord_mem_alpha {X : Type u} [DecidableEq X] (S : Finset (FreeMonoid X))
    (w : FreeMonoid X) (u : FreeMonoid (X ⊕ (S : Set (FreeMonoid X)))) :
    ∀ a ∈ (retractWord S w u).toList, a ∈ finiteAlphaListWith S w := by
  induction u using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul z u ih =>
    rw [map_mul, FreeMonoid.toList_mul]; intro a ha
    rcases List.mem_append.mp ha with ha1 | ha2
    · cases z with
      | inl x =>
        simp only [retractWord, FreeMonoid.lift_eval_of, Sum.elim_inl] at ha1
        split_ifs at ha1 with hallow
        · rw [FreeMonoid.toList_of, List.mem_singleton] at ha1; subst ha1
          rw [finiteAlphaListWith, List.mem_append, List.mem_map, List.mem_flatMap]
          rcases hallow with hxw | ⟨s, hsS, hxs⟩
          · exact Or.inl ⟨x, hxw, rfl⟩
          · exact Or.inr ⟨⟨s, hsS⟩, Finset.mem_toList.mpr (Finset.mem_attach S ⟨s, hsS⟩),
              List.mem_append_left _ (List.mem_map.mpr ⟨x, hxs, rfl⟩)⟩
        · simp at ha1
      | inr s =>
        simp only [retractWord, FreeMonoid.lift_eval_of, Sum.elim_inr, FreeMonoid.toList_of,
          List.mem_singleton] at ha1; subst ha1
        rw [finiteAlphaListWith, List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨s, Finset.mem_toList.mpr (Finset.mem_attach S s),
          List.mem_append_right _ (List.mem_cons_self ..)⟩
    · exact ih a ha2

private lemma retractWord_embedWord_of_subset {X : Type u} [DecidableEq X]
    (S : Finset (FreeMonoid X)) (w u : FreeMonoid X)
    (hu : ∀ x ∈ u.toList, x ∈ w.toList ∨ ∃ s ∈ S, x ∈ s.toList) :
    retractWord S w (embedWord X (S : Set (FreeMonoid X)) u) =
      embedWord X (S : Set (FreeMonoid X)) u := by
  induction u using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul x v ih =>
    rw [map_mul, map_mul, embedWord_of, ih (fun y hy ↦ hu y (by simp [hy])),
      retractWord, FreeMonoid.lift_eval_of, Sum.elim_inl,
      ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn (hu x (by simp))))]

private lemma mk_retractWord_eq_of_mk_eq {X : Type u} [DecidableEq X]
    (S : Finset (FreeMonoid X)) (w : FreeMonoid X)
    {u₁ u₂ : FreeMonoid (X ⊕ (S : Set (FreeMonoid X)))}
    (h : FreeAdjoinInv.mk (S : Set (FreeMonoid X)) u₁ =
      FreeAdjoinInv.mk (S : Set (FreeMonoid X)) u₂) :
    FreeAdjoinInv.mk (S : Set (FreeMonoid X)) (retractWord S w u₁) =
      FreeAdjoinInv.mk (S : Set (FreeMonoid X)) (retractWord S w u₂) := by
  let ψ : FreeAdjoinInv X (S : Set (FreeMonoid X)) →* FreeAdjoinInv X (S : Set (FreeMonoid X)) :=
    PresentedMonoid.lift
      (fun z ↦ FreeAdjoinInv.mk (S : Set (FreeMonoid X)) (retractWord S w (FreeMonoid.of z)))
      fun a b hab ↦ by
        rw [show FreeMonoid.lift (fun z ↦
              FreeAdjoinInv.mk (S : Set (FreeMonoid X)) (retractWord S w (FreeMonoid.of z))) =
            (FreeAdjoinInv.mk (S : Set (FreeMonoid X))).comp (retractWord S w) from
          FreeMonoid.hom_eq fun _ ↦ rfl, MonoidHom.comp_apply, MonoidHom.comp_apply]
        rcases freeAdjoinInvRel_iff.mp hab with ⟨s, ha | ha, rfl⟩ <;>
          rw [ha, map_mul, map_mul, map_one, map_one,
            retractWord_embedWord_of_subset S w s.1 (fun x hx ↦ Or.inr ⟨s.1, s.2, hx⟩)]
        · exact FreeAdjoinInv.of_mul_inv (S : Set (FreeMonoid X)) s
        · exact FreeAdjoinInv.inv_mul_of (S : Set (FreeMonoid X)) s
  have hψ : ∀ u, ψ (FreeAdjoinInv.mk (S : Set (FreeMonoid X)) u) =
      FreeAdjoinInv.mk (S : Set (FreeMonoid X)) (retractWord S w u) := fun u ↦
    DFunLike.congr_fun (FreeMonoid.hom_eq fun _ ↦ rfl :
      ψ.comp (FreeAdjoinInv.mk (S : Set (FreeMonoid X))) =
        (FreeAdjoinInv.mk (S : Set (FreeMonoid X))).comp (retractWord S w)) u
  rw [← hψ u₁, ← hψ u₂, h]

private noncomputable def findInvWordViaHom {X : Type u} [DecidableEq X]
    (S T : Finset (FreeMonoid X)) (hT : IsOverlapFreeSet (T : Set (FreeMonoid X)))
    (φ : FreeAdjoinInv X (S : Set (FreeMonoid X)) →* FreeAdjoinInv X (T : Set (FreeMonoid X)))
    (hφ_inj : Function.Injective φ)
    (w : FreeMonoid X) (hw : IsUnit (FreeAdjoinInv.of (S : Set (FreeMonoid X)) w)) :
    { u : FreeMonoid (X ⊕ (S : Set (FreeMonoid X))) //
      FreeAdjoinInv.of (S : Set (FreeMonoid X)) w *
        FreeAdjoinInv.mk (S : Set (FreeMonoid X)) u = 1 ∧
      FreeAdjoinInv.mk (S : Set (FreeMonoid X)) u *
        FreeAdjoinInv.of (S : Set (FreeMonoid X)) w = 1 } :=
  let _ : DecidableEq (FreeAdjoinInv X (T : Set (FreeMonoid X))) :=
    decidableEqFreeAdjoinInvOfOverlapFree hT
  have hex : ∃ n : ℕ, ∃ l ∈ wordsOfLength (finiteAlphaListWith S w) n,
      φ (FreeAdjoinInv.of (S : Set (FreeMonoid X)) w *
        FreeAdjoinInv.mk (S : Set (FreeMonoid X)) (FreeMonoid.ofList l)) = 1 ∧
      φ (FreeAdjoinInv.mk (S : Set (FreeMonoid X)) (FreeMonoid.ofList l) *
        FreeAdjoinInv.of (S : Set (FreeMonoid X)) w) = 1 := by
    rcases FreeAdjoinInv.mk_surjective (S : Set (FreeMonoid X)) ↑(hw.unit⁻¹) with ⟨u₀, hu₀⟩
    let u := retractWord S w u₀
    have hw_retr := retractWord_embedWord_of_subset S w w (fun _ hx ↦ Or.inl hx)
    have hside : ∀ x y, FreeAdjoinInv.mk (S : Set (FreeMonoid X)) (x * y) =
        FreeAdjoinInv.mk (S : Set (FreeMonoid X)) 1 →
        FreeAdjoinInv.mk (S : Set (FreeMonoid X)) (retractWord S w x * retractWord S w y) = 1 :=
      fun x y hxy ↦ by have h2 := mk_retractWord_eq_of_mk_eq S w hxy; rwa [map_mul, map_one] at h2
    refine ⟨u.toList.length, u.toList,
      (mem_wordsOfLength_iff (finiteAlphaListWith S w) u.toList.length u.toList).mpr
        ⟨rfl, retractWord_mem_alpha S w u₀⟩, ?_, ?_⟩
    · have h2 := hside (embedWord X (S : Set (FreeMonoid X)) w) u₀
        (by rw [map_mul, FreeAdjoinInv.mk_embedWord, hu₀, hw.mul_val_inv, map_one])
      rw [hw_retr, map_mul, FreeAdjoinInv.mk_embedWord] at h2
      rw [FreeMonoid.ofList_toList, h2, map_one]
    · have h2 := hside u₀ (embedWord X (S : Set (FreeMonoid X)) w)
        (by rw [map_mul, FreeAdjoinInv.mk_embedWord, hu₀, hw.val_inv_mul, map_one])
      rw [hw_retr, map_mul, FreeAdjoinInv.mk_embedWord] at h2
      rw [FreeMonoid.ofList_toList, h2, map_one]
  let n₀ := Nat.find hex
  let p := fun l : List (X ⊕ (S : Set (FreeMonoid X))) ↦
    decide (φ (FreeAdjoinInv.of (S : Set (FreeMonoid X)) w *
        FreeAdjoinInv.mk (S : Set (FreeMonoid X)) (FreeMonoid.ofList l)) = 1 ∧
      φ (FreeAdjoinInv.mk (S : Set (FreeMonoid X)) (FreeMonoid.ofList l) *
        FreeAdjoinInv.of (S : Set (FreeMonoid X)) w) = 1)
  have hl₀_some : ((wordsOfLength (finiteAlphaListWith S w) n₀).find? p).isSome := by
    rcases Nat.find_spec hex with ⟨l, hl_mem, hl_prop⟩
    exact List.find?_isSome.mpr ⟨l, hl_mem, decide_eq_true hl_prop⟩
  let l := ((wordsOfLength (finiteAlphaListWith S w) n₀).find? p).get hl₀_some
  have hl_spec : p l = true := List.find?_some (Option.some_get hl₀_some).symm
  ⟨FreeMonoid.ofList l, hφ_inj ((of_decide_eq_true hl_spec).1.trans (map_one φ).symm),
    hφ_inj ((of_decide_eq_true hl_spec).2.trans (map_one φ).symm)⟩

private def liftFreeAdjoinInvOfInv {X : Type u} (A B : Set (FreeMonoid X))
    (invMap : ∀ a : A, { u : FreeMonoid (X ⊕ B) //
      FreeAdjoinInv.of B a.1 * FreeAdjoinInv.mk B u = 1 ∧
      FreeAdjoinInv.mk B u * FreeAdjoinInv.of B a.1 = 1 }) :
    FreeAdjoinInv X A →* FreeAdjoinInv X B :=
  PresentedMonoid.lift
    (Sum.elim (fun x ↦ FreeAdjoinInv.of B (FreeMonoid.of x))
      fun a : A ↦ FreeAdjoinInv.mk B (invMap a).1)
    fun w₁ w₂ hab ↦ by
      have hemb : ∀ u : FreeMonoid X,
          FreeMonoid.lift (Sum.elim (fun x ↦ FreeMonoid.of x |> FreeAdjoinInv.of B)
            fun a : A ↦ FreeAdjoinInv.mk B (invMap a).1) (embedWord X A u) =
          FreeAdjoinInv.of B u := fun u ↦
        DFunLike.congr_fun (FreeMonoid.hom_eq fun _ ↦ rfl :
          (FreeMonoid.lift _).comp (embedWord X A) = FreeAdjoinInv.of B) u
      rcases freeAdjoinInvRel_iff.mp hab with ⟨a, ha | ha, rfl⟩ <;>
        rw [ha, map_mul, map_one, hemb, invGen_def, FreeMonoid.lift_eval_of, Sum.elim_inr]
      · exact (invMap a).2.1
      · exact (invMap a).2.2

/-- Monoid isomorphism $\langle X : \mathbf{i}(S)\rangle \simeq^*
\langle X : \mathbf{i}(\mathrm{reduceToOverlapFree}(S))\rangle$ constructed via bounded
inverse word search for any finite subset $S : \mathrm{Finset}\;(\mathrm{FreeMonoid}\;X)$ over an
alphabet $X$ with decidable equality. -/
noncomputable def freeAdjoinInvEquivReduceToOverlapFree {X : Type u} [DecidableEq X]
    (S : Finset (FreeMonoid X)) :
    FreeAdjoinInv X (S : Set (FreeMonoid X)) ≃*
      FreeAdjoinInv X (reduceToOverlapFree S : Set (FreeMonoid X)) :=
  let T := reduceToOverlapFree S
  have hT : IsOverlapFreeSet (T : Set (FreeMonoid X)) := isOverlapFreeSet_coe_reduceToOverlapFree S
  have hTS : IsInverseEquiv (T : Set (FreeMonoid X)) (S : Set (FreeMonoid X)) :=
    isInverseEquiv_coe_reduceToOverlapFree S
  let toFun := liftFreeAdjoinInvOfInv (S : Set (FreeMonoid X)) (T : Set (FreeMonoid X))
    fun s ↦ findInvWordViaHom T T hT (MonoidHom.id _) Function.injective_id s.1
      ((isInverseEquiv_freeMonoid_iff.mp hTS).1 s.1 s.2)
  have htoFun_eq : toFun = (hTS.symm.freeAdjoinInvMulEquiv :
      FreeAdjoinInv X (S : Set (FreeMonoid X)) →*
        FreeAdjoinInv X (T : Set (FreeMonoid X))) :=
    FreeAdjoinInv.hom_ext (FreeMonoid.hom_eq fun _ ↦ rfl)
  MonoidHom.toMulEquiv toFun
    (liftFreeAdjoinInvOfInv (T : Set (FreeMonoid X)) (S : Set (FreeMonoid X))
      fun t ↦ findInvWordViaHom S T hT toFun
        (htoFun_eq ▸ hTS.symm.freeAdjoinInvMulEquiv.injective) t.1
        ((isInverseEquiv_freeMonoid_iff.mp hTS).2 t.1 t.2))
    (FreeAdjoinInv.hom_ext <| FreeMonoid.hom_eq fun _ ↦ rfl)
    (FreeAdjoinInv.hom_ext <| FreeMonoid.hom_eq fun _ ↦ rfl)

/-- Decidable equality on $\langle X : \mathbf{i}(S)\rangle$ for any finite subset
$S : \mathrm{Finset}\;(\mathrm{FreeMonoid}\;X)$ over an alphabet $X$ with decidable equality. -/
noncomputable def instDecidableEqFreeAdjoinInvFinset {X : Type u} [DecidableEq X]
    (S : Finset (FreeMonoid X)) :
    DecidableEq (FreeAdjoinInv X (S : Set (FreeMonoid X))) :=
  let _ : DecidableEq (FreeAdjoinInv X (reduceToOverlapFree S : Set (FreeMonoid X))) :=
    decidableEqFreeAdjoinInvOfOverlapFree (isOverlapFreeSet_coe_reduceToOverlapFree S)
  (freeAdjoinInvEquivReduceToOverlapFree S).toEquiv.decidableEq

/-- For an overlap-free set $T \subseteq \langle X\rangle \setminus \{1\}$, every word of
$\langle X\rangle$ becomes invertible in $\langle X : \mathbf{i}(T)\rangle$ if and only if
every generator $x \in X$ belongs to $T$. -/
theorem forall_isUnit_freeAdjoinInv_of_iff_forall_mem_of_isOverlapFreeSet {X : Type u}
    {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T) :
    (∀ w : FreeMonoid X, IsUnit (FreeAdjoinInv.of T w)) ↔ ∀ x : X, FreeMonoid.of x ∈ T := by
  refine ⟨fun hall x ↦ ?_, fun hgen w ↦ ?_⟩
  · rcases existsUnique_freeMonoidT_of_isUnit hT (hall (FreeMonoid.of x)) with ⟨u, hu, _⟩
    cases hl : u.toList with
    | nil =>
      rw [show u = 1 from FreeMonoid.ext hl, map_one] at hu
      exact False.elim (FreeMonoid.of_ne_one x hu.symm)
    | cons t tl =>
      cases tl with
      | nil =>
        rw [show u = FreeMonoid.of t from FreeMonoid.ext hl, freeMonoidLiftVal_of] at hu
        exact hu ▸ t.2
      | cons t₂ rest =>
        exfalso
        have hu_split : u = FreeMonoid.of t * (FreeMonoid.of t₂ * FreeMonoid.ofList rest) :=
          FreeMonoid.ext (by simp [hl])
        rw [hu_split, map_mul, map_mul, freeMonoidLiftVal_of, freeMonoidLiftVal_of] at hu
        have hlen := congrArg (fun w : FreeMonoid X ↦ w.toList.length) hu
        have := len_pos_of_ne_one' (hT.ne_one t.2); have := len_pos_of_ne_one' (hT.ne_one t₂.2)
        simp only [FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_of,
          List.length_singleton] at hlen; omega
  · induction w using FreeMonoid.inductionOn' with
    | one => rw [map_one]; exact isUnit_one
    | of_mul x v ih => rw [map_mul]; exact (FreeAdjoinInv.isUnit_of_mem T (hgen x)).mul ih

/-- For any finite subset $S : \mathrm{Finset}\;(\mathrm{FreeMonoid}\;X)$ over an alphabet $X$
with decidable equality, every word of $\langle X\rangle$ becomes invertible in
$\langle X : \mathbf{i}(S)\rangle$ (making $\langle X : \mathbf{i}(S)\rangle$ a group) if and
only if $\mathrm{FreeMonoid.of}\;x \in \mathrm{reduceToOverlapFree}\;S$ for all $x \in X$. -/
theorem forall_isUnit_freeAdjoinInv_of_iff_forall_mem_reduceToOverlapFree {X : Type u}
    [DecidableEq X] (S : Finset (FreeMonoid X)) :
    (∀ w : FreeMonoid X, IsUnit (FreeAdjoinInv.of (S : Set (FreeMonoid X)) w)) ↔
      ∀ x : X, FreeMonoid.of x ∈ reduceToOverlapFree S :=
  (forall_congr' fun w ↦
    (isInverseEquiv_coe_reduceToOverlapFree S).symm.isUnit_freeAdjoinInv_of_iff w).trans
    (forall_isUnit_freeAdjoinInv_of_iff_forall_mem_of_isOverlapFreeSet
      (isOverlapFreeSet_coe_reduceToOverlapFree S))

/-- Decidability of whether $\langle X : \mathbf{i}(S)\rangle$ is a group for a finite generating
set $X$ (`[Fintype X]`, `[DecidableEq X]`) and finite $S$. -/
noncomputable def instDecidableForallIsUnitFreeAdjoinInvOf {X : Type u} [DecidableEq X] [Fintype X]
    (S : Finset (FreeMonoid X)) :
    Decidable (∀ w : FreeMonoid X, IsUnit (FreeAdjoinInv.of (S : Set (FreeMonoid X)) w)) :=
  let _ : DecidableEq (FreeMonoid X) := decEqFreeMonoid'
  decidable_of_iff (∀ x : X, FreeMonoid.of x ∈ reduceToOverlapFree S)
    (forall_isUnit_freeAdjoinInv_of_iff_forall_mem_reduceToOverlapFree S).symm

section ComputablePredicate

/-- Scoped `Primcodable` instance on `FreeMonoid α` transported from `List α`. -/
scoped instance instPrimcodableFreeMonoid (α : Type*) [Primcodable α] :
    Primcodable (FreeMonoid α) :=
  Primcodable.ofEquiv (List α)
    ⟨FreeMonoid.toList, FreeMonoid.ofList, FreeMonoid.ofList_toList, FreeMonoid.toList_ofList⟩

private def sortedCheckStep {α : Type*} [Primcodable α] (st : ℕ) (a : α) : ℕ :=
  if st = 0 then 0 else if st = 1 then Encodable.encode a + 2
  else if st - 2 < Encodable.encode a then Encodable.encode a + 2 else 0

private lemma foldl_sortedCheckStep_ge_two {α : Type*} [Primcodable α] (L : List α) (m : ℕ) :
    L.foldl sortedCheckStep (m + 2) ≠ 0 ↔
      (∀ b ∈ L, m < Encodable.encode b) ∧
        L.Pairwise (fun a b ↦ Encodable.encode a < Encodable.encode b) := by
  induction L generalizing m with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, sortedCheckStep, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
      and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [ite_eq_right_iff.mpr (by omega)]
    split_ifs with hlt
    · rw [ih]; refine ⟨fun ⟨hall, hpw⟩ ↦ ⟨fun b hb ↦ (List.mem_cons.mp hb).elim (· ▸ hlt)
        (fun hb' ↦ lt_trans hlt (hall b hb')), List.pairwise_cons.mpr ⟨hall, hpw⟩⟩,
        fun ⟨_, hpw⟩ ↦ List.pairwise_cons.mp hpw⟩
    · have h0 : ∀ l : List α, l.foldl sortedCheckStep 0 = 0 := fun l ↦ by
        induction l with | nil => rfl | cons _ _ ih0 => exact ih0
      rw [h0]; simp only [ne_eq, not_true_eq_false, false_iff, not_and]
      exact fun hall ↦ False.elim (hlt (hall a (List.mem_cons_self ..)))

theorem primrecPred_pairwise_encode_lt (α : Type*) [Primcodable α] :
    PrimrecPred
      (fun L : List α ↦ L.Pairwise (fun a b ↦ Encodable.encode a < Encodable.encode b)) := by
  have hst : Primrec (fun q : List α × (ℕ × α) ↦ q.2.1) := Primrec.fst.comp Primrec.snd
  have henc : Primrec (fun q : List α × (ℕ × α) ↦ Encodable.encode q.2.2) :=
    Primrec.encode.comp (Primrec.snd.comp Primrec.snd)
  have henc2 : Primrec (fun q : List α × (ℕ × α) ↦ Encodable.encode q.2.2 + 2) :=
    Primrec.nat_add.comp henc (Primrec.const 2)
  exact (PrimrecPred.not (Primrec.eq.comp
    (Primrec.list_foldl Primrec.id (Primrec.const 1)
      (Primrec.to₂ (Primrec.ite (Primrec.eq.comp hst (Primrec.const 0)) (Primrec.const 0)
        (Primrec.ite (Primrec.eq.comp hst (Primrec.const 1)) henc2
          (Primrec.ite (Primrec.nat_lt.comp (Primrec.nat_sub.comp hst (Primrec.const 2)) henc)
            henc2 (Primrec.const 0))))))
    (Primrec.const 0))).of_eq fun L ↦ by
      cases L with
      | nil => simp
      | cons a as =>
        simp only [List.foldl_cons, Nat.one_ne_zero, ↓reduceIte, id_eq, List.pairwise_cons]
        exact foldl_sortedCheckStep_ge_two as (Encodable.encode a)

theorem primrecPred_validSortedNatList (α : Type*) [Primcodable α] :
    PrimrecPred (fun L : List ℕ ↦
      L.Pairwise (· < ·) ∧ ∀ n ∈ L, (Encodable.decode₂ α n).isSome = true) := by
  have hall : PrimrecPred (fun L : List ℕ ↦
      L.foldr (fun n acc ↦ (Encodable.decode₂ α n).isSome && acc) true = true) := by
    simpa [PrimrecPred] using
      Primrec.list_foldr Primrec.id (Primrec.const true) (Primrec.to₂ (Primrec.and.comp
        (Primrec.option_isSome.comp (Primrec.decode₂.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp Primrec.snd)))
  refine ((primrecPred_pairwise_encode_lt ℕ).of_eq fun _ ↦ Iff.rfl).and (hall.of_eq fun L ↦ ?_)
  induction L with | nil => simp | cons _ _ ih => simp [ih.symm]

/-- Equivalence between `Finset α` and strictly increasing lists of valid `Encodable.encode`
codes. -/
@[expose] def finsetEquivSortedNatList (α : Type*) [Primcodable α] :
    Finset α ≃ {L : List ℕ //
      L.Pairwise (· < ·) ∧ ∀ n ∈ L, (Encodable.decode₂ α n).isSome = true} :=
  let _ : DecidableEq α := Encodable.decidableEqOfEncodable α
  { toFun := fun S ↦ ⟨(S.image Encodable.encode).sort (· ≤ ·), by
      refine ⟨(((S.image Encodable.encode).pairwise_sort (· ≤ ·)).and
          ((S.image Encodable.encode).sort_nodup (· ≤ ·))).imp fun h ↦
          lt_of_le_of_ne h.1 h.2, fun n hn ↦ ?_⟩
      rcases Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp hn) with ⟨a, _, rfl⟩
      simp [Encodable.decode₂_encode]⟩
    invFun := fun L ↦ (L.1.filterMap (Encodable.decode₂ α)).toFinset
    left_inv := fun S ↦ Finset.ext fun a ↦ by
      simp [Finset.mem_sort, List.mem_filterMap, Encodable.decode₂_eq_some]
    right_inv := fun L ↦ by
      apply Subtype.ext; dsimp only
      have himg : (L.1.filterMap (Encodable.decode₂ α)).toFinset.image Encodable.encode =
          L.1.toFinset := by
        ext n; simp only [Finset.mem_image, List.mem_toFinset, List.mem_filterMap]
        refine ⟨?_, fun hn ↦ ?_⟩
        · rintro ⟨a, ⟨m, hm, hdec⟩, rfl⟩; exact Encodable.decode₂_eq_some.mp hdec ▸ hm
        · rcases Option.isSome_iff_exists.mp (L.2.2 n hn) with ⟨a, ha⟩
          exact ⟨a, ⟨n, hn, ha⟩, Encodable.decode₂_eq_some.mp ha⟩
      rw [himg]
      exact ((Finset.sort_perm_toList _ (· ≤ ·)).trans
        (List.toFinset_toList (L.2.1.imp fun hlt heq ↦ Nat.ne_of_lt hlt heq))).eq_of_pairwise'
        (Finset.pairwise_sort _ (· ≤ ·)) (L.2.1.imp fun hlt ↦ le_of_lt hlt) }

/-- Scoped `Primcodable` instance on `Finset α` via strictly sorted `ℕ` code lists. -/
scoped instance instPrimcodableFinset (α : Type*) [Primcodable α] : Primcodable (Finset α) :=
  let _ : Primcodable {L : List ℕ //
      L.Pairwise (· < ·) ∧ ∀ n ∈ L, (Encodable.decode₂ α n).isSome = true} :=
    Primcodable.subtype (primrecPred_validSortedNatList α)
  Primcodable.ofEquiv _ (finsetEquivSortedNatList α)

open scoped Papers.arxiv_2510_07617

private def findSomeFold {α β : Type*} (f : α → Option β) (L : List α) : Option β :=
  L.foldr (fun x acc ↦ Option.casesOn (f x) acc some) none

private lemma findSomeFold_eq_some {α β : Type*} {f : α → Option β} {L : List α} {y : β}
    (h : findSomeFold f L = some y) : ∃ x ∈ L, f x = some y := by
  induction L with
  | nil => simp [findSomeFold] at h
  | cons a as ih =>
    simp only [findSomeFold, List.foldr_cons] at h
    cases hfa : f a with
    | some z =>
      rw [hfa] at h; injection h with hzy; subst hzy; exact ⟨a, List.mem_cons_self .., hfa⟩
    | none =>
      rw [hfa] at h; rcases ih h with ⟨x, hx, hfx⟩; exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

private lemma findSomeFold_eq_none {α β : Type*} {f : α → Option β} {L : List α}
    (h : findSomeFold f L = none) : ∀ x ∈ L, f x = none := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [findSomeFold, List.foldr_cons] at h
    cases hfa : f a with
    | some z => rw [hfa] at h; cases h
    | none => rw [hfa] at h; intro x hx; exact (List.mem_cons.mp hx).elim (· ▸ hfa) (ih h x)

private def tryReducePairFin (k : ℕ) (M : List (FreeMonoid (Fin k)))
    (u v : FreeMonoid (Fin k)) : Option (List (FreeMonoid (Fin k))) :=
  let _ : DecidableEq (FreeMonoid (Fin k)) := decEqFreeMonoid'
  findSomeFold (fun i ↦ findSomeFold (fun j ↦
      let a := FreeMonoid.ofList (u.toList.take i)
      let b := FreeMonoid.ofList (u.toList.drop i)
      let c := FreeMonoid.ofList (v.toList.drop j)
      if u.toList.drop i = v.toList.take j ∧ b ≠ 1 ∧ (a ≠ 1 ∨ c ≠ 1) then
        some (if a = 1 then c :: M.filter (fun z ↦ decide (z ≠ v))
              else if c = 1 then a :: M.filter (fun z ↦ decide (z ≠ u))
              else a :: b :: M.filter (fun z ↦ decide (z ≠ u)))
      else none) (List.range (v.toList.length + 1))) (List.range (u.toList.length + 1))

private def overlapStepFin (k : ℕ) (M : List (FreeMonoid (Fin k))) :
    List (FreeMonoid (Fin k)) :=
  (findSomeFold (fun u ↦ findSomeFold (fun v ↦ tryReducePairFin k M u v) M) M).getD M

private lemma primrec_findSomeFold {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {g : α → β → Option σ} {l : α → List β} (hl : Primrec l) (hg : Primrec₂ g) :
    Primrec fun a ↦ findSomeFold (g a) (l a) := by
  unfold findSomeFold
  exact Primrec.list_foldr hl (Primrec.const none) (Primrec.to₂
    (Primrec.option_casesOn (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd) (Primrec.option_some.comp₂ Primrec₂.right)))

private lemma primrec_overlapStepFin (k : ℕ) : Primrec (overlapStepFin k) := by
  let _ : DecidableEq (FreeMonoid (Fin k)) := decEqFreeMonoid'
  have htoList : Primrec (FreeMonoid.toList : FreeMonoid (Fin k) → List (Fin k)) := Primrec.of_equiv
  have hofList : Primrec (FreeMonoid.ofList : List (Fin k) → FreeMonoid (Fin k)) :=
    Primrec.of_equiv_symm
  have htry : Primrec₂ fun (p : List (FreeMonoid (Fin k)) × FreeMonoid (Fin k))
      (v : FreeMonoid (Fin k)) ↦ tryReducePairFin k p.1 p.2 v := by
    unfold tryReducePairFin
    refine primrec_findSomeFold (Primrec.list_range.comp (Primrec.succ.comp
      (Primrec.list_length.comp (htoList.comp (Primrec.snd.comp Primrec.fst))))) ?_
    refine primrec_findSomeFold (Primrec.list_range.comp (Primrec.succ.comp
      (Primrec.list_length.comp (htoList.comp (Primrec.snd.comp Primrec.fst))))) ?_
    let S := (((List (FreeMonoid (Fin k)) × FreeMonoid (Fin k)) × FreeMonoid (Fin k)) × ℕ) × ℕ
    have hM : Primrec (fun x : S ↦ x.1.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hu : Primrec (fun x : S ↦ x.1.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hv : Primrec (fun x : S ↦ x.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hi : Primrec (fun x : S ↦ x.1.2) := Primrec.snd.comp Primrec.fst
    have ha := hofList.comp (Primrec.list_take.comp hi (htoList.comp hu))
    have hb := hofList.comp (Primrec.list_drop.comp hi (htoList.comp hu))
    have hc := hofList.comp (Primrec.list_drop.comp Primrec.snd (htoList.comp hv))
    have hrel : PrimrecRel fun (z w : FreeMonoid (Fin k)) ↦ z ≠ w := PrimrecRel.not Primrec.eq
    have hfilt_v : Primrec fun x : S ↦ x.1.1.1.1.filter (fun z ↦ decide (z ≠ x.1.1.2)) := by
      simpa using hrel.listFilter.comp hM hv
    have hfilt_u : Primrec fun x : S ↦ x.1.1.1.1.filter (fun z ↦ decide (z ≠ x.1.1.1.2)) := by
      simpa using hrel.listFilter.comp hM hu
    exact Primrec.ite
      (PrimrecPred.and (Primrec.eq.comp (Primrec.list_drop.comp hi (htoList.comp hu))
          (Primrec.list_take.comp Primrec.snd (htoList.comp hv)))
        (PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp hb (Primrec.const 1)))
          (PrimrecPred.or (PrimrecPred.not (Primrec.eq.comp ha (Primrec.const 1)))
            (PrimrecPred.not (Primrec.eq.comp hc (Primrec.const 1))))))
      (Primrec.option_some.comp
        (Primrec.ite (Primrec.eq.comp ha (Primrec.const 1)) (Primrec.list_cons.comp hc hfilt_v)
          (Primrec.ite (Primrec.eq.comp hc (Primrec.const 1)) (Primrec.list_cons.comp ha hfilt_u)
            (Primrec.list_cons.comp ha (Primrec.list_cons.comp hb hfilt_u)))))
      (Primrec.const none)
  unfold overlapStepFin
  exact Primrec.option_getD.comp
    (primrec_findSomeFold Primrec.id (primrec_findSomeFold Primrec.fst htry)) Primrec.id

private lemma findOverlapStep_eq_some {k : ℕ} {M M' : List (FreeMonoid (Fin k))}
    (hfind : findSomeFold (fun u ↦ findSomeFold (fun v ↦ tryReducePairFin k M u v) M) M =
      some M') :
    let _ : DecidableEq (FreeMonoid (Fin k)) := decEqFreeMonoid'
    ∃ u ∈ M, ∃ v ∈ M, ∃ i j : ℕ,
      let a := FreeMonoid.ofList (u.toList.take i); let b := FreeMonoid.ofList (u.toList.drop i)
      let c := FreeMonoid.ofList (v.toList.drop j)
      u = a * b ∧ v = b * c ∧ b ≠ 1 ∧ (a ≠ 1 ∨ c ≠ 1) ∧
        M' = (if a = 1 then c :: M.filter (fun z ↦ decide (z ≠ v))
              else if c = 1 then a :: M.filter (fun z ↦ decide (z ≠ u))
              else a :: b :: M.filter (fun z ↦ decide (z ≠ u))) := by
  let _ : DecidableEq (FreeMonoid (Fin k)) := decEqFreeMonoid'
  rcases findSomeFold_eq_some hfind with ⟨u, huM, hfv⟩
  rcases findSomeFold_eq_some hfv with ⟨v, hvM, htry⟩; unfold tryReducePairFin at htry
  rcases findSomeFold_eq_some htry with ⟨i, _, htj⟩
  rcases findSomeFold_eq_some htj with ⟨j, _, hcond⟩
  dsimp only at hcond
  by_cases hok : u.toList.drop i = v.toList.take j ∧
      (FreeMonoid.ofList (u.toList.drop i) : FreeMonoid (Fin k)) ≠ 1 ∧
      ((FreeMonoid.ofList (u.toList.take i) : FreeMonoid (Fin k)) ≠ 1 ∨
       (FreeMonoid.ofList (v.toList.drop j) : FreeMonoid (Fin k)) ≠ 1)
  · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hok))] at hcond
    injection hcond with hM'
    exact ⟨u, huM, v, hvM, i, j, FreeMonoid.ext (by simp [List.take_append_drop]),
      FreeMonoid.ext (by simp [FreeMonoid.toList_mul, hok.1, List.take_append_drop]),
      hok.2.1, hok.2.2, hM'.symm⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hok h))] at hcond; cases hcond

private lemma isInverseEquiv_union_singleton_of_mul_left {α : Type*}
    {S : Set (FreeMonoid α)} {a b : FreeMonoid α} (hb : b ∈ S) (hab : a * b ∈ S) :
    IsInverseEquiv (S ∪ {a}) S :=
  ⟨fun _ hw ↦ AdjoinInv.isUnit_of_mem _ (Or.inl hw), fun _ hz ↦ hz.elim (AdjoinInv.isUnit_of_mem _)
    fun hza ↦ by
      have hub := AdjoinInv.isUnit_of_mem S hb
      have hfac : AdjoinInv.of S a = AdjoinInv.of S (a * b) * ↑(hub.unit⁻¹) := by
        rw [map_mul, mul_assoc, hub.mul_val_inv, mul_one]
      exact hza ▸ hfac ▸ (AdjoinInv.isUnit_of_mem S hab).mul (Units.isUnit _)⟩

private lemma isInverseEquiv_union_singleton_of_mul_right {α : Type*}
    {S : Set (FreeMonoid α)} {b c : FreeMonoid α} (hb : b ∈ S) (hbc : b * c ∈ S) :
    IsInverseEquiv (S ∪ {c}) S :=
  ⟨fun _ hw ↦ AdjoinInv.isUnit_of_mem _ (Or.inl hw), fun _ hz ↦ hz.elim (AdjoinInv.isUnit_of_mem _)
    fun hzc ↦ by
      have hub := AdjoinInv.isUnit_of_mem S hb
      have hfac : AdjoinInv.of S c = ↑(hub.unit⁻¹) * AdjoinInv.of S (b * c) := by
        rw [map_mul, ← mul_assoc, hub.val_inv_mul, one_mul]
      exact hzc ▸ hfac ▸ (Units.isUnit _).mul (AdjoinInv.isUnit_of_mem S hbc)⟩

private lemma coe_insert_erase_eq_union_sdiff {α : Type*} [DecidableEq α]
    (U : Finset α) (w v : α) (hne : w ≠ v) :
    (↑(insert w (U.erase v)) : Set α) = ((U : Set α) ∪ {w}) \ {v} := by
  ext x; simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
    Finset.mem_coe, Set.mem_union, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨Or.inr hx, hx ▸ hne⟩) (fun hx ↦ ⟨Or.inl hx.1, hx.2⟩),
    fun ⟨h1, h2⟩ ↦ h1.elim (fun hx ↦ Or.inr ⟨hx, h2⟩) Or.inl⟩

private lemma mul_ne_of_ne_one {α : Type*} {x y : FreeMonoid α} (hx : x ≠ 1) (hy : y ≠ 1) :
    x * y ≠ x ∧ x * y ≠ y := by
  have hx' := len_pos_of_ne_one' hx; have hy' := len_pos_of_ne_one' hy
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    (have := congrArg (fun z : FreeMonoid α ↦ z.toList.length) h
     rw [FreeMonoid.toList_mul, List.length_append] at this; omega)

private lemma overlapStepFin_spec (k : ℕ) (M : List (FreeMonoid (Fin k)))
    (hM1 : ∀ w ∈ M, w ≠ 1) :
    let _ : DecidableEq (FreeMonoid (Fin k)) := decEqFreeMonoid'
    (overlapStepFin k M = M ∧ IsOverlapFreeSet (M.toFinset : Set (FreeMonoid (Fin k)))) ∨
    ((∀ w ∈ overlapStepFin k M, w ≠ 1) ∧
      wordSetWeight (overlapStepFin k M).toFinset < wordSetWeight M.toFinset ∧
      IsInverseEquiv ((overlapStepFin k M).toFinset : Set (FreeMonoid (Fin k)))
        (M.toFinset : Set (FreeMonoid (Fin k)))) := by
  let _ : DecidableEq (FreeMonoid (Fin k)) := decEqFreeMonoid'
  unfold overlapStepFin
  cases hfind : findSomeFold (fun u ↦ findSomeFold (fun v ↦ tryReducePairFin k M u v) M) M with
  | none =>
    left; refine ⟨rfl, isOverlapFreeSet_iff.mpr ⟨fun w hw ↦ hM1 w (List.mem_toFinset.mp hw), ?_⟩⟩
    have not_ovR : ∀ u ∈ M.toFinset, ∀ v ∈ M.toFinset, ¬ OverlapsRight u v := by
      intro u hu v hv hov
      rcases overlapsRight_iff.mp hov with ⟨a, b, c, hb, hac, hu_eq, hv_eq⟩
      have hi_lt : a.toList.length < u.toList.length + 1 := by
        rw [hu_eq, FreeMonoid.toList_mul, List.length_append]; omega
      have hj_lt : b.toList.length < v.toList.length + 1 := by
        rw [hv_eq, FreeMonoid.toList_mul, List.length_append]; omega
      have h4 := findSomeFold_eq_none (findSomeFold_eq_none
        (findSomeFold_eq_none (findSomeFold_eq_none hfind u (List.mem_toFinset.mp hu))
          v (List.mem_toFinset.mp hv)) a.toList.length (List.mem_range.mpr hi_lt))
        b.toList.length (List.mem_range.mpr hj_lt)
      dsimp only at h4
      have hdt : u.toList.drop a.toList.length = v.toList.take b.toList.length := by
        simp [hu_eq, hv_eq, FreeMonoid.toList_mul]
      rw [show FreeMonoid.ofList (u.toList.take a.toList.length) = a from
          FreeMonoid.ext (by simp [hu_eq, FreeMonoid.toList_mul]),
        show FreeMonoid.ofList (u.toList.drop a.toList.length) = b from
          FreeMonoid.ext (by simp [hu_eq, FreeMonoid.toList_mul]),
        show FreeMonoid.ofList (v.toList.drop b.toList.length) = c from
          FreeMonoid.ext (by simp [hv_eq, FreeMonoid.toList_mul]),
        ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ⟨hdt, hb, hac⟩))] at h4
      cases h4
    exact fun u hu v hv hov ↦ (wordsOverlap_iff.mp hov).elim (not_ovR u hu v hv) (not_ovR v hv u hu)
  | some M' =>
    right; simp only [Option.getD_some]
    rcases findOverlapStep_eq_some hfind with ⟨u, huM, v, hvM, i, j, hu_eq, hv_eq, hb_ne, hac, rfl⟩
    let a := FreeMonoid.ofList (u.toList.take i); let b := FreeMonoid.ofList (u.toList.drop i)
    let c := FreeMonoid.ofList (v.toList.drop j)
    have huU : u ∈ M.toFinset := List.mem_toFinset.mpr huM
    have hvU : v ∈ M.toFinset := List.mem_toFinset.mpr hvM
    have hlen_b : 0 < b.toList.length := len_pos_of_ne_one' hb_ne
    have hwt_ins : ∀ (S : Finset (FreeMonoid (Fin k))) (w : FreeMonoid (Fin k)),
        wordSetWeight (insert w S) ≤ wordSetWeight S + (w.toList.length - 1) := fun S w ↦ by
      by_cases hw : w ∈ S
      · rw [Finset.insert_eq_of_mem hw]; omega
      · rw [wordSetWeight_def, wordSetWeight_def, Finset.sum_insert hw]; omega
    have hwt_er : ∀ {S : Finset (FreeMonoid (Fin k))} {w : FreeMonoid (Fin k)},
        w ∈ S → wordSetWeight (S.erase w) + (w.toList.length - 1) = wordSetWeight S := fun hw ↦ by
      rw [wordSetWeight_def, wordSetWeight_def, Finset.sum_erase_add _ _ hw]
    have hwt_dec : ∀ {U : Finset (FreeMonoid (Fin k))} (w y : FreeMonoid (Fin k)),
        y ∈ U → 2 ≤ y.toList.length → w.toList.length < y.toList.length →
          wordSetWeight (insert w (U.erase y)) < wordSetWeight U := fun {U} w y hy hy2 hlt ↦ by
      have h1 := hwt_ins (U.erase y) w; have h2 := hwt_er hy; omega
    have htf_cons : ∀ (w y : FreeMonoid (Fin k)),
        (w :: M.filter (fun z ↦ decide (z ≠ y))).toFinset = insert w (M.toFinset.erase y) :=
      fun w y ↦ by ext x; simp [and_comm]
    by_cases ha1 : a = 1
    · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ha1))]
      have hc : c ≠ 1 := hac.resolve_left (not_not.mpr ha1)
      have hlen_c := len_pos_of_ne_one' hc
      have hlen_v : v.toList.length = b.toList.length + c.toList.length := by
        rw [hv_eq, FreeMonoid.toList_mul, List.length_append]
      rcases mul_ne_of_ne_one hb_ne hc with ⟨hne_b, hne_c⟩
      have hbU : b ∈ (M.toFinset : Set (FreeMonoid (Fin k))) := by
        have hab : u = a * b := hu_eq
        rw [Finset.mem_coe, List.mem_toFinset]; rw [hab, ha1, one_mul] at huM; exact huM
      refine ⟨fun w hw ↦ (List.mem_cons.mp hw).elim (· ▸ hc)
          (fun hw' ↦ hM1 w (List.mem_filter.mp hw').1),
        by rw [htf_cons]; exact hwt_dec c v hvU (by omega) (by omega), ?_⟩
      rw [htf_cons, coe_insert_erase_eq_union_sdiff _ c v (hv_eq ▸ hne_c.symm), hv_eq]
      exact (isInverseEquiv_diff_mul (Or.inl hbU) (Or.inr rfl) hne_b hne_c).symm.trans
        (isInverseEquiv_union_singleton_of_mul_right hbU (hv_eq ▸ hvU))
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ha1 h))]
      have ha : a ≠ 1 := ha1; have hlen_a := len_pos_of_ne_one' ha
      have hlen_u : u.toList.length = a.toList.length + b.toList.length := by
        rw [hu_eq, FreeMonoid.toList_mul, List.length_append]
      rcases mul_ne_of_ne_one ha hb_ne with ⟨hne_a, hne_b⟩
      by_cases hc1 : c = 1
      · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hc1))]
        have hbU : b ∈ (M.toFinset : Set (FreeMonoid (Fin k))) := by
          have hbc : v = b * c := hv_eq
          rw [Finset.mem_coe, List.mem_toFinset]; rw [hbc, hc1, mul_one] at hvM; exact hvM
        refine ⟨fun w hw ↦ (List.mem_cons.mp hw).elim (· ▸ ha)
            (fun hw' ↦ hM1 w (List.mem_filter.mp hw').1),
          by rw [htf_cons]; exact hwt_dec a u huU (by omega) (by omega), ?_⟩
        rw [htf_cons, coe_insert_erase_eq_union_sdiff _ a u (hu_eq ▸ hne_a.symm), hu_eq]
        exact (isInverseEquiv_diff_mul (Or.inr rfl) (Or.inl hbU) hne_a hne_b).symm.trans
          (isInverseEquiv_union_singleton_of_mul_left hbU (hu_eq ▸ huU))
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hc1 h))]
        have htf2 : (a :: b :: M.filter (fun z ↦ decide (z ≠ u))).toFinset =
            insert a (insert b (M.toFinset.erase u)) := by rw [List.toFinset_cons, htf_cons]
        have hset : (↑(insert a (insert b (M.toFinset.erase u))) : Set (FreeMonoid (Fin k))) =
            ((((M.toFinset : Set (FreeMonoid (Fin k))) ∪ {b}) ∪ {a}) \ {a * b}) := by
          rw [Finset.coe_insert, coe_insert_erase_eq_union_sdiff _ b u (hu_eq ▸ hne_b.symm), hu_eq]
          ext x; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
          exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨Or.inr hx, hx ▸ hne_a.symm⟩)
              (fun hx ↦ ⟨Or.inl hx.1, hx.2⟩),
            fun ⟨h1, h2⟩ ↦ h1.elim (fun hx ↦ Or.inr ⟨hx, h2⟩) Or.inl⟩
        refine ⟨fun w hw ↦ (List.mem_cons.mp hw).elim (· ▸ ha) fun hw' ↦
            (List.mem_cons.mp hw').elim (· ▸ hb_ne)
              (fun hw'' ↦ hM1 w (List.mem_filter.mp hw'').1), ?_, ?_⟩
        · rw [htf2]; have h1 := hwt_ins (insert b (M.toFinset.erase u)) a
          have h2 := hwt_ins (M.toFinset.erase u) b; have h3 := hwt_er huU
          dsimp only [a, b, c] at *; omega
        · rw [htf2, hset]
          exact ((isInverseEquiv_diff_mul (Or.inr rfl) (Or.inl (Or.inr rfl))
            hne_a hne_b).symm.trans
            (isInverseEquiv_union_singleton_of_mul_left (Or.inr rfl) (Or.inl (hu_eq ▸ huU)))).trans
            (isInverseEquiv_union_singleton_of_divisors (hv_eq ▸ hvU) (hu_eq ▸ huU)
              ⟨c, rfl⟩ ⟨a, rfl⟩)

private def iterOverlapFin (k : ℕ) (L : List (FreeMonoid (Fin k))) :
    List (FreeMonoid (Fin k)) :=
  Nat.iterate (overlapStepFin k) (L.map (fun w ↦ w.toList.length)).sum
    (L.filter (fun w ↦ w.toList ≠ []))

private lemma wordSetWeight_le_sum_length (k : ℕ) (L : List (FreeMonoid (Fin k))) :
    let _ : DecidableEq (FreeMonoid (Fin k)) := decEqFreeMonoid'
    wordSetWeight L.toFinset ≤ (L.map (fun w ↦ w.toList.length)).sum := by
  let _ : DecidableEq (FreeMonoid (Fin k)) := decEqFreeMonoid'
  induction L with
  | nil => simp
  | cons w ws ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases hw : w ∈ ws.toFinset
    · rw [Finset.insert_eq_of_mem hw]; omega
    · rw [wordSetWeight_def, Finset.sum_insert hw, ← wordSetWeight_def]; omega

private lemma iterOverlapFin_spec (k : ℕ) (L : List (FreeMonoid (Fin k))) :
    let _ : DecidableEq (FreeMonoid (Fin k)) := decEqFreeMonoid'
    (iterOverlapFin k L).toFinset = reduceListOverlapFree L := by
  let _ : DecidableEq (FreeMonoid (Fin k)) := decEqFreeMonoid'
  let L₀ := L.filter (fun w ↦ w.toList ≠ [])
  let bound := (L.map (fun w ↦ w.toList.length)).sum
  have hL₀_1 : ∀ w ∈ L₀, w ≠ 1 := fun w hw h0 ↦
    of_decide_eq_true (List.mem_filter.mp hw).2 (congrArg FreeMonoid.toList h0)
  have hset₀ : (L₀.toFinset : Set (FreeMonoid (Fin k))) = {w | w ∈ L} \ {1} := by
    ext x; simp [L₀, FreeMonoid.ext_iff]
  have hstep_inv : ∀ n : ℕ,
      (∀ w ∈ Nat.iterate (overlapStepFin k) n L₀, w ≠ 1) ∧
      IsInverseEquiv ((Nat.iterate (overlapStepFin k) n L₀).toFinset : Set (FreeMonoid (Fin k)))
        (L₀.toFinset : Set (FreeMonoid (Fin k))) ∧
      (IsOverlapFreeSet
          ((Nat.iterate (overlapStepFin k) n L₀).toFinset : Set (FreeMonoid (Fin k))) ∨
        wordSetWeight (Nat.iterate (overlapStepFin k) n L₀).toFinset + n ≤
          wordSetWeight L₀.toFinset) := by
    intro n; induction n with
    | zero => exact ⟨hL₀_1, IsInverseEquiv.refl _, Or.inr (by simp)⟩
    | succ n ih =>
      rcases ih with ⟨h1, hie, hdisj⟩; rw [Function.iterate_succ_apply']
      rcases overlapStepFin_spec k (Nat.iterate (overlapStepFin k) n L₀) h1 with
        ⟨hfix, hof⟩ | ⟨h1', hwt_lt, hie'⟩
      · rw [hfix]; exact ⟨h1, hie, Or.inl hof⟩
      · refine ⟨h1', hie'.trans hie, ?_⟩
        rcases hdisj with hof | hle
        · exfalso
          cases hval : findSomeFold (fun u ↦ findSomeFold (fun v ↦ tryReducePairFin k
              (Nat.iterate (overlapStepFin k) n L₀) u v) (Nat.iterate (overlapStepFin k) n L₀))
              (Nat.iterate (overlapStepFin k) n L₀) with
          | none =>
            have : overlapStepFin k (Nat.iterate (overlapStepFin k) n L₀) =
                Nat.iterate (overlapStepFin k) n L₀ := by simp [overlapStepFin, hval]
            rw [this] at hwt_lt; omega
          | some M' =>
            rcases findOverlapStep_eq_some hval with
              ⟨u, hu, v, hv, i, j, hu_eq, hv_eq, hb, hac, _⟩
            exact hof.not_wordsOverlap (List.mem_toFinset.mpr hu)
              (List.mem_toFinset.mpr hv) (Or.inl ⟨_, _, _, hb, hac, hu_eq, hv_eq⟩)
        · exact Or.inr (by omega)
  rcases hstep_inv bound with ⟨h1b, hie, hdisj⟩
  have hof : IsOverlapFreeSet ((iterOverlapFin k L).toFinset : Set (FreeMonoid (Fin k))) := by
    rcases hdisj with hof | hle
    · exact hof
    · have hw0 : wordSetWeight L₀.toFinset ≤ bound :=
        le_trans (by simp only [wordSetWeight_def]; exact Finset.sum_le_sum_of_subset fun x hx ↦
            List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hx)).1)
          (wordSetWeight_le_sum_length k L)
      rcases overlapStepFin_spec k (Nat.iterate (overlapStepFin k) bound L₀) h1b with
        ⟨_, hof'⟩ | ⟨_, hwt_lt, _⟩
      · exact hof'
      · omega
  have hie_L : IsInverseEquiv ((iterOverlapFin k L).toFinset : Set (FreeMonoid (Fin k)))
      ({w | w ∈ L} : Set (FreeMonoid (Fin k))) := by
    rw [hset₀] at hie; exact hie.trans (isInverseEquiv_diff_singleton_one _)
  exact Finset.coe_inj.mp (overlapFree_unique_of_isInverseEquiv hof
    (isOverlapFreeSet_coe_reduceListOverlapFree L) hie_L
    (isInverseEquiv_coe_reduceListOverlapFree L))

/-- For every $k \in \mathbb{N}$, the predicate asking whether $\langle \mathrm{Fin}\;k :
\mathbf{i}(S)\rangle$ is a group (all words of $\langle \mathrm{Fin}\;k\rangle$ become invertible)
is a computable predicate on `Finset (FreeMonoid (Fin k))`. -/
theorem computablePred_forall_isUnit_freeAdjoinInv_of (k : ℕ) :
    ComputablePred (fun S : Finset (FreeMonoid (Fin k)) ↦
      ∀ w : FreeMonoid (Fin k), IsUnit (FreeAdjoinInv.of (S : Set (FreeMonoid (Fin k))) w)) := by
  let _ : DecidableEq (FreeMonoid (Fin k)) := decEqFreeMonoid'
  have htoList : Primrec (FreeMonoid.toList : FreeMonoid (Fin k) → List (Fin k)) := Primrec.of_equiv
  have hbound : Primrec (fun L : List (FreeMonoid (Fin k)) ↦
      (L.map (fun w ↦ w.toList.length)).sum) :=
    (Primrec.list_foldr Primrec.id (Primrec.const 0) (Primrec.to₂ (Primrec.nat_add.comp
      (Primrec.list_length.comp (htoList.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)))).of_eq fun L ↦ by
      induction L with | nil => rfl | cons _ _ ih => simp [ih.symm]
  have hiter : Primrec (iterOverlapFin k) := Primrec.nat_iterate hbound
    (Primrec.listFilter (PrimrecPred.not (Primrec.eq.comp htoList (Primrec.const []))))
    ((primrec_overlapStepFin k).comp₂ Primrec₂.right)
  have hmem_rel : PrimrecRel (fun (M : List (FreeMonoid (Fin k))) (x : Fin k) ↦
      FreeMonoid.of x ∈ M) :=
    PrimrecPred.of_eq (Primrec.nat_lt.comp (Primrec₂.comp (@Primrec.list_idxOf _ _ decEqFreeMonoid')
      (((Primrec.of_equiv_symm.comp (Primrec.list_cons.comp Primrec.id (Primrec.const []))).of_eq
        fun _ ↦ rfl : Primrec (FreeMonoid.of : Fin k → FreeMonoid (Fin k))).comp Primrec.snd)
      Primrec.fst) (Primrec.list_length.comp Primrec.fst)) fun _ ↦ List.idxOf_lt_length_iff
  have hpred_list : PrimrecPred (fun L : List (FreeMonoid (Fin k)) ↦
      ∀ x : Fin k, FreeMonoid.of x ∈ iterOverlapFin k L) :=
    PrimrecPred.of_eq (hmem_rel.swap.forall_mem_list.comp (Primrec.const (List.finRange k)) hiter)
      fun L ↦ by simp
  let _ : Primcodable {L : List ℕ //
      L.Pairwise (· < ·) ∧ ∀ n ∈ L, (Encodable.decode₂ (FreeMonoid (Fin k)) n).isSome = true} :=
    Primcodable.subtype (primrecPred_validSortedNatList (FreeMonoid (Fin k)))
  have hfilterMap : Primrec (fun L : List ℕ ↦
      L.filterMap (Encodable.decode₂ (FreeMonoid (Fin k)))) :=
    (Primrec.list_foldr Primrec.id (Primrec.const ([] : List (FreeMonoid (Fin k))))
      (Primrec.to₂ (Primrec.option_casesOn (Primrec.decode₂.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)
        (Primrec.to₂ (Primrec.list_cons.comp
          (Primrec.snd : Primrec fun r : (List ℕ × (ℕ × List (FreeMonoid (Fin k)))) ×
            FreeMonoid (Fin k) ↦ r.2)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))).of_eq fun L ↦ by
      induction L with
      | nil => rfl
      | cons n ns ih => cases h : Encodable.decode₂ (FreeMonoid (Fin k)) n <;> simp [h, ih.symm]
  rcases hpred_list.comp (hfilterMap.comp (Primrec.subtype_val.comp
    (Primrec.of_equiv (e := finsetEquivSortedNatList (FreeMonoid (Fin k)))))) with ⟨f, hf⟩
  let hcomp : ComputablePred (fun S : Finset (FreeMonoid (Fin k)) ↦
      ∀ x : Fin k, FreeMonoid.of x ∈ iterOverlapFin k
        ((finsetEquivSortedNatList (FreeMonoid (Fin k)) S).1.filterMap
          (Encodable.decode₂ (FreeMonoid (Fin k))))) := ⟨f, hf.to_comp⟩
  refine hcomp.of_eq fun S ↦ ?_
  rw [forall_isUnit_freeAdjoinInv_of_iff_forall_mem_reduceToOverlapFree]
  let L := ((finsetEquivSortedNatList (FreeMonoid (Fin k)) S).1.filterMap
    (Encodable.decode₂ (FreeMonoid (Fin k))))
  have hsetL : ({w | w ∈ L} : Set (FreeMonoid (Fin k))) = (S : Set (FreeMonoid (Fin k))) := by
    ext x; have hinv := congrArg (fun T : Finset (FreeMonoid (Fin k)) ↦ x ∈ T)
      ((finsetEquivSortedNatList (FreeMonoid (Fin k))).left_inv S)
    simp only [finsetEquivSortedNatList, List.mem_toFinset] at hinv; exact eq_iff_iff.mp hinv
  have hred_eq : reduceToOverlapFree S = (iterOverlapFin k L).toFinset := by
    rw [iterOverlapFin_spec]
    exact Finset.coe_inj.mp (overlapFree_unique_of_isInverseEquiv
      (isOverlapFreeSet_coe_reduceToOverlapFree S) (isOverlapFreeSet_coe_reduceListOverlapFree L)
      (isInverseEquiv_coe_reduceToOverlapFree S)
      (hsetL ▸ isInverseEquiv_coe_reduceListOverlapFree L))
  simp [L, hred_eq]

end ComputablePredicate

end ComputableWordProblem

/-! ### 3. Strict Inclusion into Special Monoids and Undecidability Deduction -/

section StrictInclusionAndUndecidability

/-- Two-element set $\{x^2 y^2, x^3 y^4\} \subseteq \langle \mathrm{Fin}\;2\rangle$ separating
invertibility in $\langle x, y : \mathbf{i}(S)\rangle$ from invertibility in the special monoid
$\langle x, y \mid x^2 y^2 = 1,\, x^3 y^4 = 1\rangle$. -/
@[expose] def xSqYSqAndXCubeYPowFourSet : Set (FreeMonoid (Fin 2)) :=
  {FreeMonoid.of 0 ^ 2 * FreeMonoid.of 1 ^ 2, FreeMonoid.of 0 ^ 3 * FreeMonoid.of 1 ^ 4}

lemma xSqYSqAndXCubeYPowFourSet_def : xSqYSqAndXCubeYPowFourSet =
    {FreeMonoid.of 0 ^ 2 * FreeMonoid.of 1 ^ 2, FreeMonoid.of 0 ^ 3 * FreeMonoid.of 1 ^ 4} := rfl

/-- The set $\{x^2 y^2, x^3 y^4\} \subseteq \langle \mathrm{Fin}\;2\rangle$ is overlap-free. -/
theorem isOverlapFreeSet_xSqYSqAndXCubeYPowFourSet :
    IsOverlapFreeSet xSqYSqAndXCubeYPowFourSet := by
  let _ : DecidableEq (FreeMonoid (Fin 2)) := decEqFreeMonoid'
  have hcoe : (({FreeMonoid.of 0 ^ 2 * FreeMonoid.of 1 ^ 2,
      FreeMonoid.of 0 ^ 3 * FreeMonoid.of 1 ^ 4} : Finset (FreeMonoid (Fin 2))) :
      Set (FreeMonoid (Fin 2))) = xSqYSqAndXCubeYPowFourSet := by
    simp [xSqYSqAndXCubeYPowFourSet_def]
  rw [← hcoe]; decide

/-- The generator $x = \mathrm{of}\;0$ is not invertible in
$\langle x, y : \mathbf{i}(x^2 y^2, x^3 y^4)\rangle$. -/
theorem not_isUnit_xSqYSqAndXCubeYPowFourSet_of_zero :
    ¬ IsUnit (FreeAdjoinInv.of xSqYSqAndXCubeYPowFourSet (FreeMonoid.of 0)) := by
  rw [isUnit_freeAdjoinInv_of_iff isOverlapFreeSet_xSqYSqAndXCubeYPowFourSet]
  intro hmem
  have hlen4 : ∀ w ∈ Submonoid.closure xSqYSqAndXCubeYPowFourSet, w = 1 ∨ 4 ≤ w.toList.length := by
    intro w hw; induction hw using Submonoid.closure_induction with
    | mem g hg => rcases hg with rfl | rfl <;> right <;> decide
    | one => exact Or.inl rfl
    | mul a b _ _ iha ihb =>
      rcases iha with rfl | ha
      · simpa using ihb
      · right; rw [FreeMonoid.toList_mul, List.length_append]; omega
  rcases hlen4 (FreeMonoid.of 0) hmem with h1 | h4
  · exact FreeMonoid.of_ne_one 0 h1
  · simp at h4

/-- The generator $x = \mathrm{of}\;0$ becomes a two-sided unit (in fact equal to $1$) in the
special monoid $\langle x, y \mid x^2 y^2 = 1,\, x^3 y^4 = 1\rangle$. -/
theorem isUnit_specialMonoid_xSqYSqAndXCubeYPowFourSet_of_zero :
    IsUnit (SpecialMonoid.mk xSqYSqAndXCubeYPowFourSet (FreeMonoid.of 0)) := by
  let x : SpecialMonoid (Fin 2) xSqYSqAndXCubeYPowFourSet :=
    SpecialMonoid.mk xSqYSqAndXCubeYPowFourSet (FreeMonoid.of 0)
  let y : SpecialMonoid (Fin 2) xSqYSqAndXCubeYPowFourSet :=
    SpecialMonoid.mk xSqYSqAndXCubeYPowFourSet (FreeMonoid.of 1)
  have hx2y2 : x ^ 2 * y ^ 2 = 1 := by
    have hm : FreeMonoid.of 0 ^ 2 * FreeMonoid.of 1 ^ 2 ∈ xSqYSqAndXCubeYPowFourSet :=
      Set.mem_insert _ _
    simpa only [x, y, map_mul, map_pow] using SpecialMonoid.mk_eq_one_of_mem hm
  have hx3y4 : x ^ 3 * y ^ 4 = 1 := by
    have hm : FreeMonoid.of 0 ^ 3 * FreeMonoid.of 1 ^ 4 ∈ xSqYSqAndXCubeYPowFourSet :=
      Set.mem_insert_of_mem _ (Set.mem_singleton _)
    simpa only [x, y, map_mul, map_pow] using SpecialMonoid.mk_eq_one_of_mem hm
  have hx1 : x = 1 := by
    have hxy2 : x * y ^ 2 = 1 := by
      calc x * y ^ 2 = x * (x ^ 2 * y ^ 2) * y ^ 2 := by rw [hx2y2, mul_one]
        _ = x ^ 3 * y ^ 4 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        _ = 1 := hx3y4
    calc x = x * (x * y ^ 2) := by rw [hxy2, mul_one]
      _ = x ^ 2 * y ^ 2 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = 1 := hx2y2
  change IsUnit x; rw [hx1]; exact isUnit_one

/-- **Strict inclusion of invertible words**: for $T = \{x^2 y^2, x^3 y^4\} \subseteq
\langle \mathrm{Fin}\;2\rangle$, the set of words of $\langle \mathrm{Fin}\;2\rangle$ invertible in
$\langle x, y : \mathbf{i}(T)\rangle$ is strictly contained in the set of words invertible in
the special monoid $\langle x, y \mid x^2 y^2 = 1,\, x^3 y^4 = 1\rangle$. -/
theorem strict_inclusion_invertible_specialMonoid :
    {w : FreeMonoid (Fin 2) | IsUnit (FreeAdjoinInv.of xSqYSqAndXCubeYPowFourSet w)} ⊂
      {w : FreeMonoid (Fin 2) | IsUnit (SpecialMonoid.mk xSqYSqAndXCubeYPowFourSet w)} :=
  ssubset_iff_subset_ne.mpr
    ⟨invertible_subset_specialMonoid_invertible xSqYSqAndXCubeYPowFourSet, fun heq ↦
      not_isUnit_xSqYSqAndXCubeYPowFourSet_of_zero
        ((Set.ext_iff.mp heq (FreeMonoid.of 0)).mpr
          isUnit_specialMonoid_xSqYSqAndXCubeYPowFourSet_of_zero)⟩

/-- **Computability deduction**: for any $k \in \mathbb{N}$, if it is undecidable whether the
special monoid $\langle \mathrm{Fin}\;k \mid w = 1 \;(w \in S)\rangle$ is a group (all elements
of $\langle \mathrm{Fin}\;k\rangle$ become invertible), then there exists a finite subset
$S : \mathrm{Finset}\;(\mathrm{FreeMonoid}\;(\mathrm{Fin}\;k))$ for which the set of words
invertible in $\langle \mathrm{Fin}\;k : \mathbf{i}(S)\rangle$ is strictly contained in the set
of words invertible in $\langle \mathrm{Fin}\;k \mid w = 1 \;(w \in S)\rangle$. -/
theorem not_forall_eq_invertible_specialMonoid_of_undecidable (k : ℕ)
    (hundec : ¬ ComputablePred (fun S : Finset (FreeMonoid (Fin k)) ↦
      ∀ w : FreeMonoid (Fin k), IsUnit (SpecialMonoid.mk (S : Set (FreeMonoid (Fin k))) w))) :
    ∃ S : Finset (FreeMonoid (Fin k)),
      {w : FreeMonoid (Fin k) | IsUnit (FreeAdjoinInv.of (S : Set (FreeMonoid (Fin k))) w)} ⊂
        {w : FreeMonoid (Fin k) | IsUnit (SpecialMonoid.mk (S : Set (FreeMonoid (Fin k))) w)} := by
  by_contra hno; push Not at hno
  refine hundec ((computablePred_forall_isUnit_freeAdjoinInv_of k).of_eq fun S ↦
    forall_congr' fun w ↦ Set.ext_iff.mp (by_contra fun hne ↦ hno S (ssubset_iff_subset_ne.mpr
      ⟨invertible_subset_specialMonoid_invertible (S : Set (FreeMonoid (Fin k))), hne⟩)) w)

end StrictInclusionAndUndecidability

end Papers.arxiv_2510_07617
