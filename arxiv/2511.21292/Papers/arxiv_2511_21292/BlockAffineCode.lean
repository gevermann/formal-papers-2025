module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xubin Hu, Liming Ma, "The automorphism
   groups of a maximal function field with the second largest genus and its algebraic geometry
   codes", arXiv:2511.21292 (v1), https://arxiv.org/abs/2511.21292. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.FieldTheory.FunctionField.GoppaCodeAut
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic

/-!
# Block-Affine Linear Codes and Their Wreath-Product Automorphism Groups

Formalizes the degree-$1$ and degree-$2$ block-constant affine evaluation codes on $L \times B$
over a field $L$ and identifies their permutation automorphism groups with the semidirect product
$(L \to \mathrm{Perm}\,B) \rtimes \mathrm{Aff}_1(L)$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_21292.affinePerm`, `Papers.arxiv_2511_21292.AffinePerm1`,
  `Papers.arxiv_2511_21292.natCard_affinePerm1`: $1$-dimensional affine permutation group
  $\mathrm{Aff}_1(L) \le \mathrm{Perm}\,L$.
- `Papers.arxiv_2511_21292.blockAffineAction`, `Papers.arxiv_2511_21292.blockAffinePermHom`:
  wreath-product action and embedding into $\mathrm{Perm}(L \times B)$.
- `Papers.arxiv_2511_21292.blockAffineCode1`, `Papers.arxiv_2511_21292.blockAffineCode2`,
  `Papers.arxiv_2511_21292.permutationAutBlockAffineCode1Equiv`,
  `Papers.arxiv_2511_21292.permutationAutBlockAffineCode2Equiv`: block-constant linear codes of
  degrees $1$ and $2$ and their permutation automorphism group isomorphisms.

## Source correspondence

- `Automorphism_group_of_Abdon-Torres_curve.tex`
  (`arXiv:2511.21292v1`): Section 5, Theorem `\label{prop:5.2}` (`\label{prop:aut_code_easy}`,
  item (2)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_21292

open Polynomial TauCeti

/-- Affine permutation `x ↦ a * x + b` on a field `L`. -/
def affinePerm {L : Type*} [Field L] (a : Lˣ) (b : L) : Equiv.Perm L where
  toFun x := (a : L) * x + b
  invFun y := (a⁻¹ : Lˣ) * (y - b)
  left_inv x := by simp
  right_inv y := by simp

@[simp] theorem affinePerm_apply {L : Type*} [Field L] (a : Lˣ) (b x : L) :
    affinePerm a b x = (a : L) * x + b := by rw [affinePerm]; rfl

@[simp] theorem affinePerm_symm_apply {L : Type*} [Field L] (a : Lˣ) (b y : L) :
    (affinePerm a b).symm y = (a⁻¹ : Lˣ) * (y - b) := by rw [affinePerm]; rfl

private lemma symm_affine_eq {L : Type*} [Field L] {π : Equiv.Perm L} {a : Lˣ} {b : L}
    (h : ∀ x : L, π x = (a : L) * x + b) (y : L) : π.symm y = (a⁻¹ : Lˣ) * (y - b) := by
  have hxy := h (π.symm y); rw [Equiv.apply_symm_apply] at hxy
  rw [← eq_sub_of_add_eq hxy.symm]; simp

/-- The 1-dimensional affine group `Aff₁(L) ≤ Perm L` (`x ↦ a * x + b` for `a ∈ Lˣ`, `b ∈ L`). -/
def AffinePerm1 (L : Type*) [Field L] : Subgroup (Equiv.Perm L) where
  carrier := {π : Equiv.Perm L | ∃ (a : Lˣ) (b : L), ∀ x : L, π x = (a : L) * x + b}
  one_mem' := ⟨1, 0, fun x ↦ by simp⟩
  mul_mem' := by
    rintro π₁ π₂ ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩
    exact ⟨a₁ * a₂, (a₁ : L) * b₂ + b₁, fun x ↦ by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, h₁, h₂, Units.val_mul]; ring⟩
  inv_mem' := by
    rintro π ⟨a, b, h⟩
    exact ⟨a⁻¹, -((a⁻¹ : Lˣ) * b), fun y ↦ by rw [Equiv.Perm.inv_def, symm_affine_eq h y]; ring⟩

theorem affinePerm1_def (L : Type*) [Field L] :
    (AffinePerm1 L : Set (Equiv.Perm L)) =
      {π : Equiv.Perm L | ∃ (a : Lˣ) (b : L), ∀ x : L, π x = (a : L) * x + b} := by ext π; rfl

@[simp, grind =] theorem mem_affinePerm1_iff {L : Type*} [Field L] {π : Equiv.Perm L} :
    π ∈ AffinePerm1 L ↔ ∃ (a : Lˣ) (b : L), ∀ x : L, π x = (a : L) * x + b := Iff.rfl

theorem affinePerm_mem_affinePerm1 {L : Type*} [Field L] (a : Lˣ) (b : L) :
    affinePerm a b ∈ AffinePerm1 L := ⟨a, b, fun x ↦ affinePerm_apply a b x⟩

/-- Over a finite field `L`, `|Aff₁(L)| = |L| * (|L| - 1)`. -/
theorem natCard_affinePerm1 (L : Type*) [Field L] [Finite L] :
    Nat.card (AffinePerm1 L) = Nat.card L * (Nat.card L - 1) := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let e : (Lˣ × L) ≃ AffinePerm1 L :=
    { toFun p := ⟨affinePerm p.1 p.2, affinePerm_mem_affinePerm1 p.1 p.2⟩
      invFun π := (Units.mk0 (π.1 1 - π.1 0) (fun h0 ↦
        one_ne_zero (π.1.injective (sub_eq_zero.mp h0))), π.1 0)
      left_inv p := by ext <;> simp
      right_inv π := by
        obtain ⟨a, b, h⟩ := mem_affinePerm1_iff.mp π.2; ext x
        simp only [affinePerm_apply, h 1, h 0, mul_one, mul_zero, zero_add, add_sub_cancel_right,
          Units.val_mk0, ← h x] }
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_units, mul_comm]

/-- Right-to-left shift action of `AffinePerm1 L` on `L → Equiv.Perm B`:
`(blockAffineAction L B π σ) y = σ (π⁻¹ y)`. -/
def blockAffineAction (L B : Type*) [Field L] :
    AffinePerm1 L →* MulAut (L → Equiv.Perm B) where
  toFun π :=
    { toFun σ y := σ ((π : Equiv.Perm L).symm y)
      invFun σ y := σ ((π : Equiv.Perm L) y)
      left_inv σ := funext fun y ↦ by simp
      right_inv σ := funext fun y ↦ by simp
      map_mul' _ _ := funext fun _ ↦ rfl }
  map_one' := by ext σ y b; rfl
  map_mul' _ _ := by ext σ y b; simp [Equiv.Perm.mul_def]

@[simp] theorem blockAffineAction_apply {L B : Type*} [Field L] (π : AffinePerm1 L)
    (σ : L → Equiv.Perm B) (y : L) :
    blockAffineAction L B π σ y = σ ((π : Equiv.Perm L).symm y) := by rw [blockAffineAction]; rfl

/-- Embedding of `(L → Perm B) ⋊[blockAffineAction L B] Aff₁(L)` into `Equiv.Perm (L × B)`
via `(σ, π) · (x, b) = (π x, σ (π x) b)`. -/
def blockAffinePermHom (L B : Type*) [Field L] :
    ((L → Equiv.Perm B) ⋊[blockAffineAction L B] AffinePerm1 L) →* Equiv.Perm (L × B) where
  toFun g :=
    { toFun p := ((g.right : Equiv.Perm L) p.1, g.left ((g.right : Equiv.Perm L) p.1) p.2)
      invFun q := ((g.right : Equiv.Perm L).symm q.1, (g.left q.1).symm q.2)
      left_inv p := by ext <;> simp
      right_inv q := by ext <;> simp }
  map_one' := by ext p <;> rfl
  map_mul' g h := by
    ext p; · rfl
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_fn_mk,
        SemidirectProduct.mul_left, SemidirectProduct.mul_right, Pi.mul_apply,
        blockAffineAction_apply, Subgroup.coe_mul, Equiv.symm_apply_apply]

@[simp] theorem blockAffinePermHom_apply {L B : Type*} [Field L]
    (g : (L → Equiv.Perm B) ⋊[blockAffineAction L B] AffinePerm1 L) (p : L × B) :
    blockAffinePermHom L B g p =
      ((g.right : Equiv.Perm L) p.1, g.left ((g.right : Equiv.Perm L) p.1) p.2) := by
  rw [blockAffinePermHom]; rfl

@[simp] theorem blockAffinePermHom_symm_apply {L B : Type*} [Field L]
    (g : (L → Equiv.Perm B) ⋊[blockAffineAction L B] AffinePerm1 L) (q : L × B) :
    (blockAffinePermHom L B g).symm q =
      ((g.right : Equiv.Perm L).symm q.1, (g.left q.1).symm q.2) := by
  rw [blockAffinePermHom]; rfl

private theorem blockAffinePermHom_injective (L B : Type*) [Field L] [Nonempty B] :
    Function.Injective (blockAffinePermHom L B) := by
  intro g₁ g₂ h; obtain ⟨b₀⟩ := ‹Nonempty B›
  have hright : g₁.right = g₂.right := by
    ext x; simpa only [blockAffinePermHom_apply] using
      congrArg (fun e : Equiv.Perm (L × B) ↦ (e (x, b₀)).1) h
  have hleft : g₁.left = g₂.left := by
    funext y; ext b
    have h2 := congrArg
      (fun e : Equiv.Perm (L × B) ↦ (e ((g₁.right : Equiv.Perm L).symm y, b)).2) h
    simpa only [blockAffinePermHom_apply, hright, Equiv.apply_symm_apply] using h2
  exact SemidirectProduct.ext hleft hright

/-- Linear code on `L × B` spanned by the constant function and `p ↦ p.1`. -/
def blockAffineCode1 (L B : Type*) [Field L] : LinearCode L (L × B) :=
  Submodule.span L {fun _ ↦ (1 : L), fun p ↦ p.1}

/-- Linear code on `L × B` spanned by `1`, `p.1`, and `p.1 ^ 2`. -/
def blockAffineCode2 (L B : Type*) [Field L] : LinearCode L (L × B) :=
  Submodule.span L {fun _ ↦ (1 : L), fun p ↦ p.1, fun p ↦ p.1 ^ 2}

theorem mem_blockAffineCode1_iff {L B : Type*} [Field L] {f : (L × B) → L} :
    f ∈ blockAffineCode1 L B ↔ ∃ c₀ c₁ : L, ∀ p : L × B, f p = c₀ + c₁ * p.1 := by
  rw [blockAffineCode1, Submodule.mem_span_pair]
  exact ⟨fun ⟨c₀, c₁, h⟩ ↦ ⟨c₀, c₁, fun p ↦ by rw [← h]; simp [smul_eq_mul]⟩,
    fun ⟨c₀, c₁, hf⟩ ↦ ⟨c₀, c₁, funext fun p ↦ by simp [hf p, smul_eq_mul]⟩⟩

theorem mem_blockAffineCode2_iff {L B : Type*} [Field L] {f : (L × B) → L} :
    f ∈ blockAffineCode2 L B ↔
      ∃ c₀ c₁ c₂ : L, ∀ p : L × B, f p = c₀ + c₁ * p.1 + c₂ * p.1 ^ 2 := by
  rw [blockAffineCode2, Submodule.mem_span_insert]
  refine ⟨fun ⟨c₀, z, hz, h⟩ ↦ ?_, fun ⟨c₀, c₁, c₂, hf⟩ ↦ ⟨c₀,
    c₁ • (fun p : L × B ↦ p.1) + c₂ • (fun p : L × B ↦ p.1 ^ 2), ?_,
    funext fun p ↦ by simp [hf p, smul_eq_mul, add_assoc]⟩⟩
  · obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.mp hz
    exact ⟨c₀, c₁, c₂, fun p ↦ by simp [h, smul_eq_mul, add_assoc]⟩
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma mem_codePermSubgroup_blockAffineCode1_of_affine {L B : Type*} [Field L]
    (g : (L → Equiv.Perm B) ⋊[blockAffineAction L B] AffinePerm1 L) :
    blockAffinePermHom L B g ∈ LinearCode.codePermSubgroup (blockAffineCode1 L B) := by
  rw [LinearCode.mem_codePermSubgroup_iff_forall]
  obtain ⟨a, b, hπ⟩ := mem_affinePerm1_iff.mp g.right.2
  intro f; simp only [mem_blockAffineCode1_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨c₀, c₁, hf⟩; refine ⟨c₀ + c₁ * b, c₁ * (a : L), fun p ↦ ?_⟩
    rw [show f p = (f ∘ (blockAffinePermHom L B g).symm) (blockAffinePermHom L B g p) by simp,
      hf (blockAffinePermHom L B g p), blockAffinePermHom_apply, hπ p.1]; ring
  · rintro ⟨c₀, c₁, hf⟩; refine ⟨c₀ - c₁ * (a⁻¹ : Lˣ) * b, c₁ * (a⁻¹ : Lˣ), fun q ↦ ?_⟩
    rw [Function.comp_apply, hf ((blockAffinePermHom L B g).symm q),
      blockAffinePermHom_symm_apply, symm_affine_eq hπ q.1]; ring

private lemma mem_codePermSubgroup_blockAffineCode2_of_affine {L B : Type*} [Field L]
    (g : (L → Equiv.Perm B) ⋊[blockAffineAction L B] AffinePerm1 L) :
    blockAffinePermHom L B g ∈ LinearCode.codePermSubgroup (blockAffineCode2 L B) := by
  rw [LinearCode.mem_codePermSubgroup_iff_forall]
  obtain ⟨a, b, hπ⟩ := mem_affinePerm1_iff.mp g.right.2
  intro f; simp only [mem_blockAffineCode2_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨c₀, c₁, c₂, hf⟩
    refine ⟨c₀ + c₁ * b + c₂ * b ^ 2, c₁ * (a : L) + 2 * c₂ * (a : L) * b, c₂ * (a : L) ^ 2,
      fun p ↦ ?_⟩
    rw [show f p = (f ∘ (blockAffinePermHom L B g).symm) (blockAffinePermHom L B g p) by simp,
      hf (blockAffinePermHom L B g p), blockAffinePermHom_apply, hπ p.1]; ring
  · rintro ⟨c₀, c₁, c₂, hf⟩
    refine ⟨c₀ - c₁ * (a⁻¹ : Lˣ) * b + c₂ * ((a⁻¹ : Lˣ) : L) ^ 2 * b ^ 2,
      c₁ * (a⁻¹ : Lˣ) - 2 * c₂ * ((a⁻¹ : Lˣ) : L) ^ 2 * b, c₂ * ((a⁻¹ : Lˣ) : L) ^ 2, fun q ↦ ?_⟩
    rw [Function.comp_apply, hf ((blockAffinePermHom L B g).symm q),
      blockAffinePermHom_symm_apply, symm_affine_eq hπ q.1]; ring

private lemma exists_blockAffinePermHom_eq_of_fst_affine {L B : Type*} [Field L] [Nonempty B]
    {e : Equiv.Perm (L × B)} (he : ∃ c₀ c₁ : L, ∀ p : L × B, (e p).1 = c₀ + c₁ * p.1)
    (hesymm : ∃ d₀ d₁ : L, ∀ q : L × B, (e.symm q).1 = d₀ + d₁ * q.1) :
    ∃ g : (L → Equiv.Perm B) ⋊[blockAffineAction L B] AffinePerm1 L,
      blockAffinePermHom L B g = e := by
  obtain ⟨c₀, c₁, hc⟩ := he; obtain ⟨d₀, d₁, hd⟩ := hesymm; obtain ⟨b₀⟩ := ‹Nonempty B›
  have hid (x : L) : x = d₀ + d₁ * (c₀ + c₁ * x) := by
    have hx : (e.symm (e (x, b₀))).1 = x := by simp
    rw [hd (e (x, b₀)), hc (x, b₀)] at hx; exact hx.symm
  have hc1 : c₁ ≠ 0 := fun hz ↦ by
    have h0 := hid 0; have h1 := hid 1; subst c₁; simp only [zero_mul, add_zero] at h0 h1
    exact zero_ne_one (h0.trans h1.symm)
  let π : AffinePerm1 L := ⟨affinePerm (Units.mk0 c₁ hc1) c₀, affinePerm_mem_affinePerm1 _ _⟩
  have hπ (p : L × B) : (e p).1 = (π : Equiv.Perm L) p.1 := by
    rw [hc p, Subgroup.coe_mk, affinePerm_apply, Units.val_mk0]; ring
  let σ : L → Equiv.Perm B := fun y ↦
    { toFun b := (e ((π : Equiv.Perm L).symm y, b)).2
      invFun b' := (e.symm (y, b')).2
      left_inv b := by
        let q₀ : L × B := ((π : Equiv.Perm L).symm y, b)
        have heq : (y, (e q₀).2) = e q₀ :=
          Prod.ext ((Equiv.apply_symm_apply (π : Equiv.Perm L) y).symm.trans (hπ q₀).symm) rfl
        dsimp only; rw [heq, Equiv.symm_apply_apply]
      right_inv b' := by
        have hfst : (e.symm (y, b')).1 = (π : Equiv.Perm L).symm y := (π : Equiv.Perm L).injective
          (by rw [Equiv.apply_symm_apply, ← hπ (e.symm (y, b')), Equiv.apply_symm_apply])
        have heq : ((π : Equiv.Perm L).symm y, (e.symm (y, b')).2) = e.symm (y, b') :=
          Prod.ext hfst.symm rfl
        dsimp only; rw [heq, Equiv.apply_symm_apply] }
  refine ⟨⟨σ, π⟩, ?_⟩; ext p; exacts [(hπ p).symm, by simp [σ]]

private lemma comp_perm_mem_of_mem_codePermSubgroup {L B : Type*} [Field L]
    {C : LinearCode L (L × B)} {e : Equiv.Perm (L × B)}
    (he : e ∈ LinearCode.codePermSubgroup C) {f : (L × B) → L} (hf : f ∈ C) : (f ∘ e) ∈ C :=
  ((LinearCode.mem_codePermSubgroup_iff_forall C e).mp he (f ∘ e)).mp
    ((show (f ∘ e) ∘ e.symm = f by ext p; simp).symm ▸ hf)

private lemma natDegree_quad_le {L : Type*} [Field L] (a b c : L) :
    (C a + C b * X + C c * X ^ 2).natDegree ≤ 2 :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le (by simp) (natDegree_mul_le.trans (by
      rw [natDegree_C, zero_add]; exact natDegree_X_le.trans (by decide)))))
    (natDegree_C_mul_X_pow_le _ _))

private lemma fst_linear_of_mem_codePermSubgroup_blockAffineCode2 {L B : Type*} [Field L]
    [Nonempty B] (hL : 5 ≤ Nat.card L) {e : Equiv.Perm (L × B)}
    (he : e ∈ LinearCode.codePermSubgroup (blockAffineCode2 L B)) :
    ∃ c₀ c₁ : L, ∀ p : L × B, (e p).1 = c₀ + c₁ * p.1 := by
  obtain ⟨c₀, c₁, c₂, hc⟩ := mem_blockAffineCode2_iff.mp (comp_perm_mem_of_mem_codePermSubgroup he
    (Submodule.subset_span (by simp) : (fun p : L × B ↦ p.1) ∈ blockAffineCode2 L B))
  obtain ⟨d₀, d₁, d₂, hd⟩ := mem_blockAffineCode2_iff.mp (comp_perm_mem_of_mem_codePermSubgroup he
    (Submodule.subset_span (by simp) : (fun p : L × B ↦ p.1 ^ 2) ∈ blockAffineCode2 L B))
  obtain ⟨b₀⟩ := ‹Nonempty B›
  let _ : Finite L := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype L := Fintype.ofFinite L
  set P : L[X] := C c₀ + C c₁ * X + C c₂ * X ^ 2
  set Q : L[X] := C d₀ + C d₁ * X + C d₂ * X ^ 2
  have hPdeg : P.natDegree ≤ 2 := natDegree_quad_le c₀ c₁ c₂
  have hQdeg : Q.natDegree ≤ 2 := natDegree_quad_le d₀ d₁ d₂
  have hdeg4 : (P ^ 2 - Q).natDegree ≤ 4 := (natDegree_sub_le _ _).trans
    (max_le (natDegree_pow_le.trans (by omega)) (hQdeg.trans (by decide)))
  have hzero : P ^ 2 - Q = 0 := by
    by_contra hne
    have hroots : (Finset.univ : Finset L).val ≤ (P ^ 2 - Q).roots :=
      (Multiset.le_iff_subset (Finset.univ : Finset L).nodup).mpr fun x _ ↦
        (mem_roots hne).mpr <| by
          have hx1 : (e (x, b₀)).1 = P.eval x := by simpa [P] using hc (x, b₀)
          have hx2 : (e (x, b₀)).1 ^ 2 = Q.eval x := by simpa [Q] using hd (x, b₀)
          simp [eval_sub, eval_pow, ← hx1, ← hx2]
    have hcard_le := (Multiset.card_le_card hroots).trans (card_roots' _)
    rw [Finset.card_val, Finset.card_univ, ← Nat.card_eq_fintype_card] at hcard_le
    omega
  have hP4 : (P ^ 2).coeff 4 = c₂ ^ 2 := by
    rw [show P ^ 2 = C (c₀ ^ 2) + C (2 * c₀ * c₁) * X + C (c₁ ^ 2 + 2 * c₀ * c₂) * X ^ 2 +
      C (2 * c₁ * c₂) * X ^ 3 + C (c₂ ^ 2) * X ^ 4 by
        simp only [P, map_add, map_mul, map_pow, map_ofNat]; ring]
    simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]; norm_num
  have hcoeff4 := congrArg (fun R : L[X] ↦ R.coeff 4) (sub_eq_zero.mp hzero)
  rw [hP4, coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < 4), sq_eq_zero_iff] at hcoeff4
  exact ⟨c₀, c₁, fun p ↦ by simpa [hcoeff4] using hc p⟩

private noncomputable def blockAffineEquivOfCode {L B : Type*} [Field L] [Nonempty B]
    (C : LinearCode L (L × B))
    (h1 : ∀ g : (L → Equiv.Perm B) ⋊[blockAffineAction L B] AffinePerm1 L,
      blockAffinePermHom L B g ∈ LinearCode.codePermSubgroup C)
    (h2 : ∀ e : Equiv.Perm (L × B), e ∈ LinearCode.codePermSubgroup C →
      ∃ c₀ c₁ : L, ∀ p : L × B, (e p).1 = c₀ + c₁ * p.1) :
    TauCeti.permutationAut C ≃*
      ((L → Equiv.Perm B) ⋊[blockAffineAction L B] AffinePerm1 L) :=
  let φHom : ((L → Equiv.Perm B) ⋊[blockAffineAction L B] AffinePerm1 L) →*
      LinearCode.codePermSubgroup C :=
    { toFun g := ⟨blockAffinePermHom L B g, h1 g⟩
      map_one' := Subtype.ext (blockAffinePermHom L B).map_one
      map_mul' g h := Subtype.ext ((blockAffinePermHom L B).map_mul g h) }
  (LinearCode.permutationAutEquivPerm C).trans (MulEquiv.ofBijective φHom
    ⟨fun _ _ h ↦ blockAffinePermHom_injective L B (congrArg Subtype.val h), fun ⟨e, he⟩ ↦ by
      obtain ⟨g, hg⟩ := exists_blockAffinePermHom_eq_of_fst_affine (h2 e he) (h2 e⁻¹ (inv_mem he))
      exact ⟨g, Subtype.ext hg⟩⟩).symm

/-- **Automorphism group of the degree-1 block-affine code** (`span {1, p.1}` on `L × B`):
isomorphic to the wreath product `(L → Perm B) ⋊ Aff₁(L)`. -/
noncomputable def permutationAutBlockAffineCode1Equiv (L B : Type*) [Field L] [Nonempty B] :
    TauCeti.permutationAut (blockAffineCode1 L B) ≃*
      ((L → Equiv.Perm B) ⋊[blockAffineAction L B] AffinePerm1 L) :=
  blockAffineEquivOfCode (blockAffineCode1 L B) mem_codePermSubgroup_blockAffineCode1_of_affine
    fun _ he ↦ mem_blockAffineCode1_iff.mp (comp_perm_mem_of_mem_codePermSubgroup he
      (Submodule.subset_span (by simp)))

/-- **Automorphism group of the degree-2 block-affine code** (`span {1, p.1, p.1^2}` on `L × B`)
for `5 ≤ |L|`: isomorphic to the wreath product `(L → Perm B) ⋊ Aff₁(L)`. -/
noncomputable def permutationAutBlockAffineCode2Equiv (L B : Type*) [Field L] [Nonempty B]
    (hL : 5 ≤ Nat.card L) :
    TauCeti.permutationAut (blockAffineCode2 L B) ≃*
      ((L → Equiv.Perm B) ⋊[blockAffineAction L B] AffinePerm1 L) :=
  blockAffineEquivOfCode (blockAffineCode2 L B) mem_codePermSubgroup_blockAffineCode2_of_affine
    fun _ he ↦ fst_linear_of_mem_codePermSubgroup_blockAffineCode2 hL he

end Papers.arxiv_2511_21292
