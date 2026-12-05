module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor H. Fernandes, Jörg Koppitz, Tiwadee
   Musunthia, "Presentations for monoids of endomorphisms of a star graph", arXiv:2501.00222,
   https://arxiv.org/abs/2501.00222v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00222.Generators

/-!
# Presentations for `End S_n` and `swEnd S_n` (`4 ≤ n`)

Monoid presentations for `(starGraph ⟨0, _⟩).endMonoid` (Theorem 3.1) and
`(starGraph ⟨0, _⟩).strongWeakEndMonoid` (Theorem 3.2) for `4 ≤ n`, extending presentations of
`starTZero` and `(starGraph ⟨0, _⟩).endMonoid` respectively, following V. H. Fernandes, J. Koppitz,
and T. Musunthia (`arXiv:2501.00222v1`, Section 3, lines 485–590).

## Main declarations

- **Generator maps and embeddings**:
  `Papers.arxiv_2501_00222.starTZeroGen`,
  `Papers.arxiv_2501_00222.starEndGen`,
  `Papers.arxiv_2501_00222.starSWEndGen`,
  `Papers.arxiv_2501_00222.starEmb34`,
  `Papers.arxiv_2501_00222.starEmb45`.
- **Word identity for `4 ≤ n`**:
  `Papers.arxiv_2501_00222.starGenE_mul_starGenB_pow_mul_starGenE`.
- **Relations and presentations (Theorems 3.1 & 3.2)**:
  `Papers.arxiv_2501_00222.starEndRel`,
  `Papers.arxiv_2501_00222.isPresentation_starGraph_endMonoid`,
  `Papers.arxiv_2501_00222.starSWEndRel`,
  `Papers.arxiv_2501_00222.isPresentation_starGraph_strongWeakEndMonoid`.

## Source correspondence

`main.tex` (`arXiv:2501.00222v1`):
- Section 3, Theorem 3.1 (`\label{endpres}`, lines 494–547): presentation of `End S_n` (`4 ≤ n`)
  on `{a₀, b₀, e₀, z}` extending a presentation `⟨a₀, b₀, e₀ | R⟩` of `T⁰_{n-1}`.
- Section 3, Theorem 3.2 (`\label{presentations}`, lines 554–589): presentation of `swEnd S_n`
  (`4 ≤ n`) on `{a₀, b₀, e₀, z, z₀}` extending a presentation `⟨a₀, b₀, e₀, z | Q⟩` of `End S_n`.

## Formalization Notes

None.
-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2501_00222

open scoped Papers.arxiv_2501_00222

/-! ### 1. Generator Indexed Families and Free-Monoid Embeddings -/

section GeneratorFamilies

/-- Generating family `(a₀, b₀, e₀)` of `starTZero n _` for `3 ≤ n`. -/
def starTZeroGen (n : ℕ) (hn : 3 ≤ n) : Fin 3 → starTZero n (by omega)
  | 0 => ⟨starGenA n hn, starGenA_mem_starTZero hn⟩
  | 1 => ⟨starGenB n hn, starGenB_mem_starTZero hn⟩
  | 2 => ⟨starGenE n hn, starGenE_mem_starTZero hn⟩

@[simp, grind =] theorem starTZeroGen_zero (n : ℕ) (hn : 3 ≤ n) :
    starTZeroGen n hn 0 = ⟨starGenA n hn, starGenA_mem_starTZero hn⟩ := rfl

@[simp, grind =] theorem starTZeroGen_one (n : ℕ) (hn : 3 ≤ n) :
    starTZeroGen n hn 1 = ⟨starGenB n hn, starGenB_mem_starTZero hn⟩ := rfl

@[simp, grind =] theorem starTZeroGen_two (n : ℕ) (hn : 3 ≤ n) :
    starTZeroGen n hn 2 = ⟨starGenE n hn, starGenE_mem_starTZero hn⟩ := rfl

/-- Generating family `(a₀, b₀, e₀, z)` of `(starGraph ⟨0, _⟩).endMonoid` for `4 ≤ n`. -/
def starEndGen (n : ℕ) (hn : 4 ≤ n) : Fin 4 → (starGraph (⟨0, by omega⟩ : Fin n)).endMonoid
  | 0 => ⟨starGenA n (by omega), starTZero_le_starGraph_endMonoid _ (starGenA_mem_starTZero _)⟩
  | 1 => ⟨starGenB n (by omega), starTZero_le_starGraph_endMonoid _ (starGenB_mem_starTZero _)⟩
  | 2 => ⟨starGenE n (by omega), starTZero_le_starGraph_endMonoid _ (starGenE_mem_starTZero _)⟩
  | 3 => ⟨starGenZ n (by omega), starGenZ_mem_endMonoid _⟩

@[simp, grind =] theorem starEndGen_zero (n : ℕ) (hn : 4 ≤ n) :
    starEndGen n hn 0 = ⟨starGenA n (by omega),
      starTZero_le_starGraph_endMonoid _ (starGenA_mem_starTZero _)⟩ := rfl

@[simp, grind =] theorem starEndGen_one (n : ℕ) (hn : 4 ≤ n) :
    starEndGen n hn 1 = ⟨starGenB n (by omega),
      starTZero_le_starGraph_endMonoid _ (starGenB_mem_starTZero _)⟩ := rfl

@[simp, grind =] theorem starEndGen_two (n : ℕ) (hn : 4 ≤ n) :
    starEndGen n hn 2 = ⟨starGenE n (by omega),
      starTZero_le_starGraph_endMonoid _ (starGenE_mem_starTZero _)⟩ := rfl

@[simp, grind =] theorem starEndGen_three (n : ℕ) (hn : 4 ≤ n) :
    starEndGen n hn 3 = ⟨starGenZ n (by omega), starGenZ_mem_endMonoid _⟩ := rfl

/-- Generating family `(a₀, b₀, e₀, z, z₀)` of `(starGraph ⟨0, _⟩).strongWeakEndMonoid`
for `4 ≤ n`. -/
def starSWEndGen (n : ℕ) (hn : 4 ≤ n) :
    Fin 5 → (starGraph (⟨0, by omega⟩ : Fin n)).strongWeakEndMonoid
  | 0 => ⟨starGenA n (by omega), starGraph_endMonoid_le_strongWeakEndMonoid _
            (starTZero_le_starGraph_endMonoid _ (starGenA_mem_starTZero _))⟩
  | 1 => ⟨starGenB n (by omega), starGraph_endMonoid_le_strongWeakEndMonoid _
            (starTZero_le_starGraph_endMonoid _ (starGenB_mem_starTZero _))⟩
  | 2 => ⟨starGenE n (by omega), starGraph_endMonoid_le_strongWeakEndMonoid _
            (starTZero_le_starGraph_endMonoid _ (starGenE_mem_starTZero _))⟩
  | 3 => ⟨starGenZ n (by omega), starGraph_endMonoid_le_strongWeakEndMonoid _
            (starGenZ_mem_endMonoid _)⟩
  | 4 => ⟨starGenZ0 n (by omega), starGenZ0_mem_strongWeakEndMonoid _⟩

@[simp, grind =] theorem starSWEndGen_zero (n : ℕ) (hn : 4 ≤ n) :
    starSWEndGen n hn 0 = ⟨starGenA n (by omega), starGraph_endMonoid_le_strongWeakEndMonoid _
      (starTZero_le_starGraph_endMonoid _ (starGenA_mem_starTZero _))⟩ := rfl

@[simp, grind =] theorem starSWEndGen_one (n : ℕ) (hn : 4 ≤ n) :
    starSWEndGen n hn 1 = ⟨starGenB n (by omega), starGraph_endMonoid_le_strongWeakEndMonoid _
      (starTZero_le_starGraph_endMonoid _ (starGenB_mem_starTZero _))⟩ := rfl

@[simp, grind =] theorem starSWEndGen_two (n : ℕ) (hn : 4 ≤ n) :
    starSWEndGen n hn 2 = ⟨starGenE n (by omega), starGraph_endMonoid_le_strongWeakEndMonoid _
      (starTZero_le_starGraph_endMonoid _ (starGenE_mem_starTZero _))⟩ := rfl

@[simp, grind =] theorem starSWEndGen_three (n : ℕ) (hn : 4 ≤ n) :
    starSWEndGen n hn 3 = ⟨starGenZ n (by omega), starGraph_endMonoid_le_strongWeakEndMonoid _
      (starGenZ_mem_endMonoid _)⟩ := rfl

@[simp, grind =] theorem starSWEndGen_four (n : ℕ) (hn : 4 ≤ n) :
    starSWEndGen n hn 4 = ⟨starGenZ0 n (by omega), starGenZ0_mem_strongWeakEndMonoid _⟩ := rfl

/-- Alphabet embedding `Fin 3 → Fin 4` (`0 ↦ 0, 1 ↦ 1, 2 ↦ 2`). -/
def starEmb34 : Fin 3 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 2

/-- Alphabet embedding `Fin 4 → Fin 5` (`0 ↦ 0, 1 ↦ 1, 2 ↦ 2, 3 ↦ 3`). -/
def starEmb45 : Fin 4 → Fin 5
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3

/-- Alphabet embedding `Fin 3 → Fin 5` (`0 ↦ 0, 1 ↦ 1, 2 ↦ 2`). -/
def starEmb35 : Fin 3 → Fin 5
  | 0 => 0
  | 1 => 1
  | 2 => 2

theorem starEmb45_comp_starEmb34 : starEmb45 ∘ starEmb34 = starEmb35 := by
  funext i; fin_cases i <;> rfl

theorem map_starEmb45_map_starEmb34 (u : FreeMonoid (Fin 3)) :
    FreeMonoid.map starEmb45 (FreeMonoid.map starEmb34 u) = FreeMonoid.map starEmb35 u := by
  rw [FreeMonoid.map_map, starEmb45_comp_starEmb34]

end GeneratorFamilies

/-! ### 2. Fundamental Word Identity `(e₀ b₀)^{n - 3} e₀ = z²` (`4 ≤ n`) -/

section WordIdentity

private lemma starGenE_mul_starGenB_apply_one {n : ℕ} (hn : 4 ≤ n) :
    (starGenE n (by omega) * starGenB n (by omega)).unop ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
  rw [endOp_mul_apply, starGenE_apply_one,
    starGenB_apply_of_pos_of_lt (by omega) (by dsimp only; omega) (by dsimp only; omega)]

private lemma starGenE_mul_starGenB_apply_two {n : ℕ} (hn : 4 ≤ n) :
    (starGenE n (by omega) * starGenB n (by omega)).unop ⟨2, by omega⟩ = ⟨2, by omega⟩ := by
  rw [endOp_mul_apply, starGenE_apply_two,
    starGenB_apply_of_pos_of_lt (by omega) (by dsimp only; omega) (by dsimp only; omega)]

private lemma starGenE_mul_starGenB_pow_mem_one_two {n : ℕ} (hn : 4 ≤ n) (r : ℕ) {x : Fin n}
    (hx : x = ⟨1, by omega⟩ ∨ x = ⟨2, by omega⟩) :
    ((starGenE n (by omega) * starGenB n (by omega)) ^ r).unop x = ⟨1, by omega⟩ ∨
      ((starGenE n (by omega) * starGenB n (by omega)) ^ r).unop x = ⟨2, by omega⟩ := by
  induction r generalizing x with
  | zero => exact hx
  | succ r ih =>
    rw [pow_succ', endOp_mul_apply]
    rcases hx with rfl | rfl
    · rw [starGenE_mul_starGenB_apply_one hn]; exact ih (Or.inr rfl)
    · rw [starGenE_mul_starGenB_apply_two hn]; exact ih (Or.inr rfl)

private lemma starGenE_mul_starGenB_pow_of_three_le {n : ℕ} (hn : 4 ≤ n) (r : ℕ) {y : Fin n}
    (hy3 : 3 ≤ y.1) (hyr : n - y.1 ≤ r) :
    ((starGenE n (by omega) * starGenB n (by omega)) ^ r).unop y = ⟨1, by omega⟩ ∨
      ((starGenE n (by omega) * starGenB n (by omega)) ^ r).unop y = ⟨2, by omega⟩ := by
  induction r generalizing y with
  | zero => omega
  | succ r ih =>
    rw [pow_succ', endOp_mul_apply]
    by_cases hlast : y.1 = n - 1
    · have hy_eq : y = ⟨n - 1, by omega⟩ := Fin.ext hlast
      have hstep : (starGenE n (by omega) * starGenB n (by omega)).unop ⟨n - 1, by omega⟩ =
          ⟨1, by omega⟩ := by
        rw [endOp_mul_apply, starGenE_apply_of_three_le (by omega) (by dsimp only; omega),
          starGenB_apply_last]
      rw [hy_eq, hstep]
      exact starGenE_mul_starGenB_pow_mem_one_two hn r (Or.inl rfl)
    · have hstep : (starGenE n (by omega) * starGenB n (by omega)).unop y =
          ⟨y.1 + 1, by omega⟩ := by
        rw [endOp_mul_apply, starGenE_apply_of_three_le (by omega) hy3,
          starGenB_apply_of_pos_of_lt (by omega) (by omega) (by omega)]
      rw [hstep]
      exact ih (by dsimp only; omega) (by dsimp only; omega)

/-- For `4 ≤ n`, `(e₀ * b₀) ^ (n - 3) * e₀ = z ^ 2` in `(Function.End (Fin n))ᵐᵒᵖ`. -/
theorem starGenE_mul_starGenB_pow_mul_starGenE {n : ℕ} (hn : 4 ≤ n) :
    (starGenE n (by omega) * starGenB n (by omega)) ^ (n - 3) * starGenE n (by omega) =
      starGenZ n (by omega) ^ 2 := by
  refine endOp_ext fun x ↦ ?_
  rw [endOp_mul_apply, sq, endOp_mul_apply]
  by_cases hx0 : x = ⟨0, by omega⟩
  · subst hx0
    have hpow0 : ((starGenE n (by omega) * starGenB n (by omega)) ^ (n - 3)).unop
        ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      have hmem : (starGenE n (by omega) * starGenB n (by omega)) ^ (n - 3) ∈
          starTZero n (by omega) :=
        (starTZero n (by omega)).pow_mem
          ((starTZero n (by omega)).mul_mem (starGenE_mem_starTZero _) (starGenB_mem_starTZero _)) _
      exact hmem.1
    rw [hpow0, starGenE_apply_zero, starGenZ_apply_zero,
      starGenZ_apply_of_ne (by omega) (by simp)]
  · rw [starGenZ_apply_of_ne (by omega) hx0, starGenZ_apply_zero]
    have hx_pos : 1 ≤ x.1 := Nat.pos_of_ne_zero fun h ↦ hx0 (Fin.ext h)
    have h12 : ((starGenE n (by omega) * starGenB n (by omega)) ^ (n - 3)).unop x = ⟨1, by omega⟩ ∨
        ((starGenE n (by omega) * starGenB n (by omega)) ^ (n - 3)).unop x = ⟨2, by omega⟩ := by
      by_cases hx1 : x.1 = 1
      · exact starGenE_mul_starGenB_pow_mem_one_two hn (n - 3) (Or.inl (Fin.ext hx1))
      · by_cases hx2 : x.1 = 2
        · exact starGenE_mul_starGenB_pow_mem_one_two hn (n - 3) (Or.inr (Fin.ext hx2))
        · exact starGenE_mul_starGenB_pow_of_three_le hn (n - 3) (by omega) (by omega)
    rcases h12 with h1 | h2
    · rw [h1, starGenE_apply_one]
    · rw [h2, starGenE_apply_two]

end WordIdentity

/-! ### 3. Presentation of `End S_n` for `4 ≤ n` (Theorem 3.1) -/

section EndPresentation

/-- Defining relations for `(starGraph ⟨0, _⟩).endMonoid` on `{a₀, b₀, e₀, z}` (`4 ≤ n`)
extending a relation set `R` for `starTZero` (Theorem 3.1). -/
def starEndRel (n : ℕ) (R : FreeMonoid (Fin 3) → FreeMonoid (Fin 3) → Prop) :
    FreeMonoid (Fin 4) → FreeMonoid (Fin 4) → Prop :=
  fun u v ↦
    (∃ u₀ v₀, R u₀ v₀ ∧ u = FreeMonoid.map starEmb34 u₀ ∧ v = FreeMonoid.map starEmb34 v₀) ∨
    (u = FreeMonoid.of 0 * FreeMonoid.of 3 ∧ v = FreeMonoid.of 3) ∨
    (u = FreeMonoid.of 1 * FreeMonoid.of 3 ∧ v = FreeMonoid.of 3) ∨
    (u = FreeMonoid.of 2 * FreeMonoid.of 3 ∧ v = FreeMonoid.of 3) ∨
    (u = FreeMonoid.of 3 ^ 2 ∧
      v = (FreeMonoid.of 2 * FreeMonoid.of 1) ^ (n - 3) * FreeMonoid.of 2)

private lemma conGen_map_of_rel_lift {ι κ : Type*} (f : ι → κ)
    {R : FreeMonoid ι → FreeMonoid ι → Prop} {S : FreeMonoid κ → FreeMonoid κ → Prop}
    (hRS : ∀ u v, R u v → conGen S (FreeMonoid.map f u) (FreeMonoid.map f v))
    {u v : FreeMonoid ι} (huv : conGen R u v) :
    conGen S (FreeMonoid.map f u) (FreeMonoid.map f v) := by
  rw [← PresentedMonoid.mk_eq_mk_iff] at huv ⊢
  have hmap_lift : ∀ (g : ι → PresentedMonoid S)
      (hg : ∀ a b, R a b → FreeMonoid.lift g a = FreeMonoid.lift g b)
      (w : FreeMonoid ι),
      PresentedMonoid.lift g hg (PresentedMonoid.mk R w) = FreeMonoid.lift g w := by
    intro g hg w
    induction w using FreeMonoid.inductionOn' with
    | one => simp
    | of_mul x xs ih =>
      rw [map_mul, map_mul, ih, map_mul, FreeMonoid.lift_eval_of]; rfl
  let g : ι → PresentedMonoid S := fun i ↦ PresentedMonoid.of S (f i)
  have hlift_eq_mk : ∀ w : FreeMonoid ι,
      FreeMonoid.lift g w = PresentedMonoid.mk S (FreeMonoid.map f w) := by
    intro w
    induction w using FreeMonoid.inductionOn' with
    | one => simp
    | of_mul x xs ih =>
      rw [map_mul, FreeMonoid.lift_eval_of, ih, map_mul, map_mul]; rfl
  have hg : ∀ a b, R a b → FreeMonoid.lift g a = FreeMonoid.lift g b := by
    intro a b hab
    rw [hlift_eq_mk a, hlift_eq_mk b]
    exact PresentedMonoid.mk_eq_mk_iff.mpr (hRS a b hab)
  rw [← hlift_eq_mk u, ← hlift_eq_mk v, ← hmap_lift g hg u, ← hmap_lift g hg v, huv]

private lemma lift_starEndGen_map_emb34 {n : ℕ} (hn : 4 ≤ n) (u : FreeMonoid (Fin 3)) :
    (FreeMonoid.lift (starEndGen n hn) (FreeMonoid.map starEmb34 u) :
      (Function.End (Fin n))ᵐᵒᵖ) =
      (FreeMonoid.lift (starTZeroGen n (by omega)) u : (Function.End (Fin n))ᵐᵒᵖ) := by
  induction u using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul x xs ih =>
    rw [map_mul, map_mul, Submonoid.coe_mul, map_mul, Submonoid.coe_mul, ih]
    fin_cases x <;> rfl

private lemma starEndRel_holds {n : ℕ} (hn : 4 ≤ n)
    {R : FreeMonoid (Fin 3) → FreeMonoid (Fin 3) → Prop}
    (hR : Monoid.IsPresentation (starTZeroGen n (by omega)) R)
    {u v : FreeMonoid (Fin 4)} (huv : starEndRel n R u v) :
    FreeMonoid.lift (starEndGen n hn) u = FreeMonoid.lift (starEndGen n hn) v := by
  rcases huv with ⟨u₀, v₀, hRuv, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine Subtype.ext ?_
    rw [lift_starEndGen_map_emb34, lift_starEndGen_map_emb34]
    exact congrArg Subtype.val (hR.rel_eq hRuv)
  · refine Subtype.ext (endOp_ext fun x ↦ ?_)
    simp only [map_mul, FreeMonoid.lift_eval_of, Submonoid.coe_mul, starEndGen_zero,
      starEndGen_three, endOp_mul_apply]
    by_cases hx : x = ⟨0, by omega⟩
    · subst hx; rw [starGenA_apply_zero]
    · have hne : (starGenA n (by omega)).unop x ≠ ⟨0, by omega⟩ :=
        (starGenA_mem_starTZero (by omega)).2 x hx
      rw [starGenZ_apply_of_ne (by omega) hne, starGenZ_apply_of_ne (by omega) hx]
  · refine Subtype.ext (endOp_ext fun x ↦ ?_)
    simp only [map_mul, FreeMonoid.lift_eval_of, Submonoid.coe_mul, starEndGen_one,
      starEndGen_three, endOp_mul_apply]
    by_cases hx : x = ⟨0, by omega⟩
    · subst hx; rw [starGenB_apply_zero]
    · have hne : (starGenB n (by omega)).unop x ≠ ⟨0, by omega⟩ :=
        (starGenB_mem_starTZero (by omega)).2 x hx
      rw [starGenZ_apply_of_ne (by omega) hne, starGenZ_apply_of_ne (by omega) hx]
  · refine Subtype.ext (endOp_ext fun x ↦ ?_)
    simp only [map_mul, FreeMonoid.lift_eval_of, Submonoid.coe_mul, starEndGen_two,
      starEndGen_three, endOp_mul_apply]
    by_cases hx : x = ⟨0, by omega⟩
    · subst hx; rw [starGenE_apply_zero]
    · have hne : (starGenE n (by omega)).unop x ≠ ⟨0, by omega⟩ :=
        (starGenE_mem_starTZero (by omega)).2 x hx
      rw [starGenZ_apply_of_ne (by omega) hne, starGenZ_apply_of_ne (by omega) hx]
  · refine Subtype.ext ?_
    simp only [map_pow, map_mul, FreeMonoid.lift_eval_of, SubmonoidClass.coe_pow,
      Submonoid.coe_mul, starEndGen_three, starEndGen_two, starEndGen_one]
    exact (starGenE_mul_starGenB_pow_mul_starGenE hn).symm

private lemma conGen_starEndRel_map_mul_z {n : ℕ}
    (R : FreeMonoid (Fin 3) → FreeMonoid (Fin 3) → Prop) (u : FreeMonoid (Fin 3)) :
    conGen (starEndRel n R) (FreeMonoid.map starEmb34 u * FreeMonoid.of 3) (FreeMonoid.of 3) := by
  rw [← PresentedMonoid.mk_eq_mk_iff]
  induction u using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul x xs ih =>
    rw [(FreeMonoid.map starEmb34).map_mul, mul_assoc,
      (PresentedMonoid.mk (starEndRel n R)).map_mul, ih,
      ← (PresentedMonoid.mk (starEndRel n R)).map_mul]
    apply PresentedMonoid.mk_eq_mk_of_rel
    fin_cases x
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

private lemma conGen_starEndRel_z_cube {n : ℕ}
    (R : FreeMonoid (Fin 3) → FreeMonoid (Fin 3) → Prop) :
    conGen (starEndRel n R) (FreeMonoid.of 3 ^ 3) (FreeMonoid.of 3) := by
  rw [← PresentedMonoid.mk_eq_mk_iff]
  have hrel : PresentedMonoid.mk (starEndRel n R) (FreeMonoid.of 3 ^ 2) =
      PresentedMonoid.mk (starEndRel n R)
        (FreeMonoid.map starEmb34
          ((FreeMonoid.of 2 * FreeMonoid.of 1) ^ (n - 3) * FreeMonoid.of 2)) := by
    apply PresentedMonoid.mk_eq_mk_of_rel
    right; right; right; right; refine ⟨rfl, ?_⟩
    simp [starEmb34]
  rw [pow_succ, (PresentedMonoid.mk (starEndRel n R)).map_mul, hrel,
    ← (PresentedMonoid.mk (starEndRel n R)).map_mul]
  exact PresentedMonoid.mk_eq_mk_iff.mpr (conGen_starEndRel_map_mul_z R _)

private lemma starEndRel_normalForm {n : ℕ}
    (R : FreeMonoid (Fin 3) → FreeMonoid (Fin 3) → Prop) (w : FreeMonoid (Fin 4)) :
    ∃ u : FreeMonoid (Fin 3),
      conGen (starEndRel n R) w (FreeMonoid.map starEmb34 u) ∨
      conGen (starEndRel n R) w (FreeMonoid.of 3 * FreeMonoid.map starEmb34 u) := by
  let W : Set (FreeMonoid (Fin 4)) :=
    {v | ∃ u : FreeMonoid (Fin 3),
      v = FreeMonoid.map starEmb34 u ∨ v = FreeMonoid.of 3 * FreeMonoid.map starEmb34 u}
  have h1 : (1 : FreeMonoid (Fin 4)) ∈ W := ⟨1, Or.inl (map_one _).symm⟩
  have hmul : ∀ v ∈ W, ∀ x : Fin 4, ∃ v' ∈ W, conGen (starEndRel n R) (v * FreeMonoid.of x) v' := by
    rintro v ⟨u, hu⟩ x
    have hx_cases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by fin_cases x <;> simp
    rcases hu with rfl | rfl
    · rcases hx_cases with rfl | rfl | rfl | rfl
      · exact ⟨FreeMonoid.map starEmb34 (u * FreeMonoid.of 0),
          ⟨u * FreeMonoid.of 0, Or.inl rfl⟩,
          PresentedMonoid.mk_eq_mk_iff.mp (by rw [map_mul, map_mul]; rfl)⟩
      · exact ⟨FreeMonoid.map starEmb34 (u * FreeMonoid.of 1),
          ⟨u * FreeMonoid.of 1, Or.inl rfl⟩,
          PresentedMonoid.mk_eq_mk_iff.mp (by rw [map_mul, map_mul]; rfl)⟩
      · exact ⟨FreeMonoid.map starEmb34 (u * FreeMonoid.of 2),
          ⟨u * FreeMonoid.of 2, Or.inl rfl⟩,
          PresentedMonoid.mk_eq_mk_iff.mp (by rw [map_mul, map_mul]; rfl)⟩
      · refine ⟨FreeMonoid.of 3 * FreeMonoid.map starEmb34 1, ⟨1, Or.inr rfl⟩, ?_⟩
        rw [map_one, mul_one]
        exact conGen_starEndRel_map_mul_z R u
    · rcases hx_cases with rfl | rfl | rfl | rfl
      · exact ⟨FreeMonoid.of 3 * FreeMonoid.map starEmb34 (u * FreeMonoid.of 0),
          ⟨u * FreeMonoid.of 0, Or.inr rfl⟩,
          PresentedMonoid.mk_eq_mk_iff.mp
            (by rw [(FreeMonoid.map starEmb34).map_mul, ← mul_assoc,
              (PresentedMonoid.mk (starEndRel n R)).map_mul]; rfl)⟩
      · exact ⟨FreeMonoid.of 3 * FreeMonoid.map starEmb34 (u * FreeMonoid.of 1),
          ⟨u * FreeMonoid.of 1, Or.inr rfl⟩,
          PresentedMonoid.mk_eq_mk_iff.mp
            (by rw [(FreeMonoid.map starEmb34).map_mul, ← mul_assoc,
              (PresentedMonoid.mk (starEndRel n R)).map_mul]; rfl)⟩
      · exact ⟨FreeMonoid.of 3 * FreeMonoid.map starEmb34 (u * FreeMonoid.of 2),
          ⟨u * FreeMonoid.of 2, Or.inr rfl⟩,
          PresentedMonoid.mk_eq_mk_iff.mp
            (by rw [(FreeMonoid.map starEmb34).map_mul, ← mul_assoc,
              (PresentedMonoid.mk (starEndRel n R)).map_mul]; rfl)⟩
      · let u_rel : FreeMonoid (Fin 3) :=
          (FreeMonoid.of 2 * FreeMonoid.of 1) ^ (n - 3) * FreeMonoid.of 2
        refine ⟨FreeMonoid.map starEmb34 u_rel, ⟨u_rel, Or.inl rfl⟩, ?_⟩
        rw [← PresentedMonoid.mk_eq_mk_iff, mul_assoc,
          (PresentedMonoid.mk (starEndRel n R)).map_mul,
          PresentedMonoid.mk_eq_mk_iff.mpr (conGen_starEndRel_map_mul_z R u),
          ← (PresentedMonoid.mk (starEndRel n R)).map_mul, ← sq]
        apply PresentedMonoid.mk_eq_mk_of_rel
        right; right; right; right; refine ⟨rfl, ?_⟩
        simp [u_rel, starEmb34]
  obtain ⟨v', ⟨u, hu⟩, hcon⟩ := Monoid.forall_exists_mem_conGen_of_one_mem_of_mul h1 hmul w
  exact ⟨u, hu.elim (fun h ↦ Or.inl (h ▸ hcon)) (fun h ↦ Or.inr (h ▸ hcon))⟩

/-- **Theorem 3.1**: for `4 ≤ n`, if `⟨a₀, b₀, e₀ | R⟩` is a presentation
of `starTZero n _`, then `⟨a₀, b₀, e₀, z | R, a₀z = b₀z = e₀z = z, z² = (e₀b₀)^{n-3}e₀⟩` is a
presentation of `(starGraph ⟨0, _⟩).endMonoid`. -/
theorem isPresentation_starGraph_endMonoid {n : ℕ} (hn : 4 ≤ n)
    {R : FreeMonoid (Fin 3) → FreeMonoid (Fin 3) → Prop}
    (hR : Monoid.IsPresentation (starTZeroGen n (by omega)) R) :
    Monoid.IsPresentation (starEndGen n hn) (starEndRel n R) := by
  have hn3 : 3 ≤ n := by omega
  let v0 : Fin n := ⟨0, by omega⟩
  let S_gens : Set (Function.End (Fin n))ᵐᵒᵖ :=
    {starGenA n hn3, starGenB n hn3, starGenE n hn3, starGenZ n hn3}
  have hgen : Submonoid.closure (Set.range (starEndGen n hn)) = ⊤ := by
    rw [Submonoid.eq_top_iff']; intro α
    let a : (Function.End (Fin n))ᵐᵒᵖ := α.1
    have hmem : a ∈ Submonoid.closure S_gens := by
      rw [closure_starGraph_endMonoid_gens hn3]; exact α.2
    have hcl_le : Submonoid.closure S_gens ≤ (starGraph v0).endMonoid := by
      rw [closure_starGraph_endMonoid_gens hn3]
    have hrec : ∀ x (hx : x ∈ Submonoid.closure S_gens),
        (⟨x, hcl_le hx⟩ : (starGraph v0).endMonoid) ∈
          Submonoid.closure (Set.range (starEndGen n hn)) := by
      intro x hx
      induction hx using Submonoid.closure_induction with
      | mem y hy =>
        rcases hy with rfl | rfl | rfl | rfl
        · exact Submonoid.subset_closure ⟨0, rfl⟩
        · exact Submonoid.subset_closure ⟨1, rfl⟩
        · exact Submonoid.subset_closure ⟨2, rfl⟩
        · exact Submonoid.subset_closure ⟨3, rfl⟩
      | one => exact Submonoid.one_mem _
      | mul u v hu hv ihu ihv => exact Submonoid.mul_mem _ ihu ihv
    exact hrec a hmem
  rw [Monoid.isPresentation_iff_of_closure_eq_top hgen]
  refine ⟨fun u v huv ↦ starEndRel_holds hn hR huv, fun w₁ w₂ hw ↦ ?_⟩
  have hlift_R : ∀ u₀ v₀, conGen R u₀ v₀ →
      conGen (starEndRel n R) (FreeMonoid.map starEmb34 u₀) (FreeMonoid.map starEmb34 v₀) :=
    fun _ _ h ↦ conGen_map_of_rel_lift starEmb34
      (fun a b hab ↦ PresentedMonoid.mk_eq_mk_iff.mp
        (PresentedMonoid.mk_eq_mk_of_rel (Or.inl ⟨a, b, hab, rfl, rfl⟩))) h
  have hlift_con : ∀ a b, conGen (starEndRel n R) a b →
      FreeMonoid.lift (starEndGen n hn) a = FreeMonoid.lift (starEndGen n hn) b := by
    intro a b hab
    let φ := PresentedMonoid.lift (starEndGen n hn) (fun u v huv ↦ starEndRel_holds hn hR huv)
    exact congrArg φ (PresentedMonoid.mk_eq_mk_iff.mpr hab)
  obtain ⟨u₁, hnf₁⟩ := starEndRel_normalForm R w₁
  obtain ⟨u₂, hnf₂⟩ := starEndRel_normalForm R w₂
  rcases hnf₁ with h1 | h1 <;> rcases hnf₂ with h2 | h2
  · have heq : FreeMonoid.lift (starEndGen n hn) (FreeMonoid.map starEmb34 u₁) =
        FreeMonoid.lift (starEndGen n hn) (FreeMonoid.map starEmb34 u₂) := by
      rw [← hlift_con _ _ h1, ← hlift_con _ _ h2, hw]
    have heqT : FreeMonoid.lift (starTZeroGen n hn3) u₁ =
        FreeMonoid.lift (starTZeroGen n hn3) u₂ := by
      refine Subtype.ext ?_
      rw [← lift_starEndGen_map_emb34 hn, ← lift_starEndGen_map_emb34 hn]
      exact congrArg Subtype.val heq
    rw [← PresentedMonoid.mk_eq_mk_iff] at h1 h2 ⊢
    rw [h1, h2, PresentedMonoid.mk_eq_mk_iff.mpr (hlift_R u₁ u₂ (hR.lift_eq_iff.mp heqT))]
  · exfalso
    have heq : FreeMonoid.lift (starEndGen n hn) (FreeMonoid.map starEmb34 u₁) =
        FreeMonoid.lift (starEndGen n hn) (FreeMonoid.of 3 * FreeMonoid.map starEmb34 u₂) := by
      rw [← hlift_con _ _ h1, ← hlift_con _ _ h2, hw]
    have h0 := congrArg (fun γ : (starGraph (⟨0, by omega⟩ : Fin n)).endMonoid ↦
      γ.1.unop ⟨0, by omega⟩) heq
    simp only [map_mul, FreeMonoid.lift_eval_of, starEndGen_three, Submonoid.coe_mul,
      endOp_mul_apply, lift_starEndGen_map_emb34, starGenZ_apply_zero] at h0
    have hlhs : (FreeMonoid.lift (starTZeroGen n (by omega)) u₁).1.unop ⟨0, by omega⟩ =
        ⟨0, by omega⟩ := (FreeMonoid.lift (starTZeroGen n (by omega)) u₁).2.1
    have hrhs : (FreeMonoid.lift (starTZeroGen n (by omega)) u₂).1.unop ⟨1, by omega⟩ ≠
        ⟨0, by omega⟩ :=
      (FreeMonoid.lift (starTZeroGen n (by omega)) u₂).2.2 ⟨1, by omega⟩ (by simp)
    exact hrhs (h0.symm.trans hlhs)
  · exfalso
    have heq : FreeMonoid.lift (starEndGen n hn) (FreeMonoid.of 3 * FreeMonoid.map starEmb34 u₁) =
        FreeMonoid.lift (starEndGen n hn) (FreeMonoid.map starEmb34 u₂) := by
      rw [← hlift_con _ _ h1, ← hlift_con _ _ h2, hw]
    have h0 := congrArg (fun γ : (starGraph (⟨0, by omega⟩ : Fin n)).endMonoid ↦
      γ.1.unop ⟨0, by omega⟩) heq
    simp only [map_mul, FreeMonoid.lift_eval_of, starEndGen_three, Submonoid.coe_mul,
      endOp_mul_apply, lift_starEndGen_map_emb34, starGenZ_apply_zero] at h0
    have hrhs : (FreeMonoid.lift (starTZeroGen n (by omega)) u₂).1.unop ⟨0, by omega⟩ =
        ⟨0, by omega⟩ := (FreeMonoid.lift (starTZeroGen n (by omega)) u₂).2.1
    have hlhs : (FreeMonoid.lift (starTZeroGen n (by omega)) u₁).1.unop ⟨1, by omega⟩ ≠
        ⟨0, by omega⟩ :=
      (FreeMonoid.lift (starTZeroGen n (by omega)) u₁).2.2 ⟨1, by omega⟩ (by simp)
    exact hlhs (h0.trans hrhs)
  · have heq : FreeMonoid.lift (starEndGen n hn) (FreeMonoid.of 3 * FreeMonoid.map starEmb34 u₁) =
        FreeMonoid.lift (starEndGen n hn) (FreeMonoid.of 3 * FreeMonoid.map starEmb34 u₂) := by
      rw [← hlift_con _ _ h1, ← hlift_con _ _ h2, hw]
    let u_rel : FreeMonoid (Fin 3) :=
      (FreeMonoid.of 2 * FreeMonoid.of 1) ^ (n - 3) * FreeMonoid.of 2
    have hmap_rel : FreeMonoid.map starEmb34 u_rel =
        (FreeMonoid.of 2 * FreeMonoid.of 1) ^ (n - 3) * FreeMonoid.of 2 := by
      simp [u_rel, starEmb34]
    have hsq_rel : PresentedMonoid.mk (starEndRel n R) (FreeMonoid.of 3 ^ 2) =
        PresentedMonoid.mk (starEndRel n R) (FreeMonoid.map starEmb34 u_rel) := by
      rw [hmap_rel]
      exact PresentedMonoid.mk_eq_mk_of_rel (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    have heqT : FreeMonoid.lift (starTZeroGen n (by omega)) (u_rel * u₁) =
        FreeMonoid.lift (starTZeroGen n (by omega)) (u_rel * u₂) := by
      have hmulz := congrArg (fun γ ↦ FreeMonoid.lift (starEndGen n hn) (FreeMonoid.of 3) * γ) heq
      simp only [map_mul, ← mul_assoc, ← sq] at hmulz
      have hsq_eval : FreeMonoid.lift (starEndGen n hn) (FreeMonoid.of 3) ^ 2 =
          FreeMonoid.lift (starEndGen n hn) (FreeMonoid.map starEmb34 u_rel) := by
        rw [← map_pow, hmap_rel]
        exact starEndRel_holds hn hR (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      rw [hsq_eval] at hmulz
      refine Subtype.ext ?_
      have h1' := congrArg Subtype.val hmulz
      simpa only [map_mul, Submonoid.coe_mul, lift_starEndGen_map_emb34] using h1'
    have hconT : PresentedMonoid.mk (starEndRel n R)
        (FreeMonoid.map starEmb34 u_rel * FreeMonoid.map starEmb34 u₁) =
        PresentedMonoid.mk (starEndRel n R)
          (FreeMonoid.map starEmb34 u_rel * FreeMonoid.map starEmb34 u₂) := by
      rw [← map_mul, ← map_mul]
      exact PresentedMonoid.mk_eq_mk_iff.mpr (hlift_R _ _ (hR.lift_eq_iff.mp heqT))
    have hcon_sq : PresentedMonoid.mk (starEndRel n R)
        (FreeMonoid.of 3 ^ 2 * FreeMonoid.map starEmb34 u₁) =
        PresentedMonoid.mk (starEndRel n R)
          (FreeMonoid.of 3 ^ 2 * FreeMonoid.map starEmb34 u₂) := by
      rw [map_mul, hsq_rel, ← map_mul, hconT, map_mul, ← hsq_rel, ← map_mul]
    have hcon_cube : PresentedMonoid.mk (starEndRel n R)
        (FreeMonoid.of 3 ^ 3 * FreeMonoid.map starEmb34 u₁) =
        PresentedMonoid.mk (starEndRel n R)
          (FreeMonoid.of 3 ^ 3 * FreeMonoid.map starEmb34 u₂) := by
      rw [pow_succ', mul_assoc, mul_assoc, map_mul, hcon_sq, ← map_mul]
    rw [← PresentedMonoid.mk_eq_mk_iff] at h1 h2 ⊢
    have hcube : PresentedMonoid.mk (starEndRel n R) (FreeMonoid.of 3 ^ 3) =
        PresentedMonoid.mk (starEndRel n R) (FreeMonoid.of 3) :=
      PresentedMonoid.mk_eq_mk_iff.mpr (conGen_starEndRel_z_cube R)
    rw [h1, h2, map_mul, ← hcube, ← map_mul, hcon_cube, map_mul, hcube, ← map_mul]

end EndPresentation

/-! ### 4. Presentation of `swEnd S_n` for `4 ≤ n` (Theorem 3.2) -/

section StrongWeakEndPresentation

/-- Defining relations for `(starGraph ⟨0, _⟩).strongWeakEndMonoid` on `{a₀, b₀, e₀, z, z₀}`
(`4 ≤ n`) extending a relation set `Q` for `(starGraph ⟨0, _⟩).endMonoid` (Theorem 3.2). -/
def starSWEndRel (Q : FreeMonoid (Fin 4) → FreeMonoid (Fin 4) → Prop) :
    FreeMonoid (Fin 5) → FreeMonoid (Fin 5) → Prop :=
  fun u v ↦
    (∃ u₀ v₀, Q u₀ v₀ ∧ u = FreeMonoid.map starEmb45 u₀ ∧ v = FreeMonoid.map starEmb45 v₀) ∨
    (u = FreeMonoid.of 0 * FreeMonoid.of 4 ∧ v = FreeMonoid.of 4) ∨
    (u = FreeMonoid.of 1 * FreeMonoid.of 4 ∧ v = FreeMonoid.of 4) ∨
    (u = FreeMonoid.of 2 * FreeMonoid.of 4 ∧ v = FreeMonoid.of 4) ∨
    (u = FreeMonoid.of 3 * FreeMonoid.of 4 ∧ v = FreeMonoid.of 4) ∨
    (u = FreeMonoid.of 4 ^ 2 ∧ v = FreeMonoid.of 4) ∨
    (u = FreeMonoid.of 4 * FreeMonoid.of 0 ∧ v = FreeMonoid.of 4) ∨
    (u = FreeMonoid.of 4 * FreeMonoid.of 1 ∧ v = FreeMonoid.of 4) ∨
    (u = FreeMonoid.of 4 * FreeMonoid.of 2 ∧ v = FreeMonoid.of 4)

private lemma lift_starSWEndGen_map_emb45 {n : ℕ} (hn : 4 ≤ n) (u : FreeMonoid (Fin 4)) :
    (FreeMonoid.lift (starSWEndGen n hn) (FreeMonoid.map starEmb45 u) :
      (Function.End (Fin n))ᵐᵒᵖ) =
      (FreeMonoid.lift (starEndGen n hn) u : (Function.End (Fin n))ᵐᵒᵖ) := by
  induction u using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul x xs ih =>
    rw [map_mul, map_mul, Submonoid.coe_mul, map_mul, Submonoid.coe_mul, ih]
    fin_cases x <;> rfl

private lemma lift_starSWEndGen_map_emb35 {n : ℕ} (hn : 4 ≤ n) (u : FreeMonoid (Fin 3)) :
    (FreeMonoid.lift (starSWEndGen n hn) (FreeMonoid.map starEmb35 u) :
      (Function.End (Fin n))ᵐᵒᵖ) =
      (FreeMonoid.lift (starTZeroGen n (by omega)) u : (Function.End (Fin n))ᵐᵒᵖ) := by
  rw [← map_starEmb45_map_starEmb34, lift_starSWEndGen_map_emb45, lift_starEndGen_map_emb34]

private lemma starSWEndRel_holds {n : ℕ} (hn : 4 ≤ n)
    {Q : FreeMonoid (Fin 4) → FreeMonoid (Fin 4) → Prop}
    (hQ : Monoid.IsPresentation (starEndGen n hn) Q)
    {u v : FreeMonoid (Fin 5)} (huv : starSWEndRel Q u v) :
    FreeMonoid.lift (starSWEndGen n hn) u = FreeMonoid.lift (starSWEndGen n hn) v := by
  rcases huv with ⟨u₀, v₀, hQuv, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine Subtype.ext ?_
    rw [lift_starSWEndGen_map_emb45, lift_starSWEndGen_map_emb45]
    exact congrArg Subtype.val (hQ.rel_eq hQuv)
  · refine Subtype.ext (endOp_ext fun _ ↦ rfl)
  · refine Subtype.ext (endOp_ext fun _ ↦ rfl)
  · refine Subtype.ext (endOp_ext fun _ ↦ rfl)
  · refine Subtype.ext (endOp_ext fun _ ↦ rfl)
  · refine Subtype.ext (endOp_ext fun _ ↦ rfl)
  · refine Subtype.ext (endOp_ext fun _ ↦ ?_)
    simp [starSWEndGen_four, starSWEndGen_zero, endOp_mul_apply]
  · refine Subtype.ext (endOp_ext fun _ ↦ ?_)
    simp [starSWEndGen_four, starSWEndGen_one, endOp_mul_apply]
  · refine Subtype.ext (endOp_ext fun _ ↦ ?_)
    simp [starSWEndGen_four, starSWEndGen_two, endOp_mul_apply]

private lemma conGen_starSWEndRel_map45_mul_z0
    (Q : FreeMonoid (Fin 4) → FreeMonoid (Fin 4) → Prop) (v : FreeMonoid (Fin 4)) :
    conGen (starSWEndRel Q) (FreeMonoid.map starEmb45 v * FreeMonoid.of 4) (FreeMonoid.of 4) := by
  rw [← PresentedMonoid.mk_eq_mk_iff]
  induction v using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul x xs ih =>
    rw [(FreeMonoid.map starEmb45).map_mul, mul_assoc,
      (PresentedMonoid.mk (starSWEndRel Q)).map_mul, ih,
      ← (PresentedMonoid.mk (starSWEndRel Q)).map_mul]
    apply PresentedMonoid.mk_eq_mk_of_rel
    fin_cases x
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))

private lemma conGen_starSWEndRel_z0_mul_map35
    (Q : FreeMonoid (Fin 4) → FreeMonoid (Fin 4) → Prop) (u : FreeMonoid (Fin 3)) :
    conGen (starSWEndRel Q) (FreeMonoid.of 4 * FreeMonoid.map starEmb35 u) (FreeMonoid.of 4) := by
  rw [← PresentedMonoid.mk_eq_mk_iff]
  induction u using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul x xs ih =>
    rw [(FreeMonoid.map starEmb35).map_mul, ← mul_assoc,
      (PresentedMonoid.mk (starSWEndRel Q)).map_mul]
    have hstep : PresentedMonoid.mk (starSWEndRel Q)
        (FreeMonoid.of 4 * FreeMonoid.map starEmb35 (FreeMonoid.of x)) =
        PresentedMonoid.mk (starSWEndRel Q) (FreeMonoid.of 4) := by
      apply PresentedMonoid.mk_eq_mk_of_rel
      fin_cases x
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))
    rw [hstep]; exact ih

private lemma starSWEndRel_normalForm {n : ℕ} (hn : 4 ≤ n)
    {Q : FreeMonoid (Fin 4) → FreeMonoid (Fin 4) → Prop}
    (hQ : Monoid.IsPresentation (starEndGen n hn) Q) (w : FreeMonoid (Fin 5)) :
    (∃ v : FreeMonoid (Fin 4), conGen (starSWEndRel Q) w (FreeMonoid.map starEmb45 v)) ∨
    conGen (starSWEndRel Q) w (FreeMonoid.of 4) ∨
    (∃ u : FreeMonoid (Fin 3),
      conGen (starSWEndRel Q) w
        (FreeMonoid.of 4 * FreeMonoid.of 3 * FreeMonoid.map starEmb35 u)) := by
  have hlift_Q : ∀ a b, conGen Q a b →
      conGen (starSWEndRel Q) (FreeMonoid.map starEmb45 a) (FreeMonoid.map starEmb45 b) :=
    fun _ _ h ↦ conGen_map_of_rel_lift starEmb45
      (fun a b hab ↦ PresentedMonoid.mk_eq_mk_iff.mp
        (PresentedMonoid.mk_eq_mk_of_rel (Or.inl ⟨a, b, hab, rfl, rfl⟩))) h
  let W : Set (FreeMonoid (Fin 5)) :=
    {y | (∃ v : FreeMonoid (Fin 4), y = FreeMonoid.map starEmb45 v) ∨
         y = FreeMonoid.of 4 ∨
         (∃ u : FreeMonoid (Fin 3),
           y = FreeMonoid.of 4 * FreeMonoid.of 3 * FreeMonoid.map starEmb35 u)}
  have h1 : (1 : FreeMonoid (Fin 5)) ∈ W := Or.inl ⟨1, (map_one _).symm⟩
  have hmul : ∀ y ∈ W, ∀ x : Fin 5, ∃ y' ∈ W, conGen (starSWEndRel Q) (y * FreeMonoid.of x) y' := by
    rintro y hy x
    have hx_cases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by fin_cases x <;> simp
    rcases hy with ⟨v, rfl⟩ | rfl | ⟨u, rfl⟩
    · rcases hx_cases with rfl | rfl | rfl | rfl | rfl
      · exact ⟨FreeMonoid.map starEmb45 (v * FreeMonoid.of 0),
          Or.inl ⟨v * FreeMonoid.of 0, rfl⟩,
          PresentedMonoid.mk_eq_mk_iff.mp (by rw [map_mul, map_mul]; rfl)⟩
      · exact ⟨FreeMonoid.map starEmb45 (v * FreeMonoid.of 1),
          Or.inl ⟨v * FreeMonoid.of 1, rfl⟩,
          PresentedMonoid.mk_eq_mk_iff.mp (by rw [map_mul, map_mul]; rfl)⟩
      · exact ⟨FreeMonoid.map starEmb45 (v * FreeMonoid.of 2),
          Or.inl ⟨v * FreeMonoid.of 2, rfl⟩,
          PresentedMonoid.mk_eq_mk_iff.mp (by rw [map_mul, map_mul]; rfl)⟩
      · exact ⟨FreeMonoid.map starEmb45 (v * FreeMonoid.of 3),
          Or.inl ⟨v * FreeMonoid.of 3, rfl⟩,
          PresentedMonoid.mk_eq_mk_iff.mp (by rw [map_mul, map_mul]; rfl)⟩
      · exact ⟨FreeMonoid.of 4, Or.inr (Or.inl rfl), conGen_starSWEndRel_map45_mul_z0 Q v⟩
    · rcases hx_cases with rfl | rfl | rfl | rfl | rfl
      · exact ⟨FreeMonoid.of 4, Or.inr (Or.inl rfl),
          PresentedMonoid.mk_eq_mk_iff.mp (PresentedMonoid.mk_eq_mk_of_rel
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))⟩
      · exact ⟨FreeMonoid.of 4, Or.inr (Or.inl rfl),
          PresentedMonoid.mk_eq_mk_iff.mp (PresentedMonoid.mk_eq_mk_of_rel
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))⟩
      · exact ⟨FreeMonoid.of 4, Or.inr (Or.inl rfl),
          PresentedMonoid.mk_eq_mk_iff.mp (PresentedMonoid.mk_eq_mk_of_rel
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))))⟩
      · refine ⟨FreeMonoid.of 4 * FreeMonoid.of 3 * FreeMonoid.map starEmb35 1,
          Or.inr (Or.inr ⟨1, rfl⟩), ?_⟩
        rw [map_one, mul_one]; exact PresentedMonoid.mk_eq_mk_iff.mp rfl
      · refine ⟨FreeMonoid.of 4, Or.inr (Or.inl rfl), ?_⟩
        rw [← sq]
        exact PresentedMonoid.mk_eq_mk_iff.mp (PresentedMonoid.mk_eq_mk_of_rel
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
    · rcases hx_cases with rfl | rfl | rfl | rfl | rfl
      · exact ⟨FreeMonoid.of 4 * FreeMonoid.of 3 * FreeMonoid.map starEmb35 (u * FreeMonoid.of 0),
          Or.inr (Or.inr ⟨u * FreeMonoid.of 0, rfl⟩),
          PresentedMonoid.mk_eq_mk_iff.mp
            (congrArg (PresentedMonoid.mk (starSWEndRel Q)) (by rw [map_mul]; rfl))⟩
      · exact ⟨FreeMonoid.of 4 * FreeMonoid.of 3 * FreeMonoid.map starEmb35 (u * FreeMonoid.of 1),
          Or.inr (Or.inr ⟨u * FreeMonoid.of 1, rfl⟩),
          PresentedMonoid.mk_eq_mk_iff.mp
            (congrArg (PresentedMonoid.mk (starSWEndRel Q)) (by rw [map_mul]; rfl))⟩
      · exact ⟨FreeMonoid.of 4 * FreeMonoid.of 3 * FreeMonoid.map starEmb35 (u * FreeMonoid.of 2),
          Or.inr (Or.inr ⟨u * FreeMonoid.of 2, rfl⟩),
          PresentedMonoid.mk_eq_mk_iff.mp
            (congrArg (PresentedMonoid.mk (starSWEndRel Q)) (by rw [map_mul]; rfl))⟩
      · refine ⟨FreeMonoid.of 4, Or.inr (Or.inl rfl), ?_⟩
        let u_rel : FreeMonoid (Fin 3) :=
          (FreeMonoid.of 2 * FreeMonoid.of 1) ^ (n - 3) * FreeMonoid.of 2
        have hrel_end : FreeMonoid.lift (starEndGen n hn)
            (FreeMonoid.of 3 * FreeMonoid.map starEmb34 u * FreeMonoid.of 3) =
            FreeMonoid.lift (starEndGen n hn) (FreeMonoid.map starEmb34 u_rel) := by
          refine Subtype.ext ?_
          simp only [map_mul, FreeMonoid.lift_eval_of, Submonoid.coe_mul, starEndGen_three,
            lift_starEndGen_map_emb34]
          have hzu : (FreeMonoid.lift (starTZeroGen n (by omega)) u : (Function.End (Fin n))ᵐᵒᵖ) *
              starGenZ n (by omega) = starGenZ n (by omega) := by
            refine endOp_ext fun a ↦ ?_
            rw [endOp_mul_apply]
            by_cases ha : a = ⟨0, by omega⟩
            · subst ha
              rw [(FreeMonoid.lift (starTZeroGen n (by omega)) u).2.1]
            · have hne := (FreeMonoid.lift (starTZeroGen n (by omega)) u).2.2 a ha
              rw [starGenZ_apply_of_ne (by omega) hne, starGenZ_apply_of_ne (by omega) ha]
          rw [mul_assoc, hzu, ← sq, ← starGenE_mul_starGenB_pow_mul_starGenE hn]
          simp [u_rel]
        have hcon5 := PresentedMonoid.mk_eq_mk_iff.mpr (hlift_Q _ _ (hQ.lift_eq_iff.mp hrel_end))
        have hmap1 : FreeMonoid.map starEmb45
            (FreeMonoid.of 3 * FreeMonoid.map starEmb34 u * FreeMonoid.of 3) =
            FreeMonoid.of 3 * FreeMonoid.map starEmb35 u * FreeMonoid.of 3 := by
          simp only [map_mul, map_starEmb45_map_starEmb34]; rfl
        have hmap2 : FreeMonoid.map starEmb45 (FreeMonoid.map starEmb34 u_rel) =
            FreeMonoid.map starEmb35 u_rel := map_starEmb45_map_starEmb34 u_rel
        rw [hmap1, hmap2] at hcon5
        rw [← PresentedMonoid.mk_eq_mk_iff, mul_assoc (FreeMonoid.of 4 * FreeMonoid.of 3),
          mul_assoc (FreeMonoid.of 4), ← mul_assoc (FreeMonoid.of 3),
          (PresentedMonoid.mk (starSWEndRel Q)).map_mul, hcon5,
          ← (PresentedMonoid.mk (starSWEndRel Q)).map_mul]
        exact PresentedMonoid.mk_eq_mk_iff.mpr (conGen_starSWEndRel_z0_mul_map35 Q u_rel)
      · refine ⟨FreeMonoid.of 4, Or.inr (Or.inl rfl), ?_⟩
        have hmap1 : FreeMonoid.of 3 * FreeMonoid.map starEmb35 u =
            FreeMonoid.map starEmb45 (FreeMonoid.of 3 * FreeMonoid.map starEmb34 u) := by
          simp only [map_mul, map_starEmb45_map_starEmb34]; rfl
        rw [← PresentedMonoid.mk_eq_mk_iff, mul_assoc (FreeMonoid.of 4 * FreeMonoid.of 3),
          mul_assoc (FreeMonoid.of 4), ← mul_assoc (FreeMonoid.of 3),
          hmap1, (PresentedMonoid.mk (starSWEndRel Q)).map_mul,
          PresentedMonoid.mk_eq_mk_iff.mpr (conGen_starSWEndRel_map45_mul_z0 Q _),
          ← (PresentedMonoid.mk (starSWEndRel Q)).map_mul, ← sq]
        exact PresentedMonoid.mk_eq_mk_of_rel (rels := starSWEndRel Q)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
  obtain ⟨y', hy', hcon⟩ := Monoid.forall_exists_mem_conGen_of_one_mem_of_mul h1 hmul w
  rcases hy' with ⟨v, rfl⟩ | rfl | ⟨u, rfl⟩
  · exact Or.inl ⟨v, hcon⟩
  · exact Or.inr (Or.inl hcon)
  · exact Or.inr (Or.inr ⟨u, hcon⟩)

/-- **Theorem 3.2**: for `4 ≤ n`, if `⟨a₀, b₀, e₀, z | Q⟩` is a
presentation of `(starGraph ⟨0, _⟩).endMonoid`, then
`⟨a₀, b₀, e₀, z, z₀ | Q, a₀z₀ = b₀z₀ = e₀z₀ = zz₀ = z₀² = z₀a₀ = z₀b₀ = z₀e₀ = z₀⟩` is a
presentation of `(starGraph ⟨0, _⟩).strongWeakEndMonoid`. -/
theorem isPresentation_starGraph_strongWeakEndMonoid {n : ℕ} (hn : 4 ≤ n)
    {Q : FreeMonoid (Fin 4) → FreeMonoid (Fin 4) → Prop}
    (hQ : Monoid.IsPresentation (starEndGen n hn) Q) :
    Monoid.IsPresentation (starSWEndGen n hn) (starSWEndRel Q) := by
  have hn3 : 3 ≤ n := by omega
  let v0 : Fin n := ⟨0, by omega⟩
  let S_gens : Set (Function.End (Fin n))ᵐᵒᵖ :=
    {starGenA n hn3, starGenB n hn3, starGenE n hn3, starGenZ n hn3, starGenZ0 n hn3}
  have hgen : Submonoid.closure (Set.range (starSWEndGen n hn)) = ⊤ := by
    rw [Submonoid.eq_top_iff']; intro α
    let a : (Function.End (Fin n))ᵐᵒᵖ := α.1
    have hmem : a ∈ Submonoid.closure S_gens := by
      rw [closure_starGraph_strongWeakEndMonoid_gens hn3]; exact α.2
    have hcl_le : Submonoid.closure S_gens ≤ (starGraph v0).strongWeakEndMonoid := by
      rw [closure_starGraph_strongWeakEndMonoid_gens hn3]
    have hrec : ∀ x (hx : x ∈ Submonoid.closure S_gens),
        (⟨x, hcl_le hx⟩ : (starGraph v0).strongWeakEndMonoid) ∈
          Submonoid.closure (Set.range (starSWEndGen n hn)) := by
      intro x hx
      induction hx using Submonoid.closure_induction with
      | mem y hy =>
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact Submonoid.subset_closure ⟨0, rfl⟩
        · exact Submonoid.subset_closure ⟨1, rfl⟩
        · exact Submonoid.subset_closure ⟨2, rfl⟩
        · exact Submonoid.subset_closure ⟨3, rfl⟩
        · exact Submonoid.subset_closure ⟨4, rfl⟩
      | one => exact Submonoid.one_mem _
      | mul u v hu hv ihu ihv => exact Submonoid.mul_mem _ ihu ihv
    exact hrec a hmem
  rw [Monoid.isPresentation_iff_of_closure_eq_top hgen]
  refine ⟨fun u v huv ↦ starSWEndRel_holds hn hQ huv, fun w₁ w₂ hw ↦ ?_⟩
  have hlift_Q : ∀ a b, conGen Q a b →
      conGen (starSWEndRel Q) (FreeMonoid.map starEmb45 a) (FreeMonoid.map starEmb45 b) :=
    fun _ _ h ↦ conGen_map_of_rel_lift starEmb45
      (fun a b hab ↦ PresentedMonoid.mk_eq_mk_iff.mp
        (PresentedMonoid.mk_eq_mk_of_rel (Or.inl ⟨a, b, hab, rfl, rfl⟩))) h
  have hlift_con : ∀ a b, conGen (starSWEndRel Q) a b →
      FreeMonoid.lift (starSWEndGen n hn) a = FreeMonoid.lift (starSWEndGen n hn) b := by
    intro a b hab
    let φ := PresentedMonoid.lift (starSWEndGen n hn)
      (fun u v huv ↦ starSWEndRel_holds hn hQ huv)
    exact congrArg φ (PresentedMonoid.mk_eq_mk_iff.mpr hab)
  have hnot_end : ∀ i : Fin n, starConst n i ∉ (starGraph v0).endMonoid :=
    fun i ↦ mt (const_mem_endMonoid_iff (starGraph v0) i).mp fun hbot ↦ by
      have hadj : (starGraph v0).Adj v0 ⟨1, by omega⟩ :=
        starGraph_adj.mpr ⟨by simp [v0], Or.inl rfl⟩
      rw [hbot] at hadj; exact (bot_adj _ _).mp hadj
  have heval_z0 : (FreeMonoid.lift (starSWEndGen n hn) (FreeMonoid.of 4) :
      (Function.End (Fin n))ᵐᵒᵖ) = starConst n v0 := rfl
  have heval_z0zu : ∀ u : FreeMonoid (Fin 3),
      (FreeMonoid.lift (starSWEndGen n hn)
        (FreeMonoid.of 4 * FreeMonoid.of 3 * FreeMonoid.map starEmb35 u) :
        (Function.End (Fin n))ᵐᵒᵖ) =
        starConst n ((FreeMonoid.lift (starTZeroGen n hn3) u).1.unop ⟨1, by omega⟩) := by
    intro u; refine endOp_ext fun x ↦ ?_
    simp [starSWEndGen_four, starSWEndGen_three, endOp_mul_apply, lift_starSWEndGen_map_emb35]
  rcases starSWEndRel_normalForm hn hQ w₁ with ⟨v₁, h1⟩ | h1 | ⟨u₁, h1⟩ <;>
    rcases starSWEndRel_normalForm hn hQ w₂ with ⟨v₂, h2⟩ | h2 | ⟨u₂, h2⟩
  · have heq : FreeMonoid.lift (starSWEndGen n hn) (FreeMonoid.map starEmb45 v₁) =
        FreeMonoid.lift (starSWEndGen n hn) (FreeMonoid.map starEmb45 v₂) := by
      rw [← hlift_con _ _ h1, ← hlift_con _ _ h2, hw]
    have heqE : FreeMonoid.lift (starEndGen n hn) v₁ = FreeMonoid.lift (starEndGen n hn) v₂ := by
      refine Subtype.ext ?_
      rw [← lift_starSWEndGen_map_emb45, ← lift_starSWEndGen_map_emb45]
      exact congrArg Subtype.val heq
    rw [← PresentedMonoid.mk_eq_mk_iff] at h1 h2 ⊢
    rw [h1, h2, PresentedMonoid.mk_eq_mk_iff.mpr (hlift_Q v₁ v₂ (hQ.lift_eq_iff.mp heqE))]
  · exfalso
    have heq : FreeMonoid.lift (starSWEndGen n hn) (FreeMonoid.map starEmb45 v₁) =
        FreeMonoid.lift (starSWEndGen n hn) (FreeMonoid.of 4) := by
      rw [← hlift_con _ _ h1, ← hlift_con _ _ h2, hw]
    have hval := congrArg Subtype.val heq
    rw [lift_starSWEndGen_map_emb45, heval_z0] at hval
    exact hnot_end v0 (hval ▸ (FreeMonoid.lift (starEndGen n hn) v₁).2)
  · exfalso
    have heq : FreeMonoid.lift (starSWEndGen n hn) (FreeMonoid.map starEmb45 v₁) =
        FreeMonoid.lift (starSWEndGen n hn)
          (FreeMonoid.of 4 * FreeMonoid.of 3 * FreeMonoid.map starEmb35 u₂) := by
      rw [← hlift_con _ _ h1, ← hlift_con _ _ h2, hw]
    have hval := congrArg Subtype.val heq
    rw [lift_starSWEndGen_map_emb45, heval_z0zu] at hval
    exact hnot_end _ (hval ▸ (FreeMonoid.lift (starEndGen n hn) v₁).2)
  · exfalso
    have heq : FreeMonoid.lift (starSWEndGen n hn) (FreeMonoid.of 4) =
        FreeMonoid.lift (starSWEndGen n hn) (FreeMonoid.map starEmb45 v₂) := by
      rw [← hlift_con _ _ h1, ← hlift_con _ _ h2, hw]
    have hval := congrArg Subtype.val heq
    rw [lift_starSWEndGen_map_emb45, heval_z0] at hval
    exact hnot_end v0 (hval.symm ▸ (FreeMonoid.lift (starEndGen n hn) v₂).2)
  · rw [← PresentedMonoid.mk_eq_mk_iff] at h1 h2 ⊢; exact h1.trans h2.symm
  · exfalso
    have heq : FreeMonoid.lift (starSWEndGen n hn) (FreeMonoid.of 4) =
        FreeMonoid.lift (starSWEndGen n hn)
          (FreeMonoid.of 4 * FreeMonoid.of 3 * FreeMonoid.map starEmb35 u₂) := by
      rw [← hlift_con _ _ h1, ← hlift_con _ _ h2, hw]
    have h0 := congrArg (fun γ : (starGraph v0).strongWeakEndMonoid ↦
      γ.1.unop v0) heq
    rw [heval_z0, heval_z0zu, starConst_apply, starConst_apply] at h0
    exact (FreeMonoid.lift (starTZeroGen n hn3) u₂).2.2 ⟨1, by omega⟩ (by simp) h0.symm
  · exfalso
    have heq : FreeMonoid.lift (starSWEndGen n hn)
        (FreeMonoid.of 4 * FreeMonoid.of 3 * FreeMonoid.map starEmb35 u₁) =
        FreeMonoid.lift (starSWEndGen n hn) (FreeMonoid.map starEmb45 v₂) := by
      rw [← hlift_con _ _ h1, ← hlift_con _ _ h2, hw]
    have hval := congrArg Subtype.val heq
    rw [lift_starSWEndGen_map_emb45, heval_z0zu] at hval
    exact hnot_end _ (hval.symm ▸ (FreeMonoid.lift (starEndGen n hn) v₂).2)
  · exfalso
    have heq : FreeMonoid.lift (starSWEndGen n hn)
        (FreeMonoid.of 4 * FreeMonoid.of 3 * FreeMonoid.map starEmb35 u₁) =
        FreeMonoid.lift (starSWEndGen n hn) (FreeMonoid.of 4) := by
      rw [← hlift_con _ _ h1, ← hlift_con _ _ h2, hw]
    have h0 := congrArg (fun γ : (starGraph v0).strongWeakEndMonoid ↦
      γ.1.unop v0) heq
    rw [heval_z0, heval_z0zu, starConst_apply, starConst_apply] at h0
    exact (FreeMonoid.lift (starTZeroGen n hn3) u₁).2.2 ⟨1, by omega⟩ (by simp) h0
  · have heq : FreeMonoid.lift (starSWEndGen n hn)
        (FreeMonoid.of 4 * FreeMonoid.of 3 * FreeMonoid.map starEmb35 u₁) =
        FreeMonoid.lift (starSWEndGen n hn)
          (FreeMonoid.of 4 * FreeMonoid.of 3 * FreeMonoid.map starEmb35 u₂) := by
      rw [← hlift_con _ _ h1, ← hlift_con _ _ h2, hw]
    have h0 := congrArg (fun γ : (starGraph v0).strongWeakEndMonoid ↦
      γ.1.unop v0) heq
    rw [heval_z0zu, heval_z0zu, starConst_apply, starConst_apply] at h0
    have heqE : FreeMonoid.lift (starEndGen n hn) (FreeMonoid.of 3 * FreeMonoid.map starEmb34 u₁) =
        FreeMonoid.lift (starEndGen n hn) (FreeMonoid.of 3 * FreeMonoid.map starEmb34 u₂) := by
      refine Subtype.ext (endOp_ext fun x ↦ ?_)
      simp only [map_mul, FreeMonoid.lift_eval_of, Submonoid.coe_mul, starEndGen_three,
        lift_starEndGen_map_emb34, endOp_mul_apply]
      by_cases hx : x = ⟨0, by omega⟩
      · subst hx
        simp [h0]
      · simp [hx, (FreeMonoid.lift (starTZeroGen n hn3) u₁).2.1,
          (FreeMonoid.lift (starTZeroGen n hn3) u₂).2.1]
    have hcon5 := PresentedMonoid.mk_eq_mk_iff.mpr (hlift_Q _ _ (hQ.lift_eq_iff.mp heqE))
    have hmap1 : FreeMonoid.map starEmb45 (FreeMonoid.of 3 * FreeMonoid.map starEmb34 u₁) =
        FreeMonoid.of 3 * FreeMonoid.map starEmb35 u₁ := by
      simp only [map_mul, map_starEmb45_map_starEmb34]; rfl
    have hmap2 : FreeMonoid.map starEmb45 (FreeMonoid.of 3 * FreeMonoid.map starEmb34 u₂) =
        FreeMonoid.of 3 * FreeMonoid.map starEmb35 u₂ := by
      simp only [map_mul, map_starEmb45_map_starEmb34]; rfl
    rw [hmap1, hmap2] at hcon5
    rw [← PresentedMonoid.mk_eq_mk_iff] at h1 h2 ⊢
    rw [h1, h2, mul_assoc (FreeMonoid.of 4), mul_assoc (FreeMonoid.of 4), map_mul, hcon5, ← map_mul]

end StrongWeakEndPresentation

end Papers.arxiv_2501_00222
