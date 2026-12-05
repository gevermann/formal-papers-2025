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

public import Papers.arxiv_2501_00222.Presentations

/-!
# Presentation of the Weak Endomorphism Monoid `wEnd S_n` (`4 ≤ n`)

Monoid presentation for `(starGraph ⟨0, _⟩).weakEndMonoid` (`4 ≤ n`) on `{a₀, b₀, e₀, c₀, z}`
extending a presentation `⟨a₀, b₀, e₀, c₀ | S⟩` of `starPTZero`, following V. H. Fernandes,
J. Koppitz, and T. Musunthia (`arXiv:2501.00222v1`, Section 3, Theorem 3.3, lines 593–653).

## Main declarations

- `Papers.arxiv_2501_00222.starPTZeroGen`
- `Papers.arxiv_2501_00222.starWEndGen`
- `Papers.arxiv_2501_00222.starWEndRel`
- `Papers.arxiv_2501_00222.isPresentation_starGraph_weakEndMonoid`

## Source correspondence

`main.tex` (`arXiv:2501.00222v1`):
- Section 3, Theorem 3.3 (`\label{presentations}`, lines 596–653): presentation of `wEnd S_n`
  (`4 ≤ n`) on `{a₀, b₀, e₀, c₀, z}` extending a presentation `⟨a₀, b₀, e₀, c₀ | S⟩` of
  `PT⁰_{n-1}`.

## Formalization Notes

None.
-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2501_00222

open scoped Papers.arxiv_2501_00222

/-! ### 1. Generator Families and Relations for `wEnd S_n` (`4 ≤ n`) -/

section WeakEndPresentation

/-- Generating family `(a₀, b₀, e₀, c₀)` of `starPTZero n _` for `3 ≤ n`. -/
def starPTZeroGen (n : ℕ) (hn : 3 ≤ n) : Fin 4 → starPTZero n (by omega)
  | 0 => ⟨starGenA n hn, starTZero_le_starPTZero _ (starGenA_mem_starTZero hn)⟩
  | 1 => ⟨starGenB n hn, starTZero_le_starPTZero _ (starGenB_mem_starTZero hn)⟩
  | 2 => ⟨starGenE n hn, starTZero_le_starPTZero _ (starGenE_mem_starTZero hn)⟩
  | 3 => ⟨starGenC n hn, starGenC_mem_starPTZero hn⟩

@[simp, grind =] theorem starPTZeroGen_zero (n : ℕ) (hn : 3 ≤ n) :
    starPTZeroGen n hn 0 = ⟨starGenA n hn, starTZero_le_starPTZero _ (starGenA_mem_starTZero hn)⟩ :=
  rfl

@[simp, grind =] theorem starPTZeroGen_one (n : ℕ) (hn : 3 ≤ n) :
    starPTZeroGen n hn 1 = ⟨starGenB n hn, starTZero_le_starPTZero _ (starGenB_mem_starTZero hn)⟩ :=
  rfl

@[simp, grind =] theorem starPTZeroGen_two (n : ℕ) (hn : 3 ≤ n) :
    starPTZeroGen n hn 2 = ⟨starGenE n hn, starTZero_le_starPTZero _ (starGenE_mem_starTZero hn)⟩ :=
  rfl

@[simp, grind =] theorem starPTZeroGen_three (n : ℕ) (hn : 3 ≤ n) :
    starPTZeroGen n hn 3 = ⟨starGenC n hn, starGenC_mem_starPTZero hn⟩ := rfl

/-- Generating family `(a₀, b₀, e₀, c₀, z)` of `(starGraph ⟨0, _⟩).weakEndMonoid`
for `4 ≤ n`. -/
def starWEndGen (n : ℕ) (hn : 4 ≤ n) :
    Fin 5 → (starGraph (⟨0, by omega⟩ : Fin n)).weakEndMonoid
  | 0 => ⟨starGenA n (by omega), endMonoid_le_weakEndMonoid _
            (starTZero_le_starGraph_endMonoid _ (starGenA_mem_starTZero _))⟩
  | 1 => ⟨starGenB n (by omega), endMonoid_le_weakEndMonoid _
            (starTZero_le_starGraph_endMonoid _ (starGenB_mem_starTZero _))⟩
  | 2 => ⟨starGenE n (by omega), endMonoid_le_weakEndMonoid _
            (starTZero_le_starGraph_endMonoid _ (starGenE_mem_starTZero _))⟩
  | 3 => ⟨starGenC n (by omega), starPTZero_le_starGraph_weakEndMonoid _
            (starGenC_mem_starPTZero _)⟩
  | 4 => ⟨starGenZ n (by omega), endMonoid_le_weakEndMonoid _ (starGenZ_mem_endMonoid _)⟩

@[simp, grind =] theorem starWEndGen_zero (n : ℕ) (hn : 4 ≤ n) :
    starWEndGen n hn 0 = ⟨starGenA n (by omega), endMonoid_le_weakEndMonoid _
      (starTZero_le_starGraph_endMonoid _ (starGenA_mem_starTZero _))⟩ := rfl

@[simp, grind =] theorem starWEndGen_one (n : ℕ) (hn : 4 ≤ n) :
    starWEndGen n hn 1 = ⟨starGenB n (by omega), endMonoid_le_weakEndMonoid _
      (starTZero_le_starGraph_endMonoid _ (starGenB_mem_starTZero _))⟩ := rfl

@[simp, grind =] theorem starWEndGen_two (n : ℕ) (hn : 4 ≤ n) :
    starWEndGen n hn 2 = ⟨starGenE n (by omega), endMonoid_le_weakEndMonoid _
      (starTZero_le_starGraph_endMonoid _ (starGenE_mem_starTZero _))⟩ := rfl

@[simp, grind =] theorem starWEndGen_three (n : ℕ) (hn : 4 ≤ n) :
    starWEndGen n hn 3 = ⟨starGenC n (by omega), starPTZero_le_starGraph_weakEndMonoid _
      (starGenC_mem_starPTZero _)⟩ := rfl

@[simp, grind =] theorem starWEndGen_four (n : ℕ) (hn : 4 ≤ n) :
    starWEndGen n hn 4 = ⟨starGenZ n (by omega), endMonoid_le_weakEndMonoid _
      (starGenZ_mem_endMonoid _)⟩ := rfl

/-- Defining relations for `(starGraph ⟨0, _⟩).weakEndMonoid` on `{a₀, b₀, e₀, c₀, z}` (`4 ≤ n`)
extending a relation set `S` for `starPTZero` (Theorem 3.3). -/
def starWEndRel (n : ℕ) (S : FreeMonoid (Fin 4) → FreeMonoid (Fin 4) → Prop) :
    FreeMonoid (Fin 5) → FreeMonoid (Fin 5) → Prop :=
  fun u v ↦
    (∃ u₀ v₀, S u₀ v₀ ∧ u = FreeMonoid.map starEmb45 u₀ ∧ v = FreeMonoid.map starEmb45 v₀) ∨
    (u = FreeMonoid.of 0 * FreeMonoid.of 4 ∧ v = FreeMonoid.of 4) ∨
    (u = FreeMonoid.of 1 * FreeMonoid.of 4 ∧ v = FreeMonoid.of 4) ∨
    (u = FreeMonoid.of 2 * FreeMonoid.of 4 ∧ v = FreeMonoid.of 4) ∨
    (u = FreeMonoid.of 4 ^ 2 ∧
      v = (FreeMonoid.of 2 * FreeMonoid.of 1) ^ (n - 3) * FreeMonoid.of 2) ∨
    (u = FreeMonoid.of 4 ^ 2 * FreeMonoid.of 3 ∧ v = FreeMonoid.of 4 * FreeMonoid.of 3)

private lemma conGen_map_lift {ι κ : Type*} (f : ι → κ)
    {R : FreeMonoid ι → FreeMonoid ι → Prop} {S : FreeMonoid κ → FreeMonoid κ → Prop}
    (hRS : ∀ u v, R u v → conGen S (FreeMonoid.map f u) (FreeMonoid.map f v))
    {u v : FreeMonoid ι} (huv : conGen R u v) :
    conGen S (FreeMonoid.map f u) (FreeMonoid.map f v) := by
  induction huv with
  | of _ _ h => exact hRS _ _ h
  | refl _ => exact ConGen.Rel.refl _
  | symm _ ih => exact ConGen.Rel.symm ih
  | trans _ _ ih1 ih2 => exact ConGen.Rel.trans ih1 ih2
  | mul _ _ ih1 ih2 => simpa only [map_mul] using Con.mul _ ih1 ih2

private lemma lift_starPTZeroGen_map_emb34 {n : ℕ} (hn : 4 ≤ n) (u : FreeMonoid (Fin 3)) :
    (FreeMonoid.lift (starPTZeroGen n (by omega)) (FreeMonoid.map starEmb34 u) :
      (Function.End (Fin n))ᵐᵒᵖ) =
      (FreeMonoid.lift (starTZeroGen n (by omega)) u : (Function.End (Fin n))ᵐᵒᵖ) := by
  induction u using FreeMonoid.inductionOn with
  | one => simp
  | of x => fin_cases x <;> rfl
  | mul x xs ihx ihxs =>
    rw [map_mul, map_mul, Submonoid.coe_mul, map_mul, Submonoid.coe_mul, ihx, ihxs]

private lemma lift_starWEndGen_map_emb45 {n : ℕ} (hn : 4 ≤ n) (u : FreeMonoid (Fin 4)) :
    (FreeMonoid.lift (starWEndGen n hn) (FreeMonoid.map starEmb45 u) :
      (Function.End (Fin n))ᵐᵒᵖ) =
      (FreeMonoid.lift (starPTZeroGen n (by omega)) u : (Function.End (Fin n))ᵐᵒᵖ) := by
  induction u using FreeMonoid.inductionOn with
  | one => simp
  | of x => fin_cases x <;> rfl
  | mul x xs ihx ihxs =>
    rw [map_mul, map_mul, Submonoid.coe_mul, map_mul, Submonoid.coe_mul, ihx, ihxs]

private lemma lift_starWEndGen_map_emb35 {n : ℕ} (hn : 4 ≤ n) (u : FreeMonoid (Fin 3)) :
    (FreeMonoid.lift (starWEndGen n hn) (FreeMonoid.map starEmb35 u) :
      (Function.End (Fin n))ᵐᵒᵖ) =
      (FreeMonoid.lift (starTZeroGen n (by omega)) u : (Function.End (Fin n))ᵐᵒᵖ) := by
  rw [← starEmb45_comp_starEmb34, ← FreeMonoid.map_map, lift_starWEndGen_map_emb45 hn,
    lift_starPTZeroGen_map_emb34 hn]

private lemma starWEndRel_holds {n : ℕ} (hn : 4 ≤ n)
    {S : FreeMonoid (Fin 4) → FreeMonoid (Fin 4) → Prop}
    (hS : Monoid.IsPresentation (starPTZeroGen n (by omega)) S)
    {u v : FreeMonoid (Fin 5)} (huv : starWEndRel n S u v) :
    FreeMonoid.lift (starWEndGen n hn) u = FreeMonoid.lift (starWEndGen n hn) v := by
  rcases huv with ⟨u₀, v₀, hSuv, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine Subtype.ext ?_
    rw [lift_starWEndGen_map_emb45 hn, lift_starWEndGen_map_emb45 hn]
    exact congrArg Subtype.val (hS.rel_eq hSuv)
  · refine Subtype.ext (endOp_ext fun x ↦ ?_)
    simp only [map_mul, FreeMonoid.lift_eval_of, Submonoid.coe_mul, starWEndGen_zero,
      starWEndGen_four, endOp_mul_apply]
    by_cases hx : x = ⟨0, by omega⟩
    · subst hx; rw [starGenA_apply_zero]
    · have hne : (starGenA n (by omega)).unop x ≠ ⟨0, by omega⟩ :=
        (starGenA_mem_starTZero (by omega)).2 x hx
      rw [starGenZ_apply_of_ne (by omega) hne, starGenZ_apply_of_ne (by omega) hx]
  · refine Subtype.ext (endOp_ext fun x ↦ ?_)
    simp only [map_mul, FreeMonoid.lift_eval_of, Submonoid.coe_mul, starWEndGen_one,
      starWEndGen_four, endOp_mul_apply]
    by_cases hx : x = ⟨0, by omega⟩
    · subst hx; rw [starGenB_apply_zero]
    · have hne : (starGenB n (by omega)).unop x ≠ ⟨0, by omega⟩ :=
        (starGenB_mem_starTZero (by omega)).2 x hx
      rw [starGenZ_apply_of_ne (by omega) hne, starGenZ_apply_of_ne (by omega) hx]
  · refine Subtype.ext (endOp_ext fun x ↦ ?_)
    simp only [map_mul, FreeMonoid.lift_eval_of, Submonoid.coe_mul, starWEndGen_two,
      starWEndGen_four, endOp_mul_apply]
    by_cases hx : x = ⟨0, by omega⟩
    · subst hx; rw [starGenE_apply_zero]
    · have hne : (starGenE n (by omega)).unop x ≠ ⟨0, by omega⟩ :=
        (starGenE_mem_starTZero (by omega)).2 x hx
      rw [starGenZ_apply_of_ne (by omega) hne, starGenZ_apply_of_ne (by omega) hx]
  · refine Subtype.ext ?_
    simp only [map_pow, map_mul, FreeMonoid.lift_eval_of, Submonoid.coe_mul,
      starWEndGen_four, starWEndGen_two, starWEndGen_one]
    exact (starGenE_mul_starGenB_pow_mul_starGenE hn).symm
  · refine Subtype.ext (endOp_ext fun x ↦ ?_)
    simp only [map_mul, FreeMonoid.lift_eval_of, Submonoid.coe_mul,
      starWEndGen_four, starWEndGen_three, endOp_mul_apply, sq]
    by_cases hx : x = ⟨0, by omega⟩
    · subst hx
      rw [starGenZ_apply_zero, starGenZ_apply_of_ne (by omega) (by simp),
        starGenC_apply_zero, starGenC_apply_one]
    · rw [starGenZ_apply_of_ne (by omega) hx, starGenZ_apply_zero,
        starGenC_apply_one, starGenC_apply_zero]

private lemma conGen_starWEndRel_map35_mul_z {n : ℕ}
    (S : FreeMonoid (Fin 4) → FreeMonoid (Fin 4) → Prop) (u : FreeMonoid (Fin 3)) :
    conGen (starWEndRel n S) (FreeMonoid.map starEmb35 u * FreeMonoid.of 4) (FreeMonoid.of 4) := by
  induction u using FreeMonoid.inductionOn with
  | one => simp [Con.refl]
  | of x =>
    fin_cases x
    · exact ConGen.Rel.of _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact ConGen.Rel.of _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact ConGen.Rel.of _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  | mul x y ihx ihy =>
    simp only [map_mul, mul_assoc]
    exact Con.trans _ (Con.mul _ (Con.refl _ _) ihy) ihx

private lemma conGen_starWEndRel_z_cube {n : ℕ}
    (S : FreeMonoid (Fin 4) → FreeMonoid (Fin 4) → Prop) :
    conGen (starWEndRel n S) (FreeMonoid.of 4 ^ 3) (FreeMonoid.of 4) := by
  have hrel : starWEndRel n S (FreeMonoid.of 4 ^ 2)
      ((FreeMonoid.of 2 * FreeMonoid.of 1) ^ (n - 3) * FreeMonoid.of 2) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have hmap : (FreeMonoid.of 2 * FreeMonoid.of 1) ^ (n - 3) * FreeMonoid.of 2 =
      FreeMonoid.map starEmb35
        ((FreeMonoid.of 2 * FreeMonoid.of 1) ^ (n - 3) * FreeMonoid.of 2) := by
    simp only [map_mul, map_pow, FreeMonoid.map_of]; rfl
  rw [pow_succ]
  refine Con.trans _ (Con.mul _ (ConGen.Rel.of _ _ hrel) (Con.refl _ _)) ?_
  rw [hmap]
  exact conGen_starWEndRel_map35_mul_z S _

private lemma surjective_lift_starTZeroGen {n : ℕ} (hn : 4 ≤ n) :
    Function.Surjective (FreeMonoid.lift (starTZeroGen n (by omega))) := by
  have hn1 : 1 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  rw [Monoid.surjective_freeMonoidLift_iff_closure_eq_top, Submonoid.eq_top_iff']
  intro β
  let S3 : Set (Function.End (Fin n))ᵐᵒᵖ :=
    {starGenA n hn3, starGenB n hn3, starGenE n hn3}
  have hmem : β.1 ∈ Submonoid.closure S3 := by
    rw [closure_starTZero_gens hn3]; exact β.2
  have hcl : Submonoid.closure S3 ≤ starTZero n hn1 :=
    (closure_starTZero_gens hn3).le
  have hrec : ∀ x (hx : x ∈ Submonoid.closure S3),
      (⟨x, hcl hx⟩ : starTZero n hn1) ∈
        Submonoid.closure (Set.range (starTZeroGen n hn3)) := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl | rfl
      · exact Submonoid.subset_closure ⟨0, rfl⟩
      · exact Submonoid.subset_closure ⟨1, rfl⟩
      · exact Submonoid.subset_closure ⟨2, rfl⟩
    | one => exact Submonoid.one_mem _
    | mul u v hu hv ihu ihv => exact Submonoid.mul_mem _ ihu ihv
  exact hrec β.1 hmem

private lemma surjective_lift_starWEndGen {n : ℕ} (hn : 4 ≤ n) :
    Function.Surjective (FreeMonoid.lift (starWEndGen n hn)) := by
  have hn1 : 1 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  rw [Monoid.surjective_freeMonoidLift_iff_closure_eq_top, Submonoid.eq_top_iff']
  intro α
  let S5 : Set (Function.End (Fin n))ᵐᵒᵖ :=
    {starGenA n hn3, starGenB n hn3, starGenE n hn3,
     starGenC n hn3, starGenZ n hn3}
  have hmem : α.1 ∈ Submonoid.closure S5 := by
    rw [closure_starGraph_weakEndMonoid_gens hn3]; exact α.2
  have hcl : Submonoid.closure S5 ≤ (starGraph (⟨0, hn1⟩ : Fin n)).weakEndMonoid :=
    (closure_starGraph_weakEndMonoid_gens hn3).le
  have hrec : ∀ x (hx : x ∈ Submonoid.closure S5),
      (⟨x, hcl hx⟩ : (starGraph (⟨0, hn1⟩ : Fin n)).weakEndMonoid) ∈
        Submonoid.closure (Set.range (starWEndGen n hn)) := by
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
  exact hrec α.1 hmem

/-- **Theorem 3.3**: for `4 ≤ n`, if `⟨a₀, b₀, e₀, c₀ | S⟩` is a
presentation of `starPTZero n _`, then
`⟨a₀, b₀, e₀, c₀, z | S, a₀z = b₀z = e₀z = z, z² = (e₀b₀)^{n-3}e₀, z²c₀ = zc₀⟩` is a
presentation of `(starGraph ⟨0, _⟩).weakEndMonoid`. -/
theorem isPresentation_starGraph_weakEndMonoid {n : ℕ} (hn : 4 ≤ n)
    {S : FreeMonoid (Fin 4) → FreeMonoid (Fin 4) → Prop}
    (hS : Monoid.IsPresentation (starPTZeroGen n (by omega)) S) :
    Monoid.IsPresentation (starWEndGen n hn) (starWEndRel n S) := by
  classical
  let rel := starWEndRel n S
  let C := conGen rel
  have hlift_S : ∀ u₀ v₀, conGen S u₀ v₀ →
      C (FreeMonoid.map starEmb45 u₀) (FreeMonoid.map starEmb45 v₀) :=
    fun _ _ h ↦ conGen_map_lift starEmb45
      (fun a b hab ↦ ConGen.Rel.of _ _ (Or.inl ⟨a, b, hab, rfl, rfl⟩)) h
  let repPT (β : starPTZero n (by omega)) : FreeMonoid (Fin 4) :=
    if β = 1 then 1 else Classical.choose (hS.surjective_lift β)
  have hrepPT_one : repPT 1 = 1 := by simp [repPT]
  have hrepPT : ∀ β, FreeMonoid.lift (starPTZeroGen n (by omega)) (repPT β) = β := by
    intro β; dsimp only [repPT]; split_ifs with h1
    · subst h1; simp
    · exact Classical.choose_spec (hS.surjective_lift β)
  have hcon_repPT : ∀ u : FreeMonoid (Fin 4),
      C (FreeMonoid.map starEmb45 u)
        (FreeMonoid.map starEmb45 (repPT (FreeMonoid.lift (starPTZeroGen n (by omega)) u))) :=
    fun u ↦ hlift_S _ _ (hS.lift_eq_iff.mp (hrepPT _).symm)
  have hsurjT := surjective_lift_starTZeroGen hn
  let repT (β : starTZero n (by omega)) : FreeMonoid (Fin 3) := Classical.choose (hsurjT β)
  have hrepT : ∀ β, FreeMonoid.lift (starTZeroGen n (by omega)) (repT β) = β :=
    fun β ↦ Classical.choose_spec (hsurjT β)
  let Leaf := {x : Fin n // x ≠ ⟨0, by omega⟩}
  let betaSubset (A : Finset Leaf) : starPTZero n (by omega) :=
    ⟨MulOpposite.op fun x : Fin n ↦
       if hx : x = ⟨0, by omega⟩ then ⟨0, by omega⟩
       else if (⟨x, hx⟩ : Leaf) ∈ A then ⟨0, by omega⟩ else ⟨1, by omega⟩,
     mem_starPTZero_iff.mpr
       (show (if hx : (⟨0, by omega⟩ : Fin n) = ⟨0, by omega⟩ then (⟨0, by omega⟩ : Fin n)
          else if (⟨⟨0, by omega⟩, hx⟩ : Leaf) ∈ A then ⟨0, by omega⟩ else ⟨1, by omega⟩) =
          ⟨0, by omega⟩ from dite_eq_left rfl)⟩
  let uSubset (A : Finset Leaf) : FreeMonoid (Fin 5) :=
    FreeMonoid.map starEmb45 (repPT (betaSubset A))
  let gammaLeaf (i : Leaf) : starTZero n (by omega) :=
    ⟨MulOpposite.op fun x : Fin n ↦ if x = ⟨0, by omega⟩ then ⟨0, by omega⟩ else i.1,
     ⟨by change (if (⟨0, by omega⟩ : Fin n) = ⟨0, by omega⟩ then ⟨0, by omega⟩ else i.1) = _; simp,
      fun x hx ↦ by
        change (if x = ⟨0, by omega⟩ then ⟨0, by omega⟩ else i.1) ≠ _; simp [hx, i.2]⟩⟩
  let uLeaf (i : Leaf) : FreeMonoid (Fin 5) :=
    FreeMonoid.map starEmb35 (repT (gammaLeaf i))
  let W0 : Finset (FreeMonoid (Fin 5)) :=
    Finset.univ.image fun β : starPTZero n (by omega) ↦ FreeMonoid.map starEmb45 (repPT β)
  let W1 : Finset (FreeMonoid (Fin 5)) :=
    (Finset.univ ×ˢ Finset.univ).image fun p : Finset Leaf × Leaf ↦
      uSubset p.1 * FreeMonoid.of 4 * uLeaf p.2
  let W : Finset (FreeMonoid (Fin 5)) := W0 ∪ W1
  have h1W : (1 : FreeMonoid (Fin 5)) ∈ W := by
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, ?_⟩)
    rw [hrepPT_one, map_one]
  let eWord : FreeMonoid (Fin 4) :=
    (FreeMonoid.of 2 * FreeMonoid.of 1) ^ (n - 3) * FreeMonoid.of 2
  have heWord_map : FreeMonoid.map starEmb45 eWord =
      (FreeMonoid.of 2 * FreeMonoid.of 1) ^ (n - 3) * FreeMonoid.of 2 := by
    simp only [eWord, map_mul, map_pow, FreeMonoid.map_of]; rfl
  have hz2_eWord : C (FreeMonoid.of 4 ^ 2) (FreeMonoid.map starEmb45 eWord) := by
    rw [heWord_map]
    exact ConGen.Rel.of _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  have heWord_val :
      (FreeMonoid.lift (starPTZeroGen n (by omega)) eWord : (Function.End (Fin n))ᵐᵒᵖ) =
        starGenZ n (by omega) ^ 2 := by
    simp only [eWord, map_mul, map_pow, FreeMonoid.lift_eval_of, Submonoid.coe_mul,
      starPTZeroGen_two, starPTZeroGen_one]
    exact starGenE_mul_starGenB_pow_mul_starGenE hn
  have hW0_mul : ∀ (β : starPTZero n (by omega)) (x₀ : Fin 4),
      ∃ w' ∈ W, C (FreeMonoid.map starEmb45 (repPT β) * FreeMonoid.of (starEmb45 x₀)) w' := by
    intro β x₀
    refine ⟨FreeMonoid.map starEmb45 (repPT (β * starPTZeroGen n (by omega) x₀)),
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
    have hstep : FreeMonoid.map starEmb45 (repPT β) * FreeMonoid.of (starEmb45 x₀) =
        FreeMonoid.map starEmb45 (repPT β * FreeMonoid.of x₀) := by simp
    rw [hstep]
    simpa [hrepPT] using hcon_repPT (repPT β * FreeMonoid.of x₀)
  have hW1_mul_T : ∀ (A : Finset Leaf) (i : Leaf) (x₀ : Fin 3),
      ∃ w' ∈ W, C (uSubset A * FreeMonoid.of 4 * uLeaf i * FreeMonoid.of (starEmb35 x₀)) w' := by
    intro A i x₀
    let j : Leaf := ⟨(starTZeroGen n (by omega) x₀).1.unop i.1,
      (starTZeroGen n (by omega) x₀).2.2 i.1 i.2⟩
    refine ⟨uSubset A * FreeMonoid.of 4 * uLeaf j,
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨A, j⟩, Finset.mem_univ _, rfl⟩), ?_⟩
    have hmul_g : gammaLeaf i * starTZeroGen n (by omega) x₀ = gammaLeaf j := by
      refine Subtype.ext (endOp_ext fun y ↦ ?_)
      rw [Submonoid.coe_mul, endOp_mul_apply]
      by_cases hy : y = ⟨0, by omega⟩
      · subst hy
        change (starTZeroGen n (by omega) x₀).1.unop
          (if (⟨0, by omega⟩ : Fin n) = ⟨0, by omega⟩ then ⟨0, by omega⟩ else i.1) =
          if (⟨0, by omega⟩ : Fin n) = ⟨0, by omega⟩ then ⟨0, by omega⟩ else j.1
        simp [(starTZeroGen n (by omega) x₀).2.1]
      · change (starTZeroGen n (by omega) x₀).1.unop
          (if y = ⟨0, by omega⟩ then ⟨0, by omega⟩ else i.1) =
          if y = ⟨0, by omega⟩ then ⟨0, by omega⟩ else j.1
        simp [hy, j]
    have hu_step : C (uLeaf i * FreeMonoid.of (starEmb35 x₀)) (uLeaf j) := by
      have h1 : FreeMonoid.lift (starPTZeroGen n (by omega))
          (FreeMonoid.map starEmb34 (repT (gammaLeaf i) * FreeMonoid.of x₀)) =
          FreeMonoid.lift (starPTZeroGen n (by omega))
            (FreeMonoid.map starEmb34 (repT (gammaLeaf j))) := by
        refine Subtype.ext ?_
        rw [lift_starPTZeroGen_map_emb34 hn, lift_starPTZeroGen_map_emb34 hn,
          map_mul, FreeMonoid.lift_eval_of, hrepT, hrepT, hmul_g]
      have h2 := hlift_S _ _ (hS.lift_eq_iff.mp h1)
      have hemb : starEmb45 (starEmb34 x₀) = starEmb35 x₀ := by fin_cases x₀ <;> rfl
      simpa [uLeaf, map_starEmb45_map_starEmb34, hemb] using h2
    rw [mul_assoc (uSubset A * FreeMonoid.of 4)]
    exact C.mul (C.refl _) hu_step
  have hmul_W : ∀ w ∈ W, ∀ x : Fin 5, ∃ w' ∈ W, C (w * FreeMonoid.of x) w' := by
    intro w hw x
    rcases Finset.mem_union.mp hw with hw0 | hw1
    · obtain ⟨β, _, rfl⟩ := Finset.mem_image.mp hw0
      fin_cases x
      · exact hW0_mul β 0
      · exact hW0_mul β 1
      · exact hW0_mul β 2
      · exact hW0_mul β 3
      · let A : Finset Leaf := Finset.univ.filter fun k : Leaf ↦ β.1.unop k.1 = ⟨0, by omega⟩
        let i₁ : Leaf := ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
        refine ⟨uSubset A * FreeMonoid.of 4 * uLeaf i₁,
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨A, i₁⟩, Finset.mem_univ _, rfl⟩), ?_⟩
        have hβ_e : FreeMonoid.lift (starPTZeroGen n (by omega)) (repPT β * eWord) =
            betaSubset A := by
          refine Subtype.ext (endOp_ext fun y ↦ ?_)
          rw [map_mul, Submonoid.coe_mul, hrepPT, heWord_val, endOp_mul_apply, sq, endOp_mul_apply]
          by_cases hy : y = ⟨0, by omega⟩
          · subst hy
            rw [mem_starPTZero_iff.mp β.2, starGenZ_apply_zero,
              starGenZ_apply_of_ne (by omega) (by simp)]
            change (⟨0, by omega⟩ : Fin n) =
              if hy' : (⟨0, by omega⟩ : Fin n) = ⟨0, by omega⟩ then ⟨0, by omega⟩
              else if (⟨⟨0, by omega⟩, hy'⟩ : Leaf) ∈ A then ⟨0, by omega⟩ else ⟨1, by omega⟩
            symm; exact dite_eq_left rfl
          · change (starGenZ n (by omega)).unop ((starGenZ n (by omega)).unop (β.1.unop y)) =
              if hy' : y = ⟨0, by omega⟩ then ⟨0, by omega⟩
              else if (⟨y, hy'⟩ : Leaf) ∈ A then ⟨0, by omega⟩ else ⟨1, by omega⟩
            simp only [hy, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, A]
            split_ifs with h0
            · rw [h0, starGenZ_apply_zero, starGenZ_apply_of_ne (by omega) (by simp)]
            · rw [starGenZ_apply_of_ne (by omega) h0, starGenZ_apply_zero]
        have he_i1 : FreeMonoid.lift (starPTZeroGen n (by omega)) eWord =
            ⟨(gammaLeaf i₁).1, starTZero_le_starPTZero _ (gammaLeaf i₁).2⟩ := by
          refine Subtype.ext (endOp_ext fun y ↦ ?_)
          rw [heWord_val, sq, endOp_mul_apply]
          by_cases hy : y = ⟨0, by omega⟩
          · subst hy
            rw [starGenZ_apply_zero, starGenZ_apply_of_ne (by omega) (by simp)]
            change (⟨0, by omega⟩ : Fin n) =
              if (⟨0, by omega⟩ : Fin n) = ⟨0, by omega⟩ then ⟨0, by omega⟩ else i₁.1
            simp
          · rw [starGenZ_apply_of_ne (by omega) hy, starGenZ_apply_zero]
            change i₁.1 = if y = ⟨0, by omega⟩ then ⟨0, by omega⟩ else i₁.1
            simp [hy]
        have he_uLeaf : C (FreeMonoid.map starEmb45 eWord) (uLeaf i₁) := by
          have hlift34 : FreeMonoid.lift (starPTZeroGen n (by omega))
              (FreeMonoid.map starEmb34 (repT (gammaLeaf i₁))) =
              ⟨(gammaLeaf i₁).1, starTZero_le_starPTZero _ (gammaLeaf i₁).2⟩ := by
            refine Subtype.ext ?_
            rw [lift_starPTZeroGen_map_emb34 hn, hrepT]
          have hS_eq : conGen S eWord (FreeMonoid.map starEmb34 (repT (gammaLeaf i₁))) :=
            hS.lift_eq_iff.mp (he_i1.trans hlift34.symm)
          simpa [uLeaf, map_starEmb45_map_starEmb34] using hlift_S _ _ hS_eq
        have hstep1 : C (FreeMonoid.map starEmb45 (repPT β) * FreeMonoid.of 4)
            (uSubset A * FreeMonoid.of 4) := by
          have h1 : C (FreeMonoid.of 4) (FreeMonoid.map starEmb45 eWord * FreeMonoid.of 4) := by
            refine C.trans (conGen_starWEndRel_z_cube S).symm ?_
            rw [pow_succ]
            exact C.mul hz2_eWord (C.refl _)
          refine C.trans (C.mul (C.refl _) h1) ?_
          rw [← mul_assoc, ← map_mul]
          refine C.mul ?_ (C.refl _)
          have h2 := hcon_repPT (repPT β * eWord)
          rwa [hβ_e] at h2
        have hstep2 : C (FreeMonoid.of 4) (FreeMonoid.of 4 * uLeaf i₁) := by
          refine C.trans (conGen_starWEndRel_z_cube S).symm ?_
          rw [pow_succ']
          exact C.mul (C.refl _) (hz2_eWord.trans he_uLeaf)
        have hstep12 := C.trans hstep1 (C.mul (C.refl _) hstep2)
        rwa [← mul_assoc] at hstep12
    · obtain ⟨⟨A, i⟩, _, rfl⟩ := Finset.mem_image.mp hw1
      fin_cases x
      · exact hW1_mul_T A i 0
      · exact hW1_mul_T A i 1
      · exact hW1_mul_T A i 2
      · by_cases hi1 : i.1 = ⟨1, by omega⟩
        · let v : FreeMonoid (Fin 4) :=
            FreeMonoid.map starEmb34 (repT (gammaLeaf i)) * FreeMonoid.of 3
          let w0_word : FreeMonoid (Fin 4) :=
            repPT (betaSubset A) * (eWord * FreeMonoid.of 3) * v
          refine ⟨FreeMonoid.map starEmb45
              (repPT (FreeMonoid.lift (starPTZeroGen n (by omega)) w0_word)),
            Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
          have hv_zero : FreeMonoid.lift (starPTZeroGen n (by omega)) v =
              FreeMonoid.lift (starPTZeroGen n (by omega)) (FreeMonoid.of 3 * v) := by
            refine Subtype.ext (endOp_ext fun y ↦ ?_)
            have hv_eval : ∀ z : Fin n, ((FreeMonoid.lift (starPTZeroGen n (by omega)) v :
                starPTZero n _).1).unop z = ⟨0, by omega⟩ := by
              intro z
              simp only [v, map_mul, FreeMonoid.lift_eval_of, Submonoid.coe_mul,
                starPTZeroGen_three, endOp_mul_apply]
              rw [lift_starPTZeroGen_map_emb34 hn, hrepT]
              by_cases hz : z = ⟨0, by omega⟩
              · subst hz
                change (starGenC n (by omega)).unop
                  (if (⟨0, by omega⟩ : Fin n) = ⟨0, by omega⟩ then ⟨0, by omega⟩ else i.1) = _
                simp
              · change (starGenC n (by omega)).unop
                  (if z = ⟨0, by omega⟩ then ⟨0, by omega⟩ else i.1) = _
                simp [hz, hi1]
            rw [hv_eval, map_mul, FreeMonoid.lift_eval_of, Submonoid.coe_mul,
              starPTZeroGen_three, endOp_mul_apply, hv_eval]
          have hmap_of3 : FreeMonoid.map starEmb45 (FreeMonoid.of 3) = FreeMonoid.of 3 := rfl
          have hv_con : C (uLeaf i * FreeMonoid.of 3)
              (FreeMonoid.of 3 * (uLeaf i * FreeMonoid.of 3)) := by
            have hmapv : FreeMonoid.map starEmb45 v = uLeaf i * FreeMonoid.of 3 := by
              simp only [v, uLeaf, map_mul, map_starEmb45_map_starEmb34, hmap_of3]
            have hmap3v : FreeMonoid.map starEmb45 (FreeMonoid.of 3 * v) =
                FreeMonoid.of 3 * (uLeaf i * FreeMonoid.of 3) := by
              rw [map_mul, hmapv, hmap_of3]
            rw [← hmap3v, ← hmapv]
            exact hlift_S _ _ (hS.lift_eq_iff.mp hv_zero)
          have hzc_rel : C (FreeMonoid.of 4 * FreeMonoid.of 3)
              (FreeMonoid.of 4 ^ 2 * FreeMonoid.of 3) :=
            C.symm (ConGen.Rel.of _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))
          have hmapw0 : FreeMonoid.map starEmb45 w0_word =
              uSubset A * (FreeMonoid.map starEmb45 eWord * FreeMonoid.of 3) *
                (uLeaf i * FreeMonoid.of 3) := by
            have hmapv : FreeMonoid.map starEmb45 v = uLeaf i * FreeMonoid.of 3 := by
              simp only [v, uLeaf, map_mul, map_starEmb45_map_starEmb34, hmap_of3]
            simp only [w0_word, uSubset, map_mul, hmapv, hmap_of3]
          refine C.trans (by
            rw [mul_assoc (uSubset A * FreeMonoid.of 4)]
            exact C.mul (C.refl _) hv_con) ?_
          refine C.trans (by
            rw [← mul_assoc (uSubset A * FreeMonoid.of 4), mul_assoc (uSubset A)]
            exact C.mul (C.mul (C.refl _) hzc_rel) (C.refl _)) ?_
          refine C.trans (by
            exact C.mul (C.mul (C.refl _)
              (C.mul hz2_eWord (C.refl _))) (C.refl _)) ?_
          rw [← hmapw0]
          exact hcon_repPT w0_word
        · refine ⟨uSubset A * FreeMonoid.of 4 * uLeaf i,
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨A, i⟩, Finset.mem_univ _, rfl⟩), ?_⟩
          have hu_c : C (uLeaf i * FreeMonoid.of 3) (uLeaf i) := by
            have h1 : FreeMonoid.lift (starPTZeroGen n (by omega))
                (FreeMonoid.map starEmb34 (repT (gammaLeaf i)) * FreeMonoid.of 3) =
                FreeMonoid.lift (starPTZeroGen n (by omega))
                  (FreeMonoid.map starEmb34 (repT (gammaLeaf i))) := by
              refine Subtype.ext (endOp_ext fun y ↦ ?_)
              simp only [map_mul, FreeMonoid.lift_eval_of, Submonoid.coe_mul,
                starPTZeroGen_three, endOp_mul_apply]
              rw [lift_starPTZeroGen_map_emb34 hn, hrepT]
              by_cases hy : y = ⟨0, by omega⟩
              · subst hy
                change (starGenC n (by omega)).unop
                  (if (⟨0, by omega⟩ : Fin n) = ⟨0, by omega⟩ then ⟨0, by omega⟩ else i.1) =
                  if (⟨0, by omega⟩ : Fin n) = ⟨0, by omega⟩ then ⟨0, by omega⟩ else i.1
                simp
              · have hi2 : 2 ≤ i.1.1 := by
                  have hne0 : i.1.1 ≠ 0 := fun h ↦ i.2 (Fin.ext h)
                  have hne1 : i.1.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
                  omega
                change (starGenC n (by omega)).unop
                  (if y = ⟨0, by omega⟩ then ⟨0, by omega⟩ else i.1) =
                  if y = ⟨0, by omega⟩ then ⟨0, by omega⟩ else i.1
                simp [hy, starGenC_apply_of_two_le (by omega) hi2]
            have h2 := hlift_S _ _ (hS.lift_eq_iff.mp h1)
            have h3 : FreeMonoid.map starEmb45 (FreeMonoid.of 3) = FreeMonoid.of 3 := rfl
            simpa [uLeaf, map_starEmb45_map_starEmb34, h3] using h2
          change C (uSubset A * FreeMonoid.of 4 * uLeaf i * FreeMonoid.of 3) _
          rw [mul_assoc (uSubset A * FreeMonoid.of 4)]
          exact C.mul (C.refl _) hu_c
      · let w0_word : FreeMonoid (Fin 4) := repPT (betaSubset A) * eWord
        refine ⟨FreeMonoid.map starEmb45
            (repPT (FreeMonoid.lift (starPTZeroGen n (by omega)) w0_word)),
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
        have huz : C (uLeaf i * FreeMonoid.of 4) (FreeMonoid.of 4) :=
          conGen_starWEndRel_map35_mul_z S (repT (gammaLeaf i))
        have hstep1 : C (uSubset A * FreeMonoid.of 4 * uLeaf i * FreeMonoid.of 4)
            (uSubset A * FreeMonoid.of 4 ^ 2) := by
          rw [mul_assoc (uSubset A * FreeMonoid.of 4), sq, ← mul_assoc (uSubset A)]
          exact C.mul (C.refl _) huz
        have hstep2 : C (uSubset A * FreeMonoid.of 4 ^ 2) (FreeMonoid.map starEmb45 w0_word) := by
          have hmap : FreeMonoid.map starEmb45 w0_word =
              uSubset A * FreeMonoid.map starEmb45 eWord := by
            simp [w0_word, uSubset]
          rw [hmap]
          exact C.mul (C.refl _) hz2_eWord
        exact (hstep1.trans hstep2).trans (hcon_repPT w0_word)
  have hW_all : ∀ w : FreeMonoid (Fin 5), ∃ w' ∈ W, C w w' :=
    Monoid.forall_exists_mem_conGen_of_one_mem_of_mul h1W hmul_W
  have hcardW : W.card ≤ Fintype.card (starGraph (⟨0, by omega⟩ : Fin n)).weakEndMonoid := by
    rw [card_starGraph_weakEndMonoid (by omega)]
    have hLeaf_card : Fintype.card Leaf = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hW0 : W0.card ≤ n ^ (n - 1) :=
      Finset.card_image_le.trans (by rw [Finset.card_univ, card_starPTZero (by omega)])
    have hW1 : W1.card ≤ (n - 1) * 2 ^ (n - 1) := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_finset,
        hLeaf_card, Nat.mul_comm]
    exact (Finset.card_union_le W0 W1).trans (Nat.add_le_add hW0 hW1)
  exact (Monoid.isPresentation_of_card_le (f := starWEndGen n hn) (R := starWEndRel n S)
    (W := W)
    ((Monoid.surjective_freeMonoidLift_iff_closure_eq_top _).mp (surjective_lift_starWEndGen hn))
    (fun u v huv ↦ starWEndRel_holds hn hS huv) hW_all hcardW).1

end WeakEndPresentation

end Papers.arxiv_2501_00222
