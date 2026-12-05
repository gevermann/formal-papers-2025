module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Allen Alexander, "Self-graphing
   equations", arXiv:2504.00006 (v1), https://arxiv.org/abs/2504.00006v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00006.Defs

import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith

/-!
# Kleene's Recursion Theorem and Existence of Self-Graphing Equations

This module formalizes the computability-theoretic theorems and the main existence theorem for
self-graphing equations from Sections 3–5 of Samuel Allen Alexander, *Self-graphing equations*
(`arXiv:2504.00006v1`):
- surjectivity of the canonical enumeration `partrecEnum` onto all partial recursive functions
  `ℕ →. ℕ` (`exists_partrecEnum_eq`);
- Kleene's Recursion Theorem for `partrecEnum` (`recursion_theorem`);
- the $S_{mn}$ constant-index subclaim (`exists_total_computable_const_index`);
- a non-degenerate concrete `Bool`-alphabet instantiation (`boolGlyph`, `boolGraph`,
  `boolExample`).

## Main declarations

- `exists_partrecEnum_eq`: every `Nat.Partrec` function `ℕ →. ℕ` occurs in `partrecEnum`.
- `recursion_theorem`: for every total computable `f : ℕ → ℕ`, there exists `n : ℕ` with
  `partrecEnum n = partrecEnum (f n)`.
- `exists_total_computable_const_index`: for every total computable `f : ℕ → ℕ`, there exists
  a total computable `g : ℕ → ℕ` such that `partrecEnum (g n) m = Part.some (f n)` for all
  `n m : ℕ`.
- `boolGlyph`, `boolGraph`, `boolExample`: concrete non-degenerate `Bool` glyphed notion of
  equations.

## Source correspondence

- `Alexander_ACMS2024.tex` (`arXiv:2504.00006v1`):
  - Section 3 (lines 345–350): `exists_partrecEnum_eq`.
  - Section 3, Theorem 1 (, lines 359–364): `recursion_theorem`.
  - Section 4, Subclaim in proof of Theorem 2 (lines 456–481):
    `exists_total_computable_const_index`.
  - Section 5 (, lines 505–696): `boolGlyph`, `boolGraph`,
    `boolExample`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00006

/-! ### Enumeration Completeness and Kleene's Recursion Theorem -/

private lemma ofNatCode_encodeCode (c : Nat.Partrec.Code) :
    Nat.Partrec.Code.ofNatCode (Nat.Partrec.Code.encodeCode c) = c := by
  rw [← Nat.Partrec.Code.ofNatCode_eq, ← Nat.Partrec.Code.encodeCode_eq]
  exact Denumerable.ofNat_encode c

/-- Every partial recursive function `f : ℕ →. ℕ` appears as `partrecEnum n` for some index
`n : ℕ`. -/
theorem exists_partrecEnum_eq (f : ℕ →. ℕ) (hf : Nat.Partrec f) :
    ∃ n : ℕ, partrecEnum n = f := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hf
  refine ⟨Nat.Partrec.Code.encodeCode c, ?_⟩
  rw [partrecEnum_def, ofNatCode_encodeCode, hc]

/-- Kleene's Recursion Theorem: for every total computable function `f : ℕ → ℕ`, there exists
an index `n : ℕ` such that `partrecEnum n = partrecEnum (f n)`. -/
theorem recursion_theorem (f : ℕ → ℕ) (hf : TotalComputable f) :
    ∃ n : ℕ, partrecEnum n = partrecEnum (f n) := by
  let F : Nat.Partrec.Code → Nat.Partrec.Code :=
    fun c ↦ Nat.Partrec.Code.ofNatCode (f (Nat.Partrec.Code.encodeCode c))
  have hF_eq : F = fun c ↦ Denumerable.ofNat Nat.Partrec.Code (f (Encodable.encode c)) := by
    funext c
    simp [F, Nat.Partrec.Code.ofNatCode_eq, Nat.Partrec.Code.encodeCode_eq]
  have hF_comp : Computable F := by
    rw [hF_eq]
    exact (Primrec.ofNat Nat.Partrec.Code).to_comp.comp
      (((totalComputable_def f).mp hf).comp Primrec.encode.to_comp)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.fixed_point hF_comp
  refine ⟨Nat.Partrec.Code.encodeCode c, ?_⟩
  rw [partrecEnum_def, partrecEnum_def, ofNatCode_encodeCode, ← hc]

/-! ### Constant-Index Subclaim -/

/-- Special case of the $S_{mn}$ theorem: given any total computable function `f : ℕ → ℕ`,
there is a total computable function `g : ℕ → ℕ` such that `partrecEnum (g n)` is the constant
function `m ↦ Part.some (f n)` for every `n : ℕ`. -/
theorem exists_total_computable_const_index (f : ℕ → ℕ) (hf : TotalComputable f) :
    ∃ g : ℕ → ℕ, TotalComputable g ∧
      ∀ n m : ℕ, partrecEnum (g n) m = Part.some (f n) := by
  let g : ℕ → ℕ := fun n ↦ Nat.Partrec.Code.encodeCode (Nat.Partrec.Code.const (f n))
  refine ⟨g, ?_, ?_⟩
  · rw [totalComputable_def]
    have hg_eq : g = fun n ↦ Encodable.encode (Nat.Partrec.Code.const (f n)) := by
      funext n
      simp [g, Nat.Partrec.Code.encodeCode_eq]
    rw [hg_eq]
    exact Primrec.encode.to_comp.comp
      (Nat.Partrec.Code.primrec_const.to_comp.comp ((totalComputable_def f).mp hf))
  · intro n m
    dsimp only [g]
    rw [partrecEnum_def, ofNatCode_encodeCode, Nat.Partrec.Code.eval_const]

/-! ### Non-Vacuity Instantiation on `Bool` -/

/-- Character glyphs on `Bool` given by two distinct non-empty closed rectangles inside
`[0, 1] × [0, 1]`: `[0, 1/2] × [0, 1]` for `false` and `[1/2, 1] × [0, 1]` for `true`. -/
noncomputable def boolGlyph : Bool → Set (ℝ × ℝ)
  | false => Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1
  | true => Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `boolGlyph`. -/
theorem boolGlyph_def (b : Bool) :
    boolGlyph b = match b with
      | false => Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1
      | true => Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  cases b <;> rfl

/-- The glyph of `false` is `[0, 1/2] × [0, 1]`. -/
@[simp]
theorem boolGlyph_false :
    boolGlyph false = Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1 := by
  rfl

/-- The glyph of `true` is `[1/2, 1] × [0, 1]`. -/
@[simp]
theorem boolGlyph_true :
    boolGlyph true = Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  rfl

/-- Every `boolGlyph` character set is nonempty. -/
theorem boolGlyph_nonempty (b : Bool) : (boolGlyph b).Nonempty := by
  cases b
  · refine ⟨(0, 0), ?_⟩
    simp only [boolGlyph_false, Set.mem_prod, Set.mem_Icc, le_refl, zero_le_one, and_true]
    norm_num
  · refine ⟨(1, 0), ?_⟩
    simp only [boolGlyph_true, Set.mem_prod, Set.mem_Icc, le_refl, zero_le_one, and_true]
    norm_num

/-- Every `boolGlyph` character set lies inside the unit square `[0, 1] × [0, 1]`. -/
theorem boolGlyph_subset_unitSquare (b : Bool) :
    boolGlyph b ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  intro ⟨x, y⟩ hxy
  cases b
  · simp only [boolGlyph_false, Set.mem_prod, Set.mem_Icc] at hxy ⊢
    exact ⟨⟨hxy.1.1, by linarith [hxy.1.2]⟩, hxy.2⟩
  · simp only [boolGlyph_true, Set.mem_prod, Set.mem_Icc] at hxy ⊢
    exact ⟨⟨by linarith [hxy.1.1], hxy.1.2⟩, hxy.2⟩

/-- The two character glyphs on `Bool` are distinct. -/
theorem boolGlyph_false_ne_true : boolGlyph false ≠ boolGlyph true := by
  intro heq
  have hmem : ((0 : ℝ), (0 : ℝ)) ∈ boolGlyph false := by
    simp only [boolGlyph_false, Set.mem_prod, Set.mem_Icc, le_refl, zero_le_one, and_true]
    norm_num
  rw [heq] at hmem
  simp only [boolGlyph_true, Set.mem_prod, Set.mem_Icc] at hmem
  linarith [hmem.1.1]

private def encodeBoolList : List Bool → ℕ
  | [] => 0
  | false :: xs => 2 * encodeBoolList xs + 1
  | true :: xs => 2 * encodeBoolList xs + 2

private def decodeBoolList : ℕ → List Bool
  | 0 => []
  | n + 1 => decide (n % 2 = 1) :: decodeBoolList (n / 2)

private lemma decodeBoolList_encodeBoolList (σ : List Bool) :
    decodeBoolList (encodeBoolList σ) = σ := by
  induction σ with
  | nil => simp [encodeBoolList, decodeBoolList]
  | cons b xs ih =>
      cases b
      · simp only [encodeBoolList]
        have hstep : 2 * encodeBoolList xs + 1 = (2 * encodeBoolList xs) + 1 := rfl
        rw [hstep, decodeBoolList]
        have hmod : (2 * encodeBoolList xs) % 2 = 0 := by omega
        have hdiv : (2 * encodeBoolList xs) / 2 = encodeBoolList xs := by omega
        simp [hmod, hdiv, ih]
      · simp only [encodeBoolList]
        have hstep : 2 * encodeBoolList xs + 2 = (2 * encodeBoolList xs + 1) + 1 := by omega
        rw [hstep, decodeBoolList]
        have hmod : (2 * encodeBoolList xs + 1) % 2 = 1 := by omega
        have hdiv : (2 * encodeBoolList xs + 1) / 2 = encodeBoolList xs := by omega
        simp [hmod, hdiv, ih]

private lemma encodeBoolList_decodeBoolList (n : ℕ) :
    encodeBoolList (decodeBoolList n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => simp [decodeBoolList, encodeBoolList]
      | succ m =>
          simp only [decodeBoolList]
          by_cases hm : m % 2 = 1
          · simp only [hm, decide_true, encodeBoolList]
            have hlt : m / 2 < m + 1 := by omega
            rw [ih (m / 2) hlt]
            omega
          · simp only [hm, decide_false, encodeBoolList]
            have hlt : m / 2 < m + 1 := by omega
            rw [ih (m / 2) hlt]
            omega

private lemma primrec_encodeBoolList : Primrec encodeBoolList := by
  have hstep : Primrec₂ (fun (_ : List Bool) (p : Bool × ℕ) ↦
      2 * p.2 + if p.1 then 2 else 1) := by
    have h1 : Primrec (fun q : List Bool × Bool × ℕ ↦ 2 * q.2.2 + if q.2.1 then 2 else 1) := by
      have hmul : Primrec (fun q : List Bool × Bool × ℕ ↦ 2 * q.2.2) :=
        Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)
      have hite : Primrec (fun q : List Bool × Bool × ℕ ↦ if q.2.1 then (2 : ℕ) else 1) :=
        Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
          (Primrec.const 2) (Primrec.const 1)
      exact Primrec.nat_add.comp hmul hite
    exact h1.to₂
  refine (Primrec.list_foldr Primrec.id (Primrec.const 0) hstep).of_eq fun σ ↦ ?_
  induction σ with
  | nil => rfl
  | cons b xs ih =>
      simp only [List.foldr_cons, id_eq] at ih ⊢
      cases b <;> simp [ih, encodeBoolList]

/-- Canonical computable bijection `List Bool ≃ ℕ` via length-indexed binary encoding. -/
def boolListEquivNat : List Bool ≃ ℕ where
  toFun := encodeBoolList
  invFun := decodeBoolList
  left_inv := decodeBoolList_encodeBoolList
  right_inv := encodeBoolList_decodeBoolList

/-- `boolListEquivNat` is a Gödel numbering of `List Bool`. -/
theorem isGodelNumbering_boolListEquivNat : IsGodelNumbering boolListEquivNat := by
  refine isGodelNumbering_of_computable ?_
  exact primrec_encodeBoolList.to_comp

private def boolEqnOfNat (n : ℕ) : List Bool :=
  List.replicate n false ++ [true]

private lemma boolEqnOfNat_injective : Function.Injective boolEqnOfNat := by
  intro n₁ n₂ h
  have hlen := congr_arg List.length h
  simp only [boolEqnOfNat, List.length_append, List.length_replicate, List.length_singleton] at hlen
  exact Nat.succ.inj hlen

private lemma primrec_boolEqnOfNat : Primrec boolEqnOfNat := by
  have hrep : Primrec (fun n : ℕ ↦ List.replicate n false) :=
    (Primrec.list_map Primrec.list_range (Primrec.const false).to₂).of_eq fun n ↦ by
      simp
  exact (Primrec.list_append.comp hrep (Primrec.const [true])).of_eq fun _ ↦ rfl

/-- Graph assignment on `List Bool`: strings of the parameterized template
`List.replicate n false ++ [true]` graph `glyphString boolGlyph τ` whenever
`partrecEnum n 0 = Part.some (boolListEquivNat τ)`, while malformed strings graph the unit square
`[0, 1] × [0, 1]`. -/
noncomputable def boolGraph (σ : List Bool) : Set (ℝ × ℝ) :=
  (⋃ (n : ℕ) (_ : σ = List.replicate n false ++ [true]) (τ : List Bool)
    (_ : partrecEnum n 0 = Part.some (boolListEquivNat τ)),
    glyphString boolGlyph τ) ∪
  {p : ℝ × ℝ | (∀ n : ℕ, σ ≠ List.replicate n false ++ [true]) ∧
    p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `boolGraph`. -/
theorem boolGraph_def (σ : List Bool) :
    boolGraph σ =
      (⋃ (n : ℕ) (_ : σ = List.replicate n false ++ [true]) (τ : List Bool)
        (_ : partrecEnum n 0 = Part.some (boolListEquivNat τ)),
        glyphString boolGlyph τ) ∪
      {p : ℝ × ℝ | (∀ n : ℕ, σ ≠ List.replicate n false ++ [true]) ∧
        p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1} := by
  rfl

/-- On any template string `List.replicate n false ++ [true]` where `partrecEnum n 0` halts with
`boolListEquivNat τ`, `boolGraph` equals `glyphString boolGlyph τ`. -/
theorem boolGraph_template_eq {n : ℕ} {τ : List Bool}
    (hτ : partrecEnum n 0 = Part.some (boolListEquivNat τ)) :
    boolGraph (List.replicate n false ++ [true]) = glyphString boolGlyph τ := by
  ext p
  simp only [boolGraph_def, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨n', hn', τ', hτ', hp⟩ | ⟨hne, _⟩)
    · have hnn' : n = n' := boolEqnOfNat_injective hn'
      subst hnn'
      have hτeq : τ' = τ := boolListEquivNat.injective (Part.some_inj.mp (hτ'.symm.trans hτ))
      rwa [← hτeq]
    · exact False.elim (hne n rfl)
  · intro hp
    exact Or.inl ⟨n, rfl, τ, hτ, hp⟩

/-- Concrete glyphed notion of equations over `Bool`. -/
noncomputable def boolExample : GlyphedNotionOfEquations Bool where
  graph := boolGraph
  glyph := boolGlyph

/-- Graph component of `boolExample`. -/
@[simp]
theorem boolExample_graph : boolExample.graph = boolGraph := by
  rfl

/-- Glyph component of `boolExample`. -/
@[simp]
theorem boolExample_glyph : boolExample.glyph = boolGlyph := by
  rfl

/-- Main theorem: if a glyphed notion of equations `𝒜` over a nonempty
finite alphabet `A` is self-constrained, then there exists a self-graphing equation in `𝒜`. -/
theorem exists_selfGraphing_of_isSelfConstrained {A : Type*} [Fintype A] [Nonempty A]
    (𝒜 : GlyphedNotionOfEquations A) (h𝒜 : IsSelfConstrained 𝒜) :
    ∃ σ : List A, IsSelfGraphing 𝒜 σ := by
  obtain ⟨e, f, _he, hf, hsc⟩ := (isSelfConstrained_iff 𝒜).mp h𝒜
  obtain ⟨g, hg_comp, hg_eval⟩ := exists_total_computable_const_index f hf
  obtain ⟨n, hn⟩ := recursion_theorem g hg_comp
  have h0 : partrecEnum n 0 = Part.some (f n) := by
    rw [hn, hg_eval n 0]
  let τ : List A := e.symm (f n)
  have heτ : e τ = f n := e.apply_symm_apply (f n)
  have h0τ : partrecEnum n 0 = Part.some (e τ) := by
    rw [h0, heτ]
  obtain ⟨σ, hfσ, hgr⟩ := hsc n τ h0τ
  have hστ : σ = τ := e.injective (hfσ.symm.trans heτ.symm)
  refine ⟨σ, ?_⟩
  rw [isSelfGraphing_def, hgr, hστ]

/-- The concrete glyphed notion of equations `boolExample` is self-constrained. -/
theorem isSelfConstrained_boolExample : IsSelfConstrained boolExample := by
  rw [isSelfConstrained_iff]
  refine ⟨boolListEquivNat, fun n ↦ boolListEquivNat (boolEqnOfNat n),
    isGodelNumbering_boolListEquivNat, ?_, ?_⟩
  · rw [totalComputable_def]
    exact primrec_encodeBoolList.to_comp.comp primrec_boolEqnOfNat.to_comp
  · intro n τ hτ
    exact ⟨boolEqnOfNat n, rfl, boolGraph_template_eq hτ⟩

/-- Non-vacuity witness: `boolExample` admits a self-graphing equation. -/
theorem exists_selfGraphing_bool_example :
    ∃ σ : List Bool, IsSelfGraphing boolExample σ :=
  exists_selfGraphing_of_isSelfConstrained boolExample isSelfConstrained_boolExample

end Papers.arxiv_2504_00006

end
