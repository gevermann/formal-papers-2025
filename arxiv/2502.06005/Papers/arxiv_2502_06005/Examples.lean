module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Dawson, Oleg Shuvaev, José Felipe
   Voloch, "Greedy capsets", arXiv:2502.06005, https://arxiv.org/abs/2502.06005v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06005.GreedyStructure

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Affine Space Lemmas, Termination, and Examples for Greedy Capsets

Formalization of the Section 2 lemmas, greedy termination property, and Section 3 examples from
Dawson–Shuvaev–Voloch (*Greedy capsets*, `arXiv:2502.06005v1`):

1. **Affine Space Lemmas and Termination**:
   * Lemma `\label{lem:grp}` (`line_closed_eq_univ_of_affineSpan_eq_top`): any subset `S` that
     affinely generates the ambient space over `ZMod 3` and is closed under lines through pairs of
     its points equals the whole space.
   * Section 2 line-count lemma (`card_linesThrough_point`, `card_linesThrough_fin`): there are
     `(3 ^ n - 1) / 2` affine lines passing through any given point of an `n`-dimensional affine
     space over `ZMod 3`.
   * Greedy continuation and termination (`exists_isGreedyStep_of_not_isCapset`,
     `exists_greedyCapsetFrom`, `exists_greedyCapset`): every non-capset admits a greedy removal
     step, and the greedy removal procedure always terminates at a capset.
2. **Example `\label{ex:01}` (`{0, 1}^n`)**:
   * `zeroOneCapset n` (`{x : Fin n → ZMod 3 | ∀ i, x i = 0 ∨ x i = 1}`) and its `Finset`
     counterpart `zeroOneCapsetFinset n` form a complete greedy capset of cardinality `2 ^ n`
     (`isGreedyCapset_zeroOneCapset`, `isCompleteCapset_zeroOneCapset`,
     `zeroOneCapsetFinset_isCapSet`, `isCompleteFinsetCapset_zeroOneCapsetFinset`).
3. **Example `\label{ex:quadric}` (Elliptic Quadric in `F_3^3`)**:
   * `ellipticQuadric` (`{p : Fin 3 → ZMod 3 | p 2 = p 0 ^ 2 + p 1 ^ 2}`) and
     `ellipticQuadricFinset` form a capset of cardinality `9`.
   * `puncturedQuadric` (`ellipticQuadric \ {0}`) and `puncturedQuadricFinset` form an incomplete
     greedy capset of cardinality `8` (`isGreedyCapset_puncturedQuadric`,
     `not_isCompleteCapset_puncturedQuadric`, `puncturedQuadricFinset_isCapSet`,
     `not_isCompleteFinsetCapset_puncturedQuadricFinset`).

## Main declarations

* `Papers.arxiv_2502_06005.line_closed_eq_univ_of_affineSpan_eq_top`,
  `Papers.arxiv_2502_06005.line_closed_eq_univ_of_affineSpan_eq_top_fin`: Lemma `\label{lem:grp}`.
* `Papers.arxiv_2502_06005.card_linesThrough_point`,
  `Papers.arxiv_2502_06005.card_linesThrough_fin`: `(3 ^ n - 1) / 2` line-count lemma.
* `Papers.arxiv_2502_06005.exists_isGreedyStep_of_not_isCapset`,
  `Papers.arxiv_2502_06005.exists_greedyCapsetFrom`,
  `Papers.arxiv_2502_06005.exists_greedyCapset`: greedy step continuation and termination.
* `Papers.arxiv_2502_06005.zeroOneCapset`, `zeroOneCapset_def`, `mem_zeroOneCapset_iff`,
  `mem_zeroOneCapset_iff_ne_two`, `isGreedyCapset_zeroOneCapset`, `isCapset_zeroOneCapset`,
  `natCard_zeroOneCapset`, `isCompleteCapset_zeroOneCapset`, `zeroOneCapsetFinset`,
  `zeroOneCapsetFinset_def`, `mem_zeroOneCapsetFinset_iff`, `coe_zeroOneCapsetFinset`,
  `card_zeroOneCapsetFinset`, `zeroOneCapsetFinset_isCapSet`,
  `isCompleteFinsetCapset_zeroOneCapsetFinset`: Example `\label{ex:01}` and completeness.
* `Papers.arxiv_2502_06005.ellipticQuadric`, `ellipticQuadric_def`, `mem_ellipticQuadric_iff`,
  `isCapset_ellipticQuadric`, `natCard_ellipticQuadric`, `puncturedQuadric`,
  `puncturedQuadric_def`, `mem_puncturedQuadric_iff`, `isCapset_puncturedQuadric`,
  `natCard_puncturedQuadric`, `isGreedyCapset_puncturedQuadric`,
  `not_isCompleteCapset_puncturedQuadric`, `ellipticQuadricFinset`, `ellipticQuadricFinset_def`,
  `mem_ellipticQuadricFinset_iff`, `coe_ellipticQuadricFinset`, `card_ellipticQuadricFinset`,
  `ellipticQuadricFinset_isCapSet`, `puncturedQuadricFinset`, `puncturedQuadricFinset_def`,
  `mem_puncturedQuadricFinset_iff`, `coe_puncturedQuadricFinset`, `card_puncturedQuadricFinset`,
  `puncturedQuadricFinset_isCapSet`, `not_isCompleteFinsetCapset_puncturedQuadricFinset`:
  Example `\label{ex:quadric}`.

## Source correspondence

Corresponds to Lemma `\label{lem:grp}` and the line-count lemma in Section 2, and termination,
Example `\label{ex:01}`, completeness of `{0, 1}^n`, and Example `\label{ex:quadric}` in Section 3
of `arXiv:2502.06005v1`.

## Formalization Notes

None.
-/

public section

open AffineSubspace
open PaperLib.AffineSubspace hiding IsHyperplane
open scoped Affine

namespace Papers.arxiv_2502_06005

/-! ### 1. Section 2 Affine Space Lemmas and Greedy Termination -/

section SectionTwoAndTermination

variable {V P : Type*} [AddCommGroup V] [Module (ZMod 3) V] [AddTorsor V P]

/-- **Lemma**: If `S` affinely generates `P` over `ZMod 3` and for any two
points `p, q ∈ S` the line `line[ZMod 3, p, q]` is contained in `S`, then `S = Set.univ`. -/
theorem line_closed_eq_univ_of_affineSpan_eq_top {S : Set P}
    (hspan : affineSpan (ZMod 3) S = ⊤)
    (hclosed : ∀ ⦃p q : P⦄, p ∈ S → q ∈ S → (line[ZMod 3, p, q] : Set P) ⊆ S) :
    S = Set.univ :=
  eq_top_of_affineSpan_eq_top_of_isLineClosed hspan ((isLineClosed_iff (ZMod 3)).mpr hclosed)

/-- **Lemma in `Fin n → ZMod 3`**: If `S` affinely generates `Fin n → ZMod 3`
and is closed under lines through pairs of its points, then `S = Set.univ`. -/
theorem line_closed_eq_univ_of_affineSpan_eq_top_fin {n : ℕ} {S : Set (Fin n → ZMod 3)}
    (hspan : affineSpan (ZMod 3) S = ⊤)
    (hclosed : ∀ ⦃p q : Fin n → ZMod 3⦄, p ∈ S → q ∈ S →
      (line[ZMod 3, p, q] : Set (Fin n → ZMod 3)) ⊆ S) :
    S = Set.univ :=
  eq_top_of_affineSpan_eq_top_of_isLineClosed hspan ((isLineClosed_iff (ZMod 3)).mpr hclosed)

/-- **Section 2 Line-Count Lemma**: There are `(3 ^ n - 1) / 2` affine lines passing through any
given point `p` of an `n`-dimensional affine space `P` over `ZMod 3`. -/
theorem card_linesThrough_point [FiniteDimensional (ZMod 3) V] [Finite P] {n : ℕ}
    (hn : Module.finrank (ZMod 3) V = n) (p : P) :
    (linesThrough (ZMod 3) p).card = (3 ^ n - 1) / 2 := by
  rw [← hn]
  exact card_linesThrough_zmod_three p

/-- **Section 2 Line-Count Lemma in `Fin n → ZMod 3`**: There are `(3 ^ n - 1) / 2` affine lines
passing through any given point `p : Fin n → ZMod 3`. -/
theorem card_linesThrough_fin (n : ℕ) (p : Fin n → ZMod 3) :
    (linesThrough (ZMod 3) p).card = (3 ^ n - 1) / 2 :=
  card_linesThrough_fin_zmod_three n p

/-- If `S` is not a capset in a finite affine space over `ZMod 3`, there exists a greedy removal
step `S'` from `S`. -/
theorem exists_isGreedyStep_of_not_isCapset [Finite P] {S : Set P} (h : ¬ IsCapset S) :
    ∃ S' : Set P, IsGreedyStep S S' := by
  classical
  let instP : Fintype P := Fintype.ofFinite P
  let Sfin : Finset P := Finset.univ.filter fun x : P ↦ x ∈ S
  obtain ⟨p, hpS, hpos⟩ := not_isCapset_iff_exists_lineCountIn_pos.mp h
  have hp_mem : p ∈ Sfin := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpS⟩
  obtain ⟨p_max, hp_max_mem, hp_max⟩ :=
    Finset.exists_max_image Sfin (lineCountIn S) ⟨p, hp_mem⟩
  refine ⟨S \ {p_max}, isGreedyStep_iff.mpr ⟨p_max, ?_, ?_, fun q hqS ↦ ?_, rfl⟩⟩
  · exact (Finset.mem_filter.mp hp_max_mem).2
  · exact lt_of_lt_of_le hpos (hp_max p hp_mem)
  · exact hp_max q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqS⟩)

private lemma exists_greedyCapsetFrom_finset [Finite P] :
    ∀ (m : ℕ) (S : Finset P), S.card = m → ∃ C : Set P, IsGreedyCapsetFrom (S : Set P) C := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hm
    by_cases hcap : IsCapset (S : Set P)
    · exact ⟨(S : Set P), IsGreedyCapsetFrom.stop hcap⟩
    · obtain ⟨p, hpS, hpos⟩ := not_isCapset_iff_exists_lineCountIn_pos.mp hcap
      have hpS' : p ∈ S := hpS
      obtain ⟨p_max, hp_max_mem, hp_max⟩ :=
        Finset.exists_max_image S (lineCountIn (S : Set P)) ⟨p, hpS'⟩
      have hpos_max : 0 < lineCountIn (S : Set P) p_max :=
        lt_of_lt_of_le hpos (hp_max p hpS')
      have hdiff : ((S.erase p_max : Finset P) : Set P) = (S : Set P) \ {p_max} := by
        ext x
        simp [and_comm]
      have hstep : IsGreedyStep (S : Set P) ((S.erase p_max : Finset P) : Set P) :=
        isGreedyStep_iff.mpr ⟨p_max, hp_max_mem, hpos_max, fun q hq ↦ hp_max q hq, hdiff⟩
      have hlt : (S.erase p_max).card < m := by
        rw [Finset.card_erase_of_mem hp_max_mem, hm]
        exact Nat.sub_lt (hm ▸ Finset.card_pos.mpr ⟨p, hpS'⟩) Nat.zero_lt_one
      obtain ⟨C, hC⟩ := ih (S.erase p_max).card hlt (S.erase p_max) rfl
      exact ⟨C, IsGreedyCapsetFrom.step hstep hC⟩

/-- **Termination of the Greedy Construction**: From any starting subset `S` of a finite affine
space over `ZMod 3`, the greedy removal procedure terminates at some capset `C`. -/
theorem exists_greedyCapsetFrom [Finite P] (S : Set P) :
    ∃ C : Set P, IsGreedyCapsetFrom S C := by
  classical
  let instP : Fintype P := Fintype.ofFinite P
  let Sfin : Finset P := Finset.univ.filter fun x : P ↦ x ∈ S
  have hEq : (Sfin : Set P) = S := by
    ext x
    simp [Sfin]
  obtain ⟨C, hC⟩ := exists_greedyCapsetFrom_finset Sfin.card Sfin rfl
  rw [hEq] at hC
  exact ⟨C, hC⟩

/-- **Existence of Greedy Capsets**: Every nonempty finite affine space over `ZMod 3` admits at
least one greedy capset. -/
theorem exists_greedyCapset [Finite P] :
    ∃ C : Set P, IsGreedyCapset C := by
  simpa only [isGreedyCapset_iff] using exists_greedyCapsetFrom (Set.univ : Set P)

end SectionTwoAndTermination

/-! ### 2. Hyperplane Helpers for Explicit Constructions -/

section HyperplaneHelpers

private def linearLevelHyperplane {n : ℕ} (φ : (Fin n → ZMod 3) →ₗ[ZMod 3] ZMod 3)
    (c : ZMod 3) : AffineSubspace (ZMod 3) (Fin n → ZMod 3) where
  carrier := {x | φ x = c}
  smul_vsub_vadd_mem' t p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    change φ (t • (p₁ - p₂) + p₃) = c
    rw [map_add, map_smul, map_sub, hp₁, hp₂, hp₃, sub_self, smul_zero, zero_add]

@[simp]
private lemma mem_linearLevelHyperplane_iff {n : ℕ}
    (φ : (Fin n → ZMod 3) →ₗ[ZMod 3] ZMod 3) (c : ZMod 3) (x : Fin n → ZMod 3) :
    x ∈ linearLevelHyperplane φ c ↔ φ x = c := Iff.rfl

private lemma isHyperplane_linearLevelHyperplane {n : ℕ}
    {φ : (Fin n → ZMod 3) →ₗ[ZMod 3] ZMod 3} (v₀ : Fin n → ZMod 3) (hv₀ : φ v₀ = 1)
    (c : ZMod 3) : (linearLevelHyperplane φ c).IsHyperplane := by
  have hp : c • v₀ ∈ linearLevelHyperplane φ c := by
    change φ (c • v₀) = c
    rw [map_smul, hv₀, smul_eq_mul, mul_one]
  refine (isHyperplane_iff_finrank_direction_add_one_eq _).mpr ⟨⟨c • v₀, hp⟩, ?_⟩
  have hker : (linearLevelHyperplane φ c).direction = LinearMap.ker φ := by
    ext v
    rw [← vadd_mem_iff_mem_direction v hp]
    change φ (v +ᵥ (c • v₀)) = c ↔ φ v = 0
    rw [vadd_eq_add, map_add, map_smul, hv₀, smul_eq_mul, mul_one]
    exact add_eq_right
  have hquot : ((Fin n → ZMod 3) ⧸ LinearMap.ker φ) ≃ₗ[ZMod 3] ZMod 3 :=
    φ.quotKerEquivOfSurjective fun a ↦
      ⟨a • v₀, by rw [map_smul, hv₀, smul_eq_mul, mul_one]⟩
  have hadd := Submodule.finrank_quotient_add_finrank (LinearMap.ker φ)
  rw [LinearEquiv.finrank_eq hquot, Module.finrank_self, ← hker] at hadd
  omega

private lemma parallel_linearLevelHyperplane {n : ℕ}
    {φ : (Fin n → ZMod 3) →ₗ[ZMod 3] ZMod 3} (v₀ : Fin n → ZMod 3) (hv₀ : φ v₀ = 1)
    (c₁ c₂ : ZMod 3) :
    linearLevelHyperplane φ c₁ ∥ linearLevelHyperplane φ c₂ := by
  refine ⟨(c₂ - c₁) • v₀, ?_⟩
  ext x
  simp only [mem_map, AffineEquiv.coe_toAffineMap, AffineEquiv.constVAdd_apply,
    mem_linearLevelHyperplane_iff, vadd_eq_add]
  refine ⟨fun hx ↦ ⟨x - (c₂ - c₁) • v₀, ?_, by abel⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
  · rw [map_sub, map_smul, hv₀, smul_eq_mul, mul_one, hx]
    ring
  · rw [← hyx, map_add, map_smul, hv₀, smul_eq_mul, mul_one, hy]
    ring

private lemma ne_linearLevelHyperplane_of_ne {n : ℕ}
    {φ : (Fin n → ZMod 3) →ₗ[ZMod 3] ZMod 3} (v₀ : Fin n → ZMod 3) (hv₀ : φ v₀ = 1)
    {c₁ c₂ : ZMod 3} (hne : c₁ ≠ c₂) :
    linearLevelHyperplane φ c₁ ≠ linearLevelHyperplane φ c₂ := by
  intro hEq
  have hmem : c₁ • v₀ ∈ linearLevelHyperplane φ c₂ := hEq ▸ (by
    change φ (c₁ • v₀) = c₁
    rw [map_smul, hv₀, smul_eq_mul, mul_one])
  change φ (c₁ • v₀) = c₂ at hmem
  rw [map_smul, hv₀, smul_eq_mul, mul_one] at hmem
  exact hne hmem

private lemma isGreedyCapset_of_linearLevelHyperplanes {n : ℕ}
    {φ : (Fin (n + 1) → ZMod 3) →ₗ[ZMod 3] ZMod 3} (v₀ : Fin (n + 1) → ZMod 3) (hv₀ : φ v₀ = 1)
    (c₀ c₁ c₂ : ZMod 3) (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂)
    {C : Set (Fin (n + 1) → ZMod 3)}
    (hdisj : Disjoint C (linearLevelHyperplane φ c₀))
    (hG1 : let _ : Nonempty (linearLevelHyperplane φ c₁) :=
        (isHyperplane_linearLevelHyperplane v₀ hv₀ c₁).nonempty.to_subtype
      IsGreedyCapset (Subtype.val ⁻¹' C : Set (linearLevelHyperplane φ c₁)))
    (hG2 : let _ : Nonempty (linearLevelHyperplane φ c₂) :=
        (isHyperplane_linearLevelHyperplane v₀ hv₀ c₂).nonempty.to_subtype
      IsGreedyCapset (Subtype.val ⁻¹' C : Set (linearLevelHyperplane φ c₂))) :
    IsGreedyCapset C :=
  (isGreedyCapset_fin_succ_iff n C).mpr
    ⟨linearLevelHyperplane φ c₀, linearLevelHyperplane φ c₁, linearLevelHyperplane φ c₂,
      isHyperplane_linearLevelHyperplane v₀ hv₀ c₀,
      isHyperplane_linearLevelHyperplane v₀ hv₀ c₁,
      isHyperplane_linearLevelHyperplane v₀ hv₀ c₂,
      parallel_linearLevelHyperplane v₀ hv₀ c₀ c₁,
      parallel_linearLevelHyperplane v₀ hv₀ c₀ c₂,
      ne_linearLevelHyperplane_of_ne v₀ hv₀ h01,
      ne_linearLevelHyperplane_of_ne v₀ hv₀ h02,
      ne_linearLevelHyperplane_of_ne v₀ hv₀ h12,
      hdisj, hG1, hG2⟩

private lemma isGreedyCapset_linearLevelHyperplane_sdiff_singleton
    {φ : (Fin 2 → ZMod 3) →ₗ[ZMod 3] ZMod 3} (v₀ : Fin 2 → ZMod 3) (hv₀ : φ v₀ = 1)
    (c : ZMod 3) {C : Set (Fin 2 → ZMod 3)} (p₀ : Fin 2 → ZMod 3) (hp₀ : φ p₀ = c)
    (hiff : ∀ q : Fin 2 → ZMod 3, φ q = c → (q ∈ C ↔ q ≠ p₀)) :
    let _ : Nonempty (linearLevelHyperplane φ c) :=
      (isHyperplane_linearLevelHyperplane v₀ hv₀ c).nonempty.to_subtype
    IsGreedyCapset (Subtype.val ⁻¹' C : Set (linearLevelHyperplane φ c)) := by
  have hH := isHyperplane_linearLevelHyperplane v₀ hv₀ c
  let _ : Nonempty (linearLevelHyperplane φ c) := hH.nonempty.to_subtype
  have : FiniteDimensional (ZMod 3) (linearLevelHyperplane φ c).direction :=
    Submodule.finiteDimensional_of_le le_top
  obtain ⟨_, hfin⟩ := (isHyperplane_iff_finrank_direction_add_one_eq _).mp hH
  have hdim1 : Module.finrank (ZMod 3) (linearLevelHyperplane φ c).direction = 1 := by
    rw [Module.finrank_fin_fun] at hfin
    omega
  refine (isGreedyCapset_of_finrank_eq_one hdim1).mpr ⟨⟨p₀, hp₀⟩, ?_⟩
  ext ⟨q, hq⟩
  simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
    Subtype.ext_iff, true_and]
  exact hiff q hq

private abbrev lastCoordHyperplane (n : ℕ) (c : ZMod 3) :
    AffineSubspace (ZMod 3) (Fin (n + 1) → ZMod 3) :=
  linearLevelHyperplane (LinearMap.proj (Fin.last n)) c

private lemma mem_direction_lastCoordHyperplane (n : ℕ) (c : ZMod 3)
    (v : Fin (n + 1) → ZMod 3) :
    v ∈ (lastCoordHyperplane n c).direction ↔ v (Fin.last n) = 0 := by
  have hp : Fin.snoc 0 c ∈ lastCoordHyperplane n c := by simp
  rw [← vadd_mem_iff_mem_direction v hp]
  simp [vadd_eq_add]

private instance instNonemptyLastCoordHyperplane (n : ℕ) (c : ZMod 3) :
    Nonempty (lastCoordHyperplane n c) :=
  ⟨⟨Fin.snoc 0 c, by simp⟩⟩

private def lastCoordEquiv (n : ℕ) (c : ZMod 3) :
    lastCoordHyperplane n c ≃ᵃ[ZMod 3] (Fin n → ZMod 3) where
  toFun x := fun i ↦ x.1 i.castSucc
  invFun y := ⟨Fin.snoc y c, by simp⟩
  left_inv x := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hx : x.1 (Fin.last n) = c := x.2
      simp [hx]
    · simp
  right_inv y := by
    ext i
    simp
  linear :=
    { toFun := fun v ↦ fun i ↦ v.1 i.castSucc
      invFun := fun w ↦ ⟨Fin.snoc w 0, (mem_direction_lastCoordHyperplane n c _).mpr (by simp)⟩
      left_inv := fun v ↦ by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · have hv := (mem_direction_lastCoordHyperplane n c v.1).mp v.2
          simp [hv]
        · simp
      right_inv := fun w ↦ by
        ext i
        simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_vadd' _ _ := rfl

end HyperplaneHelpers

/-! ### 3. Example `\label{ex:01}`: `{0, 1}^n` Is a Complete Greedy Capset -/

section ExampleZeroOne

/-- The binary-coordinate capset `{0, 1}^n ⊂ (Fin n → ZMod 3)` of Example `\label{ex:01}`. -/
def zeroOneCapset (n : ℕ) : Set (Fin n → ZMod 3) :=
  {x | ∀ i : Fin n, x i = 0 ∨ x i = 1}

/-- Definitional unfolding of `zeroOneCapset`. -/
lemma zeroOneCapset_def (n : ℕ) :
    zeroOneCapset n = {x : Fin n → ZMod 3 | ∀ i : Fin n, x i = 0 ∨ x i = 1} := by
  unfold zeroOneCapset
  rfl

/-- Membership characterization for `zeroOneCapset`. -/
@[simp, grind =]
lemma mem_zeroOneCapset_iff (n : ℕ) (x : Fin n → ZMod 3) :
    x ∈ zeroOneCapset n ↔ ∀ i : Fin n, x i = 0 ∨ x i = 1 := by
  unfold zeroOneCapset
  rfl

/-- Equivalent characterization of `zeroOneCapset n` as `{x | ∀ i, x i ≠ 2}`. -/
theorem mem_zeroOneCapset_iff_ne_two (n : ℕ) (x : Fin n → ZMod 3) :
    x ∈ zeroOneCapset n ↔ ∀ i : Fin n, x i ≠ 2 := by
  refine forall_congr' fun i ↦ ?_
  have h : ∀ a : ZMod 3, (a = 0 ∨ a = 1) ↔ a ≠ 2 := by decide
  exact h (x i)

private lemma image_lastCoordEquiv_zeroOneCapset (n : ℕ) {c : ZMod 3} (hc : c = 0 ∨ c = 1) :
    (lastCoordEquiv n c) '' (Subtype.val ⁻¹' zeroOneCapset (n + 1)) = zeroOneCapset n := by
  ext y
  simp only [Set.mem_image, Set.mem_preimage, mem_zeroOneCapset_iff]
  constructor
  · rintro ⟨x, hx01, rfl⟩ i
    exact hx01 i.castSucc
  · intro hy
    refine ⟨⟨Fin.snoc y c, by simp⟩, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [hc]
      · simp [hy j]
    · ext i
      simp [lastCoordEquiv]

/-- **Example, Greedy Property**: `{0, 1}^n` is a greedy capset in
`Fin n → ZMod 3` for every `n : ℕ`. -/
theorem isGreedyCapset_zeroOneCapset (n : ℕ) :
    IsGreedyCapset (zeroOneCapset n) := by
  induction n with
  | zero =>
    have huniv : zeroOneCapset 0 = Set.univ := by
      ext x
      simp only [mem_zeroOneCapset_iff, Set.mem_univ, iff_true]
      exact fun i ↦ Fin.elim0 i
    rw [huniv]
    exact (isGreedyCapset_of_finrank_eq_zero (Module.finrank_fin_fun (ZMod 3) (n := 0))).mpr rfl
  | succ m ih =>
    let φ : (Fin (m + 1) → ZMod 3) →ₗ[ZMod 3] ZMod 3 := LinearMap.proj (Fin.last m)
    let v₀ : Fin (m + 1) → ZMod 3 := Pi.single (Fin.last m) 1
    have hv₀ : φ v₀ = 1 := by simp [φ, v₀]
    refine isGreedyCapset_of_linearLevelHyperplanes v₀ hv₀ 2 0 1
      (by decide) (by decide) (by decide) ?_ ?_ ?_
    · refine Set.disjoint_left.mpr fun x hxC hxH ↦ ?_
      have hx2 : x (Fin.last m) = 2 := hxH
      rcases (mem_zeroOneCapset_iff (m + 1) x).mp hxC (Fin.last m) with h0 | h1
      · exact absurd (h0.symm.trans hx2) (by decide)
      · exact absurd (h1.symm.trans hx2) (by decide)
    · have himg := image_lastCoordEquiv_zeroOneCapset m (c := 0) (Or.inl rfl)
      exact (isGreedyCapset_image_affineEquiv (lastCoordEquiv m 0) _).mp (himg ▸ ih)
    · have himg := image_lastCoordEquiv_zeroOneCapset m (c := 1) (Or.inr rfl)
      exact (isGreedyCapset_image_affineEquiv (lastCoordEquiv m 1) _).mp (himg ▸ ih)

/-- **Example, Capset Property**: `{0, 1}^n` is a capset in `Fin n → ZMod 3`. -/
theorem isCapset_zeroOneCapset (n : ℕ) :
    IsCapset (zeroOneCapset n) :=
  (isGreedyCapset_zeroOneCapset n).isCapset

/-- **Example, Cardinality**: `Nat.card (zeroOneCapset n) = 2 ^ n`. -/
theorem natCard_zeroOneCapset (n : ℕ) :
    Nat.card (zeroOneCapset n) = 2 ^ n :=
  (main_theorem_fin n (zeroOneCapset n)).2 (isGreedyCapset_zeroOneCapset n)

private lemma zmod_three_eq_two_of_ne_zero_of_ne_one (a : ZMod 3) (h0 : a ≠ 0) (h1 : a ≠ 1) :
    a = 2 := by
  revert a h0 h1
  decide

private lemma zmod_three_eq_zero_or_one_of_ne_two (a : ZMod 3) (h2 : a ≠ 2) :
    a = 0 ∨ a = 1 := by
  revert a h2
  decide

private lemma zmod_three_ite_add_self (a : ZMod 3) :
    (if a = 2 then 0 else a) + (if a = 2 then 1 else a) + a = 0 := by
  revert a
  decide

/-- **Example, Completeness**: `{0, 1}^n` is a complete capset in
`Fin n → ZMod 3`. -/
theorem isCompleteCapset_zeroOneCapset (n : ℕ) :
    IsCompleteCapset (zeroOneCapset n) := by
  refine isCompleteCapset_iff.mpr
    ⟨isCapset_zeroOneCapset n, fun C' hC' hsub ↦ Set.Subset.antisymm ?_ hsub⟩
  intro R hRC'
  by_contra hRnot
  have hRnot' := hRnot
  simp only [mem_zeroOneCapset_iff, not_forall, not_or] at hRnot'
  obtain ⟨i₀, hi₀0, hi₀1⟩ := hRnot'
  have hi₀2 : R i₀ = 2 := zmod_three_eq_two_of_ne_zero_of_ne_one (R i₀) hi₀0 hi₀1
  let P : Fin n → ZMod 3 := fun i ↦ if R i = 2 then 0 else R i
  let Q : Fin n → ZMod 3 := fun i ↦ if R i = 2 then 1 else R i
  have hP : P ∈ zeroOneCapset n := by
    intro i
    dsimp only [P]
    split_ifs with h
    · exact Or.inl rfl
    · exact zmod_three_eq_zero_or_one_of_ne_two (R i) h
  have hQ : Q ∈ zeroOneCapset n := by
    intro i
    dsimp only [Q]
    split_ifs with h
    · exact Or.inr rfl
    · exact zmod_three_eq_zero_or_one_of_ne_two (R i) h
  have hPQ : P ≠ Q := by
    intro hEq
    have hi := congr_fun hEq i₀
    simp [P, Q, hi₀2] at hi
  have hsum : P + Q + R = 0 := by
    ext i
    exact zmod_three_ite_add_self (R i)
  exact hPQ ((isCapset_vec_iff_add_ne_zero.mp hC') (hsub hP) (hsub hQ) hRC' hsum).1

/-- Finite-set version of `zeroOneCapset n`. -/
noncomputable def zeroOneCapsetFinset (n : ℕ) : Finset (Fin n → ZMod 3) := by
  classical
  exact (Finset.univ : Finset (Fin n → ZMod 3)).filter fun x ↦ ∀ i, x i = 0 ∨ x i = 1

/-- Definitional unfolding of `zeroOneCapsetFinset`. -/
lemma zeroOneCapsetFinset_def (n : ℕ) :
    zeroOneCapsetFinset n = by
      classical
      exact (Finset.univ : Finset (Fin n → ZMod 3)).filter fun x ↦ ∀ i, x i = 0 ∨ x i = 1 := by
  unfold zeroOneCapsetFinset
  rfl

/-- Membership characterization for `zeroOneCapsetFinset`. -/
@[simp, grind =]
lemma mem_zeroOneCapsetFinset_iff (n : ℕ) (x : Fin n → ZMod 3) :
    x ∈ zeroOneCapsetFinset n ↔ ∀ i : Fin n, x i = 0 ∨ x i = 1 := by
  classical
  unfold zeroOneCapsetFinset
  simp

/-- Coercion of `zeroOneCapsetFinset n` to `Set (Fin n → ZMod 3)` equals `zeroOneCapset n`. -/
@[simp]
lemma coe_zeroOneCapsetFinset (n : ℕ) :
    (zeroOneCapsetFinset n : Set (Fin n → ZMod 3)) = zeroOneCapset n := by
  ext x
  simp

/-- Cardinality of `zeroOneCapsetFinset n` equals `2 ^ n`. -/
theorem card_zeroOneCapsetFinset (n : ℕ) :
    (zeroOneCapsetFinset n).card = 2 ^ n := by
  have h := natCard_zeroOneCapset n
  rw [← coe_zeroOneCapsetFinset n, Nat.card_coe_set_eq, Set.ncard_coe_finset] at h
  exact h

/-- `zeroOneCapsetFinset n` satisfies `Finset.IsCapSet`. -/
theorem zeroOneCapsetFinset_isCapSet (n : ℕ) :
    (zeroOneCapsetFinset n).IsCapSet :=
  (isCapset_coe_iff_finsetIsCapSet _).mp (coe_zeroOneCapsetFinset n ▸ isCapset_zeroOneCapset n)

/-- `zeroOneCapsetFinset n` is a complete `Finset` capset. -/
theorem isCompleteFinsetCapset_zeroOneCapsetFinset (n : ℕ) :
    IsCompleteFinsetCapset (zeroOneCapsetFinset n) :=
  (isCompleteCapset_coe_iff _).mp (coe_zeroOneCapsetFinset n ▸ isCompleteCapset_zeroOneCapset n)

end ExampleZeroOne

/-! ### 4. Example `\label{ex:quadric}`: The Elliptic Quadric and Punctured Quadric -/

section ExampleQuadric

/-- The elliptic quadric `S = {(x, y, z) ∈ (Fin 3 → ZMod 3) | z = x ^ 2 + y ^ 2}` of
Example `\label{ex:quadric}`. -/
def ellipticQuadric : Set (Fin 3 → ZMod 3) :=
  {p | p 2 = p 0 ^ 2 + p 1 ^ 2}

/-- Definitional unfolding of `ellipticQuadric`. -/
lemma ellipticQuadric_def :
    ellipticQuadric = {p : Fin 3 → ZMod 3 | p 2 = p 0 ^ 2 + p 1 ^ 2} := by
  unfold ellipticQuadric
  rfl

/-- Membership characterization for `ellipticQuadric`. -/
@[simp, grind =]
lemma mem_ellipticQuadric_iff (p : Fin 3 → ZMod 3) :
    p ∈ ellipticQuadric ↔ p 2 = p 0 ^ 2 + p 1 ^ 2 := by
  unfold ellipticQuadric
  rfl

private lemma zmod_three_quadric_triple (x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ : ZMod 3)
    (hz₁ : z₁ = x₁ ^ 2 + y₁ ^ 2) (hz₂ : z₂ = x₂ ^ 2 + y₂ ^ 2)
    (hz₃ : z₃ = x₃ ^ 2 + y₃ ^ 2)
    (hx : x₁ + x₂ + x₃ = 0) (hy : y₁ + y₂ + y₃ = 0) (hz : z₁ + z₂ + z₃ = 0) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  subst hz₁ hz₂ hz₃
  have hx₃ : x₃ = -(x₁ + x₂) := by linear_combination hx
  have hy₃ : y₃ = -(y₁ + y₂) := by linear_combination hy
  subst hx₃ hy₃
  revert x₁ y₁ x₂ y₂ hz
  decide

/-- **Example, Capset Property**: The elliptic quadric `z = x ^ 2 + y ^ 2`
in `Fin 3 → ZMod 3` is a capset. -/
theorem isCapset_ellipticQuadric :
    IsCapset ellipticQuadric := by
  rw [isCapset_vec_iff_add_ne_zero]
  intro p q r hp hq hr hsum
  have h0 : p 0 + q 0 + r 0 = 0 := congr_fun hsum 0
  have h1 : p 1 + q 1 + r 1 = 0 := congr_fun hsum 1
  have h2 : p 2 + q 2 + r 2 = 0 := congr_fun hsum 2
  obtain ⟨hx12, hy12⟩ := zmod_three_quadric_triple _ _ _ _ _ _ _ _ _ hp hq hr h0 h1 h2
  obtain ⟨hx23, hy23⟩ := zmod_three_quadric_triple _ _ _ _ _ _ _ _ _ hq hr hp
    (by linear_combination h0) (by linear_combination h1) (by linear_combination h2)
  have hz12 : p 2 = q 2 := by rw [hp, hq, hx12, hy12]
  have hz23 : q 2 = r 2 := by rw [hq, hr, hx23, hy23]
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · fin_cases i
    · exact hx12
    · exact hy12
    · exact hz12
  · fin_cases i
    · exact hx23
    · exact hy23
    · exact hz23

private def ellipticQuadricEquiv : (Fin 3 × Fin 3) ≃ ellipticQuadric where
  toFun xy := ⟨![xy.1, xy.2, xy.1 ^ 2 + xy.2 ^ 2], (mem_ellipticQuadric_iff _).mpr rfl⟩
  invFun p := (p.1 0, p.1 1)
  left_inv _ := rfl
  right_inv p := by
    ext i
    have hp : p.1 2 = p.1 0 ^ 2 + p.1 1 ^ 2 := p.2
    fin_cases i
    · rfl
    · rfl
    · exact hp.symm

/-- **Example, Quadric Size**: `Nat.card ellipticQuadric = 9`. -/
theorem natCard_ellipticQuadric :
    Nat.card ellipticQuadric = 9 := by
  rw [Nat.card_congr ellipticQuadricEquiv.symm, Nat.card_prod, Nat.card_fin]

/-- The punctured elliptic quadric `C = ellipticQuadric \ {0}` of Example `\label{ex:quadric}`. -/
def puncturedQuadric : Set (Fin 3 → ZMod 3) :=
  ellipticQuadric \ {0}

/-- Definitional unfolding of `puncturedQuadric`. -/
lemma puncturedQuadric_def :
    puncturedQuadric = ellipticQuadric \ {0} := by
  unfold puncturedQuadric
  rfl

/-- Membership characterization for `puncturedQuadric`. -/
@[simp, grind =]
lemma mem_puncturedQuadric_iff (p : Fin 3 → ZMod 3) :
    p ∈ puncturedQuadric ↔ p ∈ ellipticQuadric ∧ p ≠ 0 := by
  unfold puncturedQuadric
  rfl

private def ellipticQuadricSplitEquiv : ellipticQuadric ≃ puncturedQuadric ⊕ Unit where
  toFun p := if h : p.1 = 0 then Sum.inr () else Sum.inl ⟨p.1, p.2, h⟩
  invFun
    | Sum.inl p => ⟨p.1, p.2.1⟩
    | Sum.inr () => ⟨0, by simp⟩
  left_inv p := by
    dsimp only
    split_ifs with h
    · ext i
      exact congr_fun h.symm i
    · rfl
  right_inv := by
    rintro (⟨p, hp, hne⟩ | ⟨⟩)
    · dsimp only
      split_ifs with h
      · exact absurd h hne
      · rfl
    · simp

/-- **Example, Punctured Quadric Size**: `Nat.card puncturedQuadric = 8`. -/
theorem natCard_puncturedQuadric :
    Nat.card puncturedQuadric = 8 := by
  have h := Nat.card_congr ellipticQuadricSplitEquiv
  rw [natCard_ellipticQuadric, Nat.card_sum] at h
  have h1 : Nat.card Unit = 1 := Nat.card_unique
  omega

private def quadricSlice (c : ZMod 3) : Set (Fin 2 → ZMod 3) :=
  {q | q 0 ^ 2 + q 1 ^ 2 = c}

private lemma isGreedyCapset_quadricSlice_one :
    IsGreedyCapset (quadricSlice 1) := by
  let φ : (Fin 2 → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
    { toFun := fun q ↦ q 0 + q 1
      map_add' := fun x y ↦ by simp; ring
      map_smul' := fun a x ↦ by simp; ring }
  let v₀ : Fin 2 → ZMod 3 := ![1, 0]
  have hv₀ : φ v₀ = 1 := by simp [φ, v₀]
  refine isGreedyCapset_of_linearLevelHyperplanes v₀ hv₀ 0 1 2
    (by decide) (by decide) (by decide) ?_ ?_ ?_
  · refine Set.disjoint_left.mpr fun q hq1 hq0 ↦ ?_
    have hq1' : q 0 ^ 2 + q 1 ^ 2 = 1 := hq1
    have hq0' : q 0 + q 1 = 0 := hq0
    have h : ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 1 → a + b = 0 → False := by decide
    exact h (q 0) (q 1) hq1' hq0'
  · refine isGreedyCapset_linearLevelHyperplane_sdiff_singleton v₀ hv₀ 1 ![2, 2]
      (by dsimp only [φ]; decide) fun q hq ↦ ?_
    have hq' : q 0 + q 1 = 1 := hq
    have hdec : ∀ a b : ZMod 3, a + b = 1 → (a ^ 2 + b ^ 2 = 1 ↔ ¬(a = 2 ∧ b = 2)) := by decide
    change q 0 ^ 2 + q 1 ^ 2 = 1 ↔ q ≠ ![2, 2]
    rw [hdec (q 0) (q 1) hq']
    exact not_congr ⟨fun ⟨h0, h1⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption,
      fun hEq ↦ ⟨congr_fun hEq 0, congr_fun hEq 1⟩⟩
  · refine isGreedyCapset_linearLevelHyperplane_sdiff_singleton v₀ hv₀ 2 ![1, 1]
      (by dsimp only [φ]; decide) fun q hq ↦ ?_
    have hq' : q 0 + q 1 = 2 := hq
    have hdec : ∀ a b : ZMod 3, a + b = 2 → (a ^ 2 + b ^ 2 = 1 ↔ ¬(a = 1 ∧ b = 1)) := by decide
    change q 0 ^ 2 + q 1 ^ 2 = 1 ↔ q ≠ ![1, 1]
    rw [hdec (q 0) (q 1) hq']
    exact not_congr ⟨fun ⟨h0, h1⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption,
      fun hEq ↦ ⟨congr_fun hEq 0, congr_fun hEq 1⟩⟩

private lemma isGreedyCapset_quadricSlice_two :
    IsGreedyCapset (quadricSlice 2) := by
  let φ : (Fin 2 → ZMod 3) →ₗ[ZMod 3] ZMod 3 := LinearMap.proj (R := ZMod 3) (0 : Fin 2)
  let v₀ : Fin 2 → ZMod 3 := ![1, 0]
  have hv₀ : φ v₀ = 1 := by simp [φ, v₀]
  refine isGreedyCapset_of_linearLevelHyperplanes v₀ hv₀ 0 1 2
    (by decide) (by decide) (by decide) ?_ ?_ ?_
  · refine Set.disjoint_left.mpr fun q hq2 hq0 ↦ ?_
    have hq2' : q 0 ^ 2 + q 1 ^ 2 = 2 := hq2
    have hq0' : q 0 = 0 := hq0
    have h : ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 2 → a = 0 → False := by decide
    exact h (q 0) (q 1) hq2' hq0'
  · refine isGreedyCapset_linearLevelHyperplane_sdiff_singleton v₀ hv₀ 1 ![1, 0]
      (by simp [φ]) fun q hq ↦ ?_
    have hq' : q 0 = 1 := hq
    have hdec : ∀ a b : ZMod 3, a = 1 → (a ^ 2 + b ^ 2 = 2 ↔ ¬(a = 1 ∧ b = 0)) := by decide
    change q 0 ^ 2 + q 1 ^ 2 = 2 ↔ q ≠ ![1, 0]
    rw [hdec (q 0) (q 1) hq']
    exact not_congr ⟨fun ⟨h0, h1⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption,
      fun hEq ↦ ⟨congr_fun hEq 0, congr_fun hEq 1⟩⟩
  · refine isGreedyCapset_linearLevelHyperplane_sdiff_singleton v₀ hv₀ 2 ![2, 0]
      (by simp [φ]) fun q hq ↦ ?_
    have hq' : q 0 = 2 := hq
    have hdec : ∀ a b : ZMod 3, a = 2 → (a ^ 2 + b ^ 2 = 2 ↔ ¬(a = 2 ∧ b = 0)) := by decide
    change q 0 ^ 2 + q 1 ^ 2 = 2 ↔ q ≠ ![2, 0]
    rw [hdec (q 0) (q 1) hq']
    exact not_congr ⟨fun ⟨h0, h1⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption,
      fun hEq ↦ ⟨congr_fun hEq 0, congr_fun hEq 1⟩⟩

private lemma image_lastCoordEquiv_puncturedQuadric {c : ZMod 3} (hc : c ≠ 0) :
    (lastCoordEquiv 2 c) '' (Subtype.val ⁻¹' puncturedQuadric) = quadricSlice c := by
  ext q
  simp only [Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨p, ⟨hpQ, _⟩, rfl⟩
    have hp2 : p.1 2 = c := p.2
    exact hpQ.symm.trans hp2
  · intro hq
    have hmem : Fin.snoc q c ∈ lastCoordHyperplane 2 c := by
      change (Fin.snoc q c : Fin 3 → ZMod 3) (Fin.last 2) = c
      simp only [Fin.snoc_last]
    refine ⟨⟨Fin.snoc q c, hmem⟩, ⟨?_, ?_⟩, ?_⟩
    · have h0 : (Fin.snoc q c : Fin 3 → ZMod 3) (0 : Fin 2).castSucc = q 0 := by
        simp only [Fin.snoc_castSucc]
      have h1 : (Fin.snoc q c : Fin 3 → ZMod 3) (1 : Fin 2).castSucc = q 1 := by
        simp only [Fin.snoc_castSucc]
      have h2 : (Fin.snoc q c : Fin 3 → ZMod 3) (Fin.last 2) = c := by
        simp only [Fin.snoc_last]
      change (Fin.snoc q c : Fin 3 → ZMod 3) (Fin.last 2) =
        (Fin.snoc q c : Fin 3 → ZMod 3) (0 : Fin 2).castSucc ^ 2 +
        (Fin.snoc q c : Fin 3 → ZMod 3) (1 : Fin 2).castSucc ^ 2
      rw [h0, h1, h2]
      exact hq.symm
    · intro h0
      have h2 := congr_fun h0 (Fin.last 2)
      change (Fin.snoc q c : Fin 3 → ZMod 3) (Fin.last 2) = 0 at h2
      rw [Fin.snoc_last] at h2
      exact hc h2
    · ext i
      simp [lastCoordEquiv]

/-- **Example, Greedy Property**: The punctured elliptic quadric
`puncturedQuadric = ellipticQuadric \ {0}` is a greedy capset in `Fin 3 → ZMod 3`. -/
theorem isGreedyCapset_puncturedQuadric :
    IsGreedyCapset puncturedQuadric := by
  let φ : (Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3 := LinearMap.proj (Fin.last 2)
  let v₀ : Fin 3 → ZMod 3 := Pi.single (Fin.last 2) 1
  have hv₀ : φ v₀ = 1 := by simp [φ, v₀]
  refine isGreedyCapset_of_linearLevelHyperplanes v₀ hv₀ 0 1 2
    (by decide) (by decide) (by decide) ?_ ?_ ?_
  · refine Set.disjoint_left.mpr fun p ⟨hpQ, hp0⟩ hpH ↦ hp0 ?_
    have hp2 : p 2 = 0 := hpH
    have hsq : p 0 ^ 2 + p 1 ^ 2 = 0 := hpQ.symm.trans hp2
    have h : ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
    obtain ⟨h0, h1⟩ := h (p 0) (p 1) hsq
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact hp2
  · have himg := image_lastCoordEquiv_puncturedQuadric (c := 1) (by decide)
    exact (isGreedyCapset_image_affineEquiv (lastCoordEquiv 2 1) _).mp
      (himg ▸ isGreedyCapset_quadricSlice_one)
  · have himg := image_lastCoordEquiv_puncturedQuadric (c := 2) (by decide)
    exact (isGreedyCapset_image_affineEquiv (lastCoordEquiv 2 2) _).mp
      (himg ▸ isGreedyCapset_quadricSlice_two)

/-- **Example, Punctured Capset Property**: `puncturedQuadric` is a
capset in `Fin 3 → ZMod 3`. -/
theorem isCapset_puncturedQuadric :
    IsCapset puncturedQuadric :=
  isGreedyCapset_puncturedQuadric.isCapset

/-- **Example, Incompleteness**: `puncturedQuadric` is a greedy capset that
is not complete, since it is strictly contained in `ellipticQuadric`. -/
theorem not_isCompleteCapset_puncturedQuadric :
    ¬ IsCompleteCapset puncturedQuadric := by
  rw [isCompleteCapset_iff_not_ssubset]
  push Not
  intro _
  refine ⟨ellipticQuadric, isCapset_ellipticQuadric, Set.sdiff_subset, fun hsub ↦ ?_⟩
  have h0Q : (0 : Fin 3 → ZMod 3) ∈ ellipticQuadric := by simp
  exact (hsub h0Q).2 rfl

/-- Finite-set version of `ellipticQuadric`. -/
noncomputable def ellipticQuadricFinset : Finset (Fin 3 → ZMod 3) := by
  classical
  exact (Finset.univ : Finset (Fin 3 → ZMod 3)).filter fun p ↦ p 2 = p 0 ^ 2 + p 1 ^ 2

/-- Definitional unfolding of `ellipticQuadricFinset`. -/
lemma ellipticQuadricFinset_def :
    ellipticQuadricFinset = by
      classical
      exact (Finset.univ : Finset (Fin 3 → ZMod 3)).filter fun p ↦ p 2 = p 0 ^ 2 + p 1 ^ 2 := by
  unfold ellipticQuadricFinset
  rfl

/-- Membership characterization for `ellipticQuadricFinset`. -/
@[simp, grind =]
lemma mem_ellipticQuadricFinset_iff (p : Fin 3 → ZMod 3) :
    p ∈ ellipticQuadricFinset ↔ p 2 = p 0 ^ 2 + p 1 ^ 2 := by
  classical
  unfold ellipticQuadricFinset
  simp

/-- Coercion of `ellipticQuadricFinset` to `Set (Fin 3 → ZMod 3)` equals `ellipticQuadric`. -/
@[simp]
lemma coe_ellipticQuadricFinset :
    (ellipticQuadricFinset : Set (Fin 3 → ZMod 3)) = ellipticQuadric := by
  ext p
  simp

/-- Cardinality of `ellipticQuadricFinset` equals `9`. -/
theorem card_ellipticQuadricFinset :
    ellipticQuadricFinset.card = 9 := by
  have h := natCard_ellipticQuadric
  rw [← coe_ellipticQuadricFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset] at h
  exact h

/-- `ellipticQuadricFinset` satisfies `Finset.IsCapSet`. -/
theorem ellipticQuadricFinset_isCapSet :
    ellipticQuadricFinset.IsCapSet :=
  (isCapset_coe_iff_finsetIsCapSet _).mp (coe_ellipticQuadricFinset ▸ isCapset_ellipticQuadric)

/-- Finite-set version of `puncturedQuadric`. -/
noncomputable def puncturedQuadricFinset : Finset (Fin 3 → ZMod 3) := by
  classical
  exact ellipticQuadricFinset.erase 0

/-- Definitional unfolding of `puncturedQuadricFinset`. -/
lemma puncturedQuadricFinset_def :
    puncturedQuadricFinset = by classical exact ellipticQuadricFinset.erase 0 := by
  unfold puncturedQuadricFinset
  rfl

/-- Membership characterization for `puncturedQuadricFinset`. -/
@[simp, grind =]
lemma mem_puncturedQuadricFinset_iff (p : Fin 3 → ZMod 3) :
    p ∈ puncturedQuadricFinset ↔ p ∈ ellipticQuadricFinset ∧ p ≠ 0 := by
  classical
  unfold puncturedQuadricFinset
  rw [Finset.mem_erase, and_comm]

/-- Coercion of `puncturedQuadricFinset` to `Set (Fin 3 → ZMod 3)` equals `puncturedQuadric`. -/
@[simp]
lemma coe_puncturedQuadricFinset :
    (puncturedQuadricFinset : Set (Fin 3 → ZMod 3)) = puncturedQuadric := by
  ext p
  simp

/-- Cardinality of `puncturedQuadricFinset` equals `8`. -/
theorem card_puncturedQuadricFinset :
    puncturedQuadricFinset.card = 8 := by
  have h := natCard_puncturedQuadric
  rw [← coe_puncturedQuadricFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset] at h
  exact h

/-- `puncturedQuadricFinset` satisfies `Finset.IsCapSet`. -/
theorem puncturedQuadricFinset_isCapSet :
    puncturedQuadricFinset.IsCapSet :=
  (isCapset_coe_iff_finsetIsCapSet _).mp (coe_puncturedQuadricFinset ▸ isCapset_puncturedQuadric)

/-- `puncturedQuadricFinset` is not a complete `Finset` capset. -/
theorem not_isCompleteFinsetCapset_puncturedQuadricFinset :
    ¬ IsCompleteFinsetCapset puncturedQuadricFinset := by
  rw [← isCompleteCapset_coe_iff, coe_puncturedQuadricFinset]
  exact not_isCompleteCapset_puncturedQuadric

end ExampleQuadric

end Papers.arxiv_2502_06005
